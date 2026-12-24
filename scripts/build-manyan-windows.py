"""Reproduce Chisel's Cygwin-free Windows releases with the pinned Zig wheel."""
import argparse
import functools
import hashlib
import json
import os
import pathlib
import shutil
import struct
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
import uuid

MANIFEST = json.loads((pathlib.Path(__file__).resolve().parents[1] / 'src/manyan-windows.json').read_text())

def digest(blob):
    return hashlib.sha256(blob).hexdigest()

def verify(path, target):
    data = path.read_bytes()
    if len(data) != target['size'] or digest(data) != target['sha256']:
        raise RuntimeError(f'Unexpected size or SHA-256 for {path}: {digest(data)}')
    pe = struct.unpack_from('<I', data, 60)[0]
    machine, count, _, _, _, optional_size, _ = struct.unpack_from('<HHIIIHH', data, pe + 4)
    if data[:2] != b'MZ' or data[pe:pe+4] != b'PE\0\0' or machine != target['machine']:
        raise RuntimeError(f'Wrong PE architecture: {path}')
    optional = pe + 24
    if struct.unpack_from('<H', data, optional)[0] != 0x20b:
        raise RuntimeError('Expected PE32+')
    rva, _ = struct.unpack_from('<II', data, optional + 112 + 8)
    sections = [struct.unpack_from('<IIII', data, optional + optional_size + 40*i + 8) for i in range(count)]
    def locate(address):
        return next(raw + address - va for vsize, va, rsize, raw in sections if va <= address < va + max(vsize, rsize))
    at = locate(rva)
    imports = []
    while any(data[at:at+20]):
        name = locate(struct.unpack_from('<I', data, at + 12)[0])
        imports.append(data[name:data.index(b'\0', name)].decode().lower())
        at += 20
    if not imports or any(not (name == 'kernel32.dll' or name.startswith('api-ms-win-crt-')) for name in imports):
        raise RuntimeError(f'Non-system DLL imports: {imports}')
    print(f'{path.name}: {digest(data)}, {len(data)} bytes; Windows system DLLs only')

@functools.cache
def fetch_source(commit, name, expected):
    url = f'https://raw.githubusercontent.com/soasme/manyan/{commit}/{name}'
    for attempt in range(2):
        try:
            with urllib.request.urlopen(url, timeout=60) as response:
                content = response.read()
            break
        except urllib.error.HTTPError as error:
            delay = error.headers.get('Retry-After', '30')
            error.close()
            if error.code not in (429, 503) or attempt or len(delay) > 3 or not delay.isdecimal() or int(delay) > 60:
                raise
            if error.code == 503:
                delay = max(5, int(delay))
                url = urllib.request.Request(
                    f'https://api.github.com/repos/soasme/manyan/contents/{name}?ref={commit}',
                    headers={'Accept': 'application/vnd.github.raw+json'})
            print(f'Manyan source returned HTTP {error.code}. Waiting {delay}s before one retry.', file=sys.stderr)
            time.sleep(int(delay))
    if digest(content) != expected:
        raise RuntimeError(f'Unexpected Manyan source checksum: {name}')
    return content

def build(target, directory, source_dir, audit_dir=None, header_audit_dir=None, identity=None):
    output = directory / target['name']
    with tempfile.TemporaryDirectory(prefix='chisel-manyan-build-') as tmp:
        work = pathlib.Path(tmp)
        for name, expected in MANIFEST['sources'].items():
            if source_dir:
                content = (source_dir / name).read_bytes()
                if digest(content) != expected:
                    raise RuntimeError(f'Unexpected Manyan source checksum: {name}')
            else:
                content = fetch_source(MANIFEST["sourceCommit"], name, expected)
            (work / name).write_bytes(content)
        # MinGW in Zig 0.17 no longer exposes the old two-argument _setjmp on ARM64.
        # Preserve Manyan's non-SEH setjmp/longjmp semantics with the public macros.
        source = work / 'manyan.c'
        original = source.read_bytes()
        before = b"#define sigsetjmp(env, savemask) _setjmp(env, NULL)   /* longjmp restores, as POSIX's, without unwinding */"
        after = b"#define sigsetjmp(env, savemask) setjmp(env)   /* MinGW non-SEH setjmp/longjmp pair */"
        if original.count(before) != 1:
            raise RuntimeError('Unexpected Manyan setjmp source')
        patched = original.replace(before, after)
        if digest(patched) != MANIFEST['patchedManyanSha256']:
            raise RuntimeError('Unexpected patched Manyan source checksum')
        source.write_bytes(patched)
        exe = f'manyan-{target["arch"]}.exe'
        compiler_flags = [sys.executable, '-m', 'ziglang', 'cc', '-D__USE_MINGW_SETJMP_NON_SEH',
                          '-target', f'{target["arch"]}-windows-gnu', '-O2', '-std=c11', '-static', '-g0']
        command = [*compiler_flags, '-s', '-Wl,--stack,67108864', 'manyan.c', 'manyan-std.c',
                   '-lm', '-o', exe]
        if audit_dir is None:
            subprocess.run(command, cwd=work, check=True)
        else:
            from manyan_link_audit import audit_link, capture_original_driver
            driver_log = capture_original_driver(command, work, target, audit_dir)
            verify(work / exe, target)
            audit_link(driver_log, work, exe, target, audit_dir, verify, build_identity=identity)
        verify(work / exe, target)
        if header_audit_dir is not None:
            from manyan_header_audit import observe
            observe(compiler_flags, work, target, header_audit_dir, MANIFEST['sources'],
                    MANIFEST['patchedManyanSha256'])
            verify(work / exe, target)
        shutil.copyfile(work / exe, output)
    verify(output, target)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--arch', choices=['x64', 'arm64', 'all'], default='all', type=str.lower)
    parser.add_argument('--out-dir', required=True, type=pathlib.Path)
    parser.add_argument('--source-dir', type=pathlib.Path)
    parser.add_argument('--verify-only', action='store_true')
    parser.add_argument('--audit-dir', type=pathlib.Path, help='Linux audit-only relink evidence directory; never publishes')
    parser.add_argument('--header-audit-dir', type=pathlib.Path, help='Read-only Linux preprocessor evidence')
    parser.add_argument('--replica', choices=['a', 'b'], help='CI execution label for signed evidence')
    args = parser.parse_args()
    identity = None
    if args.replica:
        if not args.audit_dir or args.arch != 'all':
            parser.error('--replica requires one audited build of both architectures')
        identity = {"replica": args.replica, "execution": uuid.uuid4().hex, "source": os.environ["GITHUB_SHA"],
                    "run": os.environ["GITHUB_RUN_ID"], "attempt": os.environ["GITHUB_RUN_ATTEMPT"]}
    if args.audit_dir and (args.verify_only or not sys.platform.startswith('linux')):
        parser.error('--audit-dir requires a Linux build (not --verify-only)')
    if args.header_audit_dir and (args.verify_only or not sys.platform.startswith('linux')):
        parser.error('--header-audit-dir requires a Linux build (not --verify-only)')
    directory = args.out_dir.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    if not args.verify_only:
        version = subprocess.check_output([sys.executable, '-m', 'ziglang', 'version'], text=True).strip()
        if version != MANIFEST['zigVersion']:
            raise RuntimeError(f'Expected Zig {MANIFEST["zigVersion"]}, got {version}')
    for arch, target in MANIFEST['targets'].items():
        if args.arch in ['all', arch]:
            if args.verify_only:
                verify(directory / target['name'], target)
            else:
                build(target, directory, args.source_dir,
                      audit_dir=args.audit_dir.resolve() if args.audit_dir else None,
                      header_audit_dir=args.header_audit_dir.resolve() if args.header_audit_dir else None,
                      identity=identity)
