"""Experimental pinned Linux-to-Windows Z3 build; does not publish releases."""
import argparse
import hashlib
import os
import pathlib
import shlex
import shutil
import struct
import subprocess
import sys
import tarfile
import tempfile
import urllib.request

VERSION = "5.5.0"
SOURCE_SHA256 = "ae601820dab340a831df42f7d2f74ff13a523a2616dcec98002b0fb66db2c83d"
SOURCE_URL = f"https://github.com/Z3Prover/z3/releases/download/z3-{VERSION}/z3-{VERSION}-source.tar.gz"
SOURCE_SIZE = 13981498
TARGETS = {"x64": ("x86_64", 0x8664), "arm64": ("aarch64", 0xAA64)}
# Independent clean-build gate: https://github.com/toiroakr/chisel/actions/runs/51228794100
PINNED = {
    "x64": (34695680, "fa86ed7f18bc4e89f40cf8a4a6f0d4dca6672edc183265b3f838a666d73536f0"),
    "arm64": (32656896, "c1598fdaf3cbf8f319745b55ae73a1e6ae913a23b3fdb1ad190030fe4e534aa0"),
}
SYSTEM_DLLS = {"kernel32.dll", "ntdll.dll", "dbghelp.dll", "advapi32.dll", "bcrypt.dll",
               "user32.dll", "ws2_32.dll", "shell32.dll", "ucrtbase.dll", "msvcrt.dll"}


def verify(path, arch):
    data = path.read_bytes()
    def unpack(fmt, offset):
        return struct.unpack_from(fmt, data, offset)
    if data[:2] != b"MZ":
        raise RuntimeError("Not a PE executable")
    pe, = unpack("<I", 60)
    if data[pe:pe+4] != b"PE\0\0":
        raise RuntimeError("Invalid PE signature")
    machine, count, _, _, _, optional_size, _ = unpack("<HHIIIHH", pe+4)
    opt = pe+24
    if machine != TARGETS[arch][1] or unpack("<H", opt)[0] != 0x20B:
        raise RuntimeError(f"Wrong PE32+ architecture: {machine:#x}")
    sections = [unpack("<IIII", opt+optional_size+40*i+8) for i in range(count)]
    image_base, = unpack("<Q", opt+24)
    def offset(rva):
        for vsize, va, rsize, raw in sections:
            if va <= rva < va + min(vsize or rsize, rsize):
                result = raw+rva-va
                if result < len(data):
                    return result
        raise RuntimeError(f"Invalid PE RVA {rva:#x}")
    def dll(rva):
        start = offset(rva)
        end = data.index(b"\0", start, min(start+256, len(data)))
        return data[start:end].decode("ascii").lower()
    imports = set()
    # IMAGE_DIRECTORY_ENTRY_IMPORT and IMAGE_DIRECTORY_ENTRY_DELAY_IMPORT.
    for directory, descriptor_size in [(1, 20), (13, 32)]:
        if 112+8*(directory+1) > optional_size:
            continue
        rva, size = unpack("<II", opt+112+8*directory)
        if not rva:
            continue
        pointer = offset(rva)
        for i in range(size//descriptor_size):
            at = pointer+i*descriptor_size
            descriptor = data[at:at+descriptor_size]
            if len(descriptor) != descriptor_size:
                raise RuntimeError("Truncated PE import descriptor")
            if not any(descriptor):
                break
            if directory == 1:
                name, = unpack("<I", at+12)
            else:
                attributes, name = unpack("<II", at)
                if not attributes & 1:
                    name -= image_base
            imports.add(dll(name))
        else:
            raise RuntimeError("Unterminated PE import directory")
    extra = sorted(name for name in imports if name not in SYSTEM_DLLS and
                   not name.startswith(("api-ms-win-crt-", "api-ms-win-core-")))
    if not imports or extra:
        raise RuntimeError(f"Non-system or missing PE DLL imports: {extra or sorted(imports)}")
    digest = hashlib.sha256(data).hexdigest()
    if (len(data), digest) != PINNED[arch]:
        raise RuntimeError(f"Z3 {arch} binary differs from the independently verified build: {len(data)} bytes SHA-256 {digest}")
    print(f"{path}: {len(data)} bytes SHA-256 {digest}")
    print("System DLL imports:", ", ".join(sorted(imports)))
    return sorted(imports)


def source_archive(path):
    if not path.exists():
        with urllib.request.urlopen(SOURCE_URL, timeout=120) as response:
            data = response.read(SOURCE_SIZE+1)
        if len(data) != SOURCE_SIZE or hashlib.sha256(data).hexdigest() != SOURCE_SHA256:
            raise RuntimeError("Invalid Z3 source archive")
        path.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(dir=path.parent, prefix=path.name + '.', delete=False) as output:
            temporary = pathlib.Path(output.name)
        try:
            temporary.write_bytes(data)
            os.replace(temporary, path)
        finally:
            temporary.unlink(missing_ok=True)
    data = path.read_bytes()
    if len(data) != SOURCE_SIZE or hashlib.sha256(data).hexdigest() != SOURCE_SHA256:
        raise RuntimeError("Invalid Z3 source archive")


def prepare_source(work_dir, archive_path):
    source = work_dir / f"z3-z3-{VERSION}"
    marker = ".chisel-source-sha256"
    if not source.exists():
        # Only expose a complete extraction. An interruption leaves at most
        # a temporary sibling, never a partially populated source cache.
        with tempfile.TemporaryDirectory(dir=work_dir, prefix="z3-source-") as temporary:
            with tarfile.open(archive_path) as archive:
                archive.extractall(temporary, filter="data")
            extracted = pathlib.Path(temporary) / source.name
            (extracted / marker).write_text(SOURCE_SHA256 + "\n")
            extracted.rename(source)
    if source.is_symlink() or not (source / marker).is_file() or (source / marker).read_text().strip() != SOURCE_SHA256:
        raise RuntimeError(f"Invalid extracted source cache: remove {source} and retry")
    return source


def build_tools():
    # Do not resolve sys.executable: in a venv it can be a symlink to the
    # system interpreter, but the pinned console scripts live beside it.
    root = pathlib.Path(sys.executable).parent
    cmake, ninja = root / "cmake", root / "ninja"
    if not cmake.is_file() or not ninja.is_file():
        raise RuntimeError("Install the pinned CMake and Ninja wheels into the Python environment")
    if not subprocess.check_output([str(cmake), "--version"], text=True).startswith("cmake version 4.5.1\n"):
        raise RuntimeError("Expected CMake 4.5.1")
    if subprocess.check_output([str(ninja), "--version"], text=True).strip() != "1.13.2.git.kitware.jobserver-pipe-1":
        raise RuntimeError("Expected pinned PyPI Ninja 1.13.2 (Kitware jobserver build)")
    return str(cmake), str(ninja)


def build(args, arch, cmake, ninja):
    processor, _ = TARGETS[arch]
    source = prepare_source(args.work_dir, args.source_archive)
    work = args.work_dir / arch
    work.mkdir(exist_ok=True)
    wrapper = work / "cxx"
    wrapper.write_text("#!/bin/sh\nexec " + shlex.quote(sys.executable) +
                       f" -m ziglang c++ -target {processor}-windows-gnu \"$@\"\n")
    wrapper.chmod(0o755)
    builddir = work / "build"
    flags = shlex.join(["-O3", "-DNDEBUG", "-g0", f"-ffile-prefix-map={source}=/z3-source",
                        f"-ffile-prefix-map={builddir}=/z3-build"])
    subprocess.run([cmake, "-S", str(source), "-B", str(builddir), "-G", "Ninja",
                    f"-DCMAKE_MAKE_PROGRAM={ninja}",
                    "-DCMAKE_SYSTEM_NAME=Windows", f"-DCMAKE_SYSTEM_PROCESSOR={processor}",
                    f"-DCMAKE_CXX_COMPILER={wrapper}", "-DCMAKE_BUILD_TYPE=Release",
                    f"-DCMAKE_CXX_FLAGS_RELEASE={flags}",
                    "-DBUILD_SHARED_LIBS=OFF", "-DZ3_BUILD_TEST_EXECUTABLES=OFF",
                    "-DZ3_USE_LIB_GMP=OFF", "-DZ3_INCLUDE_GIT_HASH=OFF", "-DZ3_INCLUDE_GIT_DESCRIBE=OFF",
                    "-DCMAKE_EXE_LINKER_FLAGS=-static -g0 -s -Wl,--stack,8388608"], check=True)
    subprocess.run([cmake, "--build", str(builddir), "--target", "shell", "--parallel", str(args.jobs)], check=True)
    result = builddir / "z3.exe"
    verify(result, arch)
    shutil.copyfile(result, args.out_dir / f"z3-{VERSION}-windows-{arch}.exe")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arch", choices=["x64", "arm64", "all"], default="all")
    parser.add_argument("--work-dir", type=pathlib.Path, default=pathlib.Path(".z3-windows-build"))
    parser.add_argument("--out-dir", type=pathlib.Path, required=True)
    parser.add_argument("--source-archive", type=pathlib.Path)
    parser.add_argument("--jobs", type=int, default=max(1, min(4, os.cpu_count() or 1)))
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    args.out_dir = args.out_dir.resolve()
    args.work_dir = args.work_dir.resolve()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    archs = list(TARGETS) if args.arch == "all" else [args.arch]
    if args.verify_only:
        for arch in archs:
            verify(args.out_dir / f"z3-{VERSION}-windows-{arch}.exe", arch)
        return
    if sys.platform != "linux":
        raise RuntimeError("This experimental cross-build is pinned for Linux")
    if subprocess.check_output([sys.executable, "-m", "ziglang", "version"], text=True).strip() != "0.15.2":
        raise RuntimeError("Expected Zig 0.15.2")
    cmake, ninja = build_tools()
    args.work_dir.mkdir(parents=True, exist_ok=True)
    args.source_archive = (args.source_archive or args.work_dir / "source.tar.gz").resolve()
    source_archive(args.source_archive)
    for arch in archs:
        build(args, arch, cmake, ninja)


if __name__ == "__main__":
    main()
