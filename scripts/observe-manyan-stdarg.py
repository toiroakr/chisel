"""Read-only stdarg and runtime header controls in a disposable Zig 0.17.1 venv.

An identical executable is evidence for this pinned build, not legal clearance.
No experimental candidate is supplied to a publisher or uploaded.
"""
import argparse
from contextlib import contextmanager
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tarfile

from manyan_zig_text import archive_members

HEADER = "libc/include/any-windows-any/stdarg.h"
LLVM_HEADER = "include/stdarg.h"
ORIGINAL = (4456, "a8d9a1579cba5e022684e5b01b6a210a3939a6513f3a5edb7590bd3fb5b18f4b")
REPLACEMENT = (2497, "ce6e43d79dc89b50208ecf259b1ffd519f5a78cd3a2c7fcaac6386f376b89fef")
CACHE_SOURCE = "b4bd804eeb36681da5256ca7fea487267e84f71c3d7280e7459a0cbc0a7acf94"
FILE = struct.Struct("<QQq16sB")
# Independently observed in four clean local cross-builds (both arches).
REVIEWED_RECORDS = {
    4456: (189, "3604edf3dd94a926ded41727b6ace962"),
    2497: (189, "330f52a3f70034ed545aaa01393382c8"),
}
MANIFEST = json.loads((Path(__file__).resolve().parents[1] / "src/manyan-windows.json").read_text())


def sha(data):
    return hashlib.sha256(data).hexdigest()


def inventory(root):
    result = {}
    for path in root.rglob("*"):
        if path.is_symlink():
            raise RuntimeError(f"Unexpected symlink in disposable library: {path}")
        if path.is_file():
            result[path.relative_to(root).as_posix()] = sha(path.read_bytes())
    return result


def assert_inventory(before, after, replacement):
    expected = dict(before)
    if expected.get(HEADER) != ORIGINAL[1]:
        raise RuntimeError("Unknown original header")
    expected[HEADER] = sha(replacement)
    if after != expected:
        raise RuntimeError("Unexpected library mutation")


def parse_manifest(data):
    """0.17.1 std/Build/Cache.zig File, Linux x64 little-endian.

    File's align(1) fields are size, inode, mtime, digest, flags and
    NUL-terminated relative path. A final zero terminates the manifest.
    Empty files are incomplete cache entries, not evidence.
    """
    if not data:
        return []
    records = []
    offset = 0
    while offset + 1 < len(data):
        if offset + FILE.size >= len(data):
            raise ValueError("Truncated cache manifest")
        size, _, _, digest, flags = FILE.unpack_from(data, offset)
        start = offset + FILE.size
        end = data.index(b"\x00", start)
        # Prefix index 1 (flags=4) is the Zig lib root in observed manifests.
        path = data[start:end].decode("utf-8")
        records.append((path, size, digest.hex(), flags))
        offset = end + 1
    if offset + 1 != len(data) or data[offset] != 0:
        raise ValueError("Missing manifest terminator")
    return records


INPUT_PINS = {
    "x64": "f526c4645759f0645e4d627af051f44c721b22ae58fd0c33e5d5d9ef9f5047f6",
    "arm64": "8466f33a8d55866f68b69abc93bdd3640dc73dd7da4737f1900b385551d8be5a",
}


def input_digest(manifests, expected_size):
    inputs = []
    source_root = None
    for label, records in manifests:
        normalized = []
        for name, size, digest, flags in records:
            if flags == 0:
                match = re.fullmatch(r"(/tmp/chisel-manyan-build-[a-z0-9_]{8})/(manyan(?:-std)?[.][ch])", name)
                if not match or source_root not in (None, match[1]):
                    raise RuntimeError("Unexpected Manyan build input path")
                source_root, name = match.groups()
            if name == HEADER:
                if (flags, size, digest) != (4, expected_size, REVIEWED_RECORDS[expected_size][1]):
                    raise RuntimeError("Unexpected Windows stdarg input")
                size, digest = ORIGINAL[0], REVIEWED_RECORDS[ORIGINAL[0]][1]
            normalized.append((name, size, digest, flags))
        inputs.append((label, [normalized[:1], sorted(normalized[1:])]))
    return sha(json.dumps(sorted(inputs), separators=(",", ":")).encode())


def verify_inputs(manifests, arch, expected_size):
    digest = input_digest(manifests, expected_size)
    if digest != INPUT_PINS[arch]:
        raise RuntimeError("Unexpected Manyan compilation inputs")
    return digest


def inspect_caches(caches, output):
    entries = []
    manifests = []
    with tarfile.open(output / "cache-manifests.tar.gz", "w:gz") as archive:
        for label, cache in caches.items():
            for path in sorted((cache / "h").iterdir()):
                if not path.is_file() or path.is_symlink():
                    raise RuntimeError(f"Invalid manifest entry: {path}")
                data = path.read_bytes()
                member = tarfile.TarInfo(f"{label}/{path.name}")
                member.size = len(data)
                archive.addfile(member, io.BytesIO(data))
                records = parse_manifest(data)
                manifests.append((label, records))
                selected = [(size, digest) for name, size, digest, flags in records
                            if name == HEADER and flags == 4]
                for size, digest in selected:
                    entries.append({"cache": label, "manifest": path.name, "size": size, "digest": digest})
    return entries, manifests


def check_observation(entries, expected_size):
    observed = {entry["size"] for entry in entries}
    expected_count, expected_digest = REVIEWED_RECORDS[expected_size]
    if observed != {expected_size}:
        raise RuntimeError(f"Missing or mixed Windows stdarg evidence: {observed}")
    if len(entries) != expected_count or len({(entry["cache"], entry["manifest"]) for entry in entries}) != expected_count:
        raise RuntimeError("Windows stdarg manifest count changed")
    if {entry["digest"] for entry in entries} != {expected_digest}:
        raise RuntimeError("Unexpected manifest digest for Windows stdarg")


GUID_REFERENCES = {
    "x64": "ac5a3ba9056f7b7a1801d74cee24506e98cbad647dfbfea366d7e044da28ee7f",
    "arm64": "f5f5d1109450d3d93acf7d9f3b2e07a773f48e28ad5eb7ce6cd775cc679b45b8",
}
GUID_DEBUG = {
    "x64": "e369141595240ccb768184a28008fdc9c234079bae0e853d9063d382ddecef56",
    "arm64": "aee494e363cc33ebcfb7cade871a4b58234eebaf6f4dff030692fbb39287895f",
}
GUID_VALUES = {
    "amstrmid": "d0196be5595996be75af22bff98ec7064fcd93cd2291cc8320caa68eb1cc3de9",
    "uuid": "1a84e7364196a5249f5a565ab49d495e46d536baab30b629c737c42abddb77ab",
    "strmiids": "9395077d5627f466841414af3567617e9c4f6297dea08a87d5e8b7c8d0777519",
    "dxguid": "c2f5bbd009f43a62d184cb49af19f0e89cf2893ebed6db9ec50155c33ef05795",
    "wia-uuid": "e7f097c6a69153410c622e3c4176dfa88b8377c0e814e56579b7e015aefc2b7c",
    "wmcodecdspuuid": "cb730b92932ca04ec905f40fb88e448dc6d619e85db302e57bed2f0a490a13d0",
}
WINE_HEADERS = {
    "libc/include/any-windows-any/" + name + ".h" for name in (
        "amaudio", "d2dbasetypes", "d3d10_1shader", "d3d10misc", "d3d11shader", "d3d9",
        "d3d9caps", "d3d9types", "ddraw", "dsound", "propkey", "uiautomation", "uiautomationcoreapi", "wia")
}


def guid_references(manifests, arch):
    refs = []
    for _, records in manifests:
        names = [name for name, _, _, flags in records if flags == 4]
        headers = sorted(WINE_HEADERS.intersection(names))
        if headers:
            refs.append([records[0][0], sum(n.endswith(".c") for n in names), headers])
    refs.sort()
    if sha(json.dumps(refs, separators=(",", ":")).encode()) != GUID_REFERENCES[arch]:
        raise RuntimeError("Wine header compilation units changed")
    return refs


def constant_digest(values):
    return sha(b"".join(bytes([len(value)]) + value for value in sorted(values)))


LIBSRC_EXTRA = {
    "activeds-uuid", "atsmedia-uuid", "bits", "bth-uuid", "cguid-uuid", "comcat-uuid", "ctxtcall-uuid",
    "devguid", "dmoguids", "docobj-uuid", "dxva-uuid", "exdisp-uuid", "extras-uuid", "fwp-uuid",
    "hlguids-uuid", "hlink-uuid", "ksuser", "locationapi", "mfuuid", "mlang-uuid", "msctf-uuid",
    "mshtmhst-uuid", "mshtml-uuid", "msxml-uuid", "msxml2", "msxml6", "netcfg-uuid", "netcon-uuid",
    "ntddkbd-uuid", "ntddmou-uuid", "ntddpar-uuid", "ntddscsi-uuid", "ntddser-uuid", "ntddstor-uuid",
    "ntddvdeo-uuid", "oaidl-uuid", "objidl-uuid", "objsafe-uuid", "ocidl-uuid", "oleacc-uuid",
    "olectlid-uuid", "oleidl-uuid", "portabledeviceguids", "power-uuid", "powrprof-uuid", "sapi",
    "sensorsapi", "shell32", "taskschd", "uianimation-uuid", "usbcamdi-uuid", "usbiodef-uuid",
    "vds-uuid", "virtdisk-uuid", "vss-uuid", "wbemuuid", "windowscodecs",
}
LIBSRC_DIGEST = "4890c2f6647c822e8a8a521bb295a0e41a9b6e3c97e03bb9bbef9bb10621ea13"
LIBSRC_FORMAT_IDS = "ebdb39589e1ed1d121fae7e0a05975add9fd04c2204145432c8302ee53fcee3a"


def check_libsrc_records(manifests, stems):
    sources = []
    for label, records in manifests:
        if label != "ZIG_GLOBAL_CACHE_DIR" or not records:
            continue
        names = [name for name, _, _, flags in records if flags == 4 and name.endswith(".c")]
        if names == [records[0][0]] and records[0][3] == 4:
            sources.extend(names)
    for stem in sorted(stems):
        if sources.count(f"libc/mingw/libsrc/{stem}.c") != 1:
            raise RuntimeError(f"Expected one direct libsrc record for {stem}")


def libsrc_digest(values):
    pins = {stem: constant_digest(data) for stem, data in values.items()}
    return sha(json.dumps(pins, sort_keys=True, separators=(",", ":")).encode())


def check_libsrc_values(values):
    if libsrc_digest(values) != LIBSRC_DIGEST:
        raise RuntimeError("Unexpected libsrc constant inventory")


def guid_observation(cache, manifests, arch, binary):
    spec = importlib.util.spec_from_file_location("guid", Path(__file__).with_name("verify-z3-windows-guid-exclusion.py"))
    guid = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guid)
    refs = guid_references(manifests, arch)
    units = {}
    by_stem = {}
    for stem in (*GUID_VALUES, *sorted(LIBSRC_EXTRA)):
        paths = list((cache / "o").glob(f"*/{stem}.obj"))
        if (len(paths) != 1 or not paths[0].is_file() or paths[0].is_symlink()
                or paths[0].parent.is_symlink() or (cache / "o").is_symlink()):
            raise RuntimeError(f"Expected one regular cached GUID object for {stem}")
        obj = paths[0].read_bytes()
        values = guid.coff_constants(obj, guid.TARGETS[arch][1], manyan_debug=GUID_DEBUG[arch])
        pin = constant_digest(values)
        if stem in GUID_VALUES and pin != GUID_VALUES[stem]:
            raise RuntimeError(f"GUID constants changed for {stem}")
        units[stem] = {"objectSha256": sha(obj), "values": len(values), "valuesSha256": pin}
        by_stem[stem] = values
    check_libsrc_records(manifests, by_stem)
    check_libsrc_values(by_stem)
    original = set().union(*(by_stem[stem] for stem in GUID_VALUES))
    count = guid.verify_reviewed_exclusions(binary, original)
    constants = set().union(*by_stem.values())
    formats = guid.verify_excluded(binary, constants)
    if sha(b"".join(sorted(formats))) != LIBSRC_FORMAT_IDS:
        raise RuntimeError("Unexpected libsrc format IDs")
    return {"references": refs, "units": {k: units[k] for k in GUID_VALUES}, "nonzeroValues": len(original),
            "formatIds": count, "formatIdsSha256": guid.FORMAT_IDS_SHA256,
            "valuesSha256": constant_digest(original), "executableSha256": sha(binary),
            "libsrc": {"additionalUnits": {k: units[k] for k in sorted(LIBSRC_EXTRA)},
                       "unitsSha256": LIBSRC_DIGEST, "nonzeroValues": len(constants),
                       "valuesSha256": constant_digest(constants), "formatIds": len(formats),
                       "formatIdsSha256": LIBSRC_FORMAT_IDS}}


CONTROL_SOURCES = (
    "libc/mingw/crt/crt_handler.c", "libc/mingw/crt/crtexe.c", "libc/mingw/crt/dllargv.c",
    "libc/mingw/crt/gccmain.c", "libc/mingw/crt/natstart.c", "libc/mingw/crt/pesect.c",
    "libc/mingw/crt/pseudo-reloc.c", "libc/mingw/misc/mingw-access.c",
    "libc/mingw/misc/ucrt__getmainargs.c", "libc/mingw/misc/ucrt_amsg_exit.c",
)
SOURCE_PIN = "07bb77738163ffffb9e92fe65dea6b9ab43122c42a0b0558eec656b9bfc5009f"
PREFIX = b"#ifndef WIN32_LEAN_AND_MEAN\n#define WIN32_LEAN_AND_MEAN 1\n#endif\n#line 1\n"
RUNTIME_INPUT_PINS = {
    "x64": "3bb6b47e7171de51b2fa9aa7e7dcfa05c3937ca8ec4c0682eea07f4812333ed9",
    "arm64": "78473f6d7d2c175ccae40a321c5d368023ecf0b75030003f4b14dccf6e1d2a74",
}


@contextmanager
def runtime_sources(root, initial):
    originals = {name: (root / name).read_bytes() for name in CONTROL_SOURCES}
    hashes = {name: sha(data) for name, data in originals.items()}
    if sha(json.dumps(hashes, sort_keys=True, separators=(",", ":")).encode()) != SOURCE_PIN:
        raise RuntimeError("Unexpected MinGW runtime source")
    expected = dict(initial)
    try:
        for name, data in originals.items():
            (root / name).write_bytes(PREFIX + data)
            expected[name] = sha(PREFIX + data)
        if inventory(root) != expected:
            raise RuntimeError("Unexpected runtime library mutation")
        yield expected
    finally:
        for name, data in originals.items():
            (root / name).write_bytes(data)
        if inventory(root) != initial:
            raise RuntimeError("Disposable library changed during runtime control")


def runtime_payloads(cache, count):
    archives = list(cache.rglob("libmingw32.lib"))
    if len(archives) != 1:
        raise RuntimeError("Expected one MinGW archive")
    if archives[0].is_symlink() or not archives[0].is_file():
        raise RuntimeError("Invalid MinGW archive")
    members = sorted([name, sha(data)] for name, data in archive_members(archives[0].read_bytes()))
    if len(members) != count:
        raise RuntimeError("Unexpected MinGW archive member count")
    paths = list(cache.rglob("crt2.obj"))
    if any(p.is_symlink() or not p.is_file() for p in paths):
        raise RuntimeError("Invalid startup object")
    startup = [sha(p.read_bytes()) for p in paths]
    if len(startup) != 2 or len(set(startup)) != 1:
        raise RuntimeError("Expected two identical startup objects")
    return {"members": members, "startup": startup}


def run_build(work, evidence, arch, variant, root, selected, initial, *, baseline=None):
    header = root / HEADER
    header.write_bytes(selected)
    assert_inventory(initial, inventory(root), selected)
    folder = work / variant
    out = evidence / variant
    folder.mkdir()
    out.mkdir()
    caches = {name: folder / location for name, location in
              (("ZIG_GLOBAL_CACHE_DIR", "global"), ("ZIG_LOCAL_CACHE_DIR", "local"))}
    for path in caches.values():
        path.mkdir()
    env = dict(os.environ, **{name: str(path) for name, path in caches.items()})
    builder = Path(__file__).with_name("build-manyan-windows.py")
    destination = folder / "candidate"
    with (out / "build.log").open("wb") as log:
        result = subprocess.run([sys.executable, str(builder), "--arch", arch, "--out-dir", str(destination)],
                                env=env, stdout=log, stderr=subprocess.STDOUT, check=False)
    assert_inventory(initial, inventory(root), selected)
    target = MANIFEST["targets"][arch]
    exe = destination / target["name"]
    reduced = variant in ("lean-runtime", "combined")
    replaced = variant in ("llvm-header", "combined")
    changed = (len(CONTROL_SOURCES) if reduced else 0) + int(replaced)
    report = {"variant": variant, "arch": arch, "exitCode": result.returncode,
              "headerBytes": len(selected), "headerSha256": sha(selected),
              "unchangedLibraryFiles": len(initial) - changed, "expectedSize": target["size"],
              "expectedSha256": target["sha256"], "sourceCommit": os.environ.get("GITHUB_SHA"),
              "sourceRef": os.environ.get("GITHUB_REF"), "event": os.environ.get("GITHUB_EVENT_NAME"),
              "runId": os.environ.get("GITHUB_RUN_ID"), "runAttempt": os.environ.get("GITHUB_RUN_ATTEMPT")}
    if exe.is_file():
        data = exe.read_bytes()
        report.update({"bytes": len(data), "sha256": sha(data)})
        exe.unlink()  # never retain an experimental executable in evidence
    report["outcome"] = "build-or-verification-failed"
    try:
        entries, manifests = inspect_caches(caches, out)
        report["manifestCount"] = len({(entry["cache"], entry["manifest"]) for entry in entries})
        report["manifestWindowsStdargSizes"] = sorted({entry["size"] for entry in entries})
        (out / "windows-stdarg-records.json").write_text(json.dumps(entries, indent=2) + "\n")
        if (result.returncode != 0 or
                (report.get("bytes"), report.get("sha256")) != (target["size"], target["sha256"])):
            raise RuntimeError("No exact executable result; see build log and raw manifests")
        if (len(selected), sha(selected)) != (REPLACEMENT if replaced else ORIGINAL):
            raise RuntimeError(f"Wrong Windows stdarg header for {variant}")
        check_observation(entries, len(selected))
        cache = caches["ZIG_GLOBAL_CACHE_DIR"]
        if reduced:
            observed = input_digest(manifests, len(selected))
            if observed != RUNTIME_INPUT_PINS[arch]:
                raise RuntimeError("Unexpected reduced runtime compilation inputs")
            report["compilationInputsSha256"] = observed
        else:
            report["compilationInputsSha256"] = verify_inputs(manifests, arch, len(selected))
            guid = guid_observation(cache, manifests, arch, data)
        payloads = runtime_payloads(cache, {"x64": 440, "arm64": 388}[arch])
        if variant != "original" and payloads != baseline:
            raise RuntimeError(f"{variant} runtime differs from original objects")
        (out / "runtime-objects.json").write_text(json.dumps(payloads, indent=2) + "\n")
        report["runtimeObjectsSha256"] = sha((out / "runtime-objects.json").read_bytes())
        if not reduced:
            report["guidExclusion"] = guid
        report["outcome"] = "exact-byte-match"
    except (RuntimeError, OSError, ValueError, struct.error) as error:
        report["validationError"] = str(error)
        raise
    finally:
        (out / "observation.json").write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps(report, indent=2), flush=True)
    return payloads


def require_separate_directories(work, out):
    if out.is_relative_to(work) or work.is_relative_to(out):
        raise RuntimeError("Evidence directory must be separate from build cache and candidates")


def run_controls(work, out, arch, root, original, replacement):
    initial = inventory(root)
    try:
        baseline = run_build(work, out, arch, "original", root, original, initial)
        run_build(work, out, arch, "llvm-header", root, replacement, initial, baseline=baseline)
        (root / HEADER).write_bytes(original)
        with runtime_sources(root, initial) as expected:
            run_build(work, out, arch, "lean-runtime", root, original, expected, baseline=baseline)
            try:
                run_build(work, out, arch, "combined", root, replacement, expected, baseline=baseline)
            finally:
                (root / HEADER).write_bytes(original)
    finally:
        (root / HEADER).write_bytes(original)
        if inventory(root) != initial:
            raise RuntimeError("Disposable library restoration mismatch")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arch", choices=["x64", "arm64"], required=True)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--out-dir", type=Path, required=True)
    args = parser.parse_args()
    work = args.work_dir.resolve()
    out = args.out_dir.resolve()
    if (sys.prefix == sys.base_prefix or not Path(sys.prefix).resolve().is_relative_to(work)
            or os.environ.get("CHISEL_MANYAN_STDARG_EXPERIMENT") != "disposable-candidate-only"
            or os.environ.get("GITHUB_EVENT_NAME") == "push"
            or not sys.platform.startswith("linux") or os.uname().machine != "x86_64"):
        raise RuntimeError("Require a disposable Linux x64 venv and advisory event")
    require_separate_directories(work, out)
    out.mkdir(parents=True, exist_ok=False)
    spec = importlib.util.find_spec("ziglang")
    if not spec or not spec.submodule_search_locations:
        raise RuntimeError("Missing pinned Zig installation")
    root = (Path(next(iter(spec.submodule_search_locations))) / "lib").resolve()
    if not root.is_relative_to(Path(sys.prefix).resolve()):
        raise RuntimeError("Unexpected toolchain path")
    if subprocess.check_output([sys.executable, "-m", "ziglang", "version"], text=True).strip() != "0.17.1":
        raise RuntimeError("Expected Zig 0.17.1")
    original = (root / HEADER).read_bytes()
    replacement = (root / LLVM_HEADER).read_bytes()
    if ((len(original), sha(original)) != ORIGINAL or (len(replacement), sha(replacement)) != REPLACEMENT
            or sha((root / "std/Build/Cache.zig").read_bytes()) != CACHE_SOURCE):
        raise RuntimeError("Unknown header or binary cache source")
    run_controls(work, out, args.arch, root, original, replacement)


if __name__ == "__main__":
    main()
