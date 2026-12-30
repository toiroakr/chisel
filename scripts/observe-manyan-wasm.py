"""Read-only, pinned Manyan 0.38.2 upstream WASM reproduction observation."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

REVISION = "dfffbf1244656137db61029758a6ca32bcaa7fd1"
SDK_REVISION = "777e6e5db7b4990bcaeb1b9998ed642cc84e6629"
LLVM_REVISION = "84ba7b37f02df5a5567e31a1bcfa0f607e578f12"
LLVM_HEADER_DIGEST = "98244dcbf54fd71dbd53472073bdb99793c530f2870756c1fe0862080cd5d203"
UPSTREAM_ARCHIVE = (33022062, "80dc86d6a15382f234688fd491bd30692dc1c9f019c67563ae701176b9964d16")
SDK = Path("/emsdk/upstream/emscripten")
IMAGE = "sha256:3803e37bf748ddee14d31cf712fcab09ca367fca83bbefeb78ce4c1f284e6f3f"
SOURCE = {
    "manyan.c": (2577885, "f4454f60840206dc4b58d713f5a5d185f6c2c623f5017c5d6e19487cd2fc3f44"),
    "manyan-std.c": (120077, "95f4e9da89bdc172de9ba9f1a6590ab487ca84d288c4fb537c9afab980870722"),
    "manyan-cli.c": (171370, "b667c81a97200bbec262bc529c6e066edbf4b94b5d268ea2f776e85b3c834496"),
    "manyan.h": (28916, "6e0f7d8d57940ac1e409a4d7e15c7bd0143ba31e5af90b8587f21d622471f22e"),
    "manyan-std.h": (886, "4b89ef930c580b49303b9d1b868c7df3d0e54e41139d8eae6703dc19c4f3446a"),
    "LICENSE": (1063, "f8f2da286645aed0a9132bbabf4c89096ad1f798513a7450dde121d05ab6fd68"),
}
TARBALL = (828223, "00870d0cb8de4b88ffe95016f8404025f814a97c7f685a366db8c74afb63080b")
PRODUCT = {
    "manyan.wasm": (2537099, "15207f9710508b533dbcc307b610935751906eb7a27668a7ace5da051a67d49c"),
    "manyan.mjs": (76443, "7667647de2f56588bc34aa5cebdb6a9f2a819f2ca074fcf3b4c5da9e17ae20af"),
}
REQUIRED_SDK_PATHS = frozenset({
    "emscripten-version.txt", "emscripten-revision.txt", "LICENSE",
    "system/lib/libc/musl/COPYRIGHT", "system/lib/compiler-rt/LICENSE.TXT",
    "system/lib/libcxx/LICENSE.TXT", "system/lib/libcxxabi/LICENSE.TXT",
    "system/lib/libunwind/LICENSE.TXT",
})
SDK_FILES = {
    "emscripten-version.txt": (8, "f3a69123359a362e32dd3057564ecc2e77dfb5272e4d0b444d855395f56e919d"),
    "emscripten-revision.txt": (41, "1191809a1128d4bef456e42d3cddcd243fbab909fd411073f5ff2238dc8ee51f"),
    "LICENSE": (5093, "620a78084fc7ca97c0b5dea9abf891f3ffcadfdbf305276f099c9c4e12fc1d86"),
    "system/lib/libc/musl/COPYRIGHT": (6196, "b870108ec5e7790e9f9919064f1b9421d62d5f9b0e6c230c6adf7ea2da62e97b"),
    "system/lib/compiler-rt/LICENSE.TXT": (16708, "1a8f1058753f1ba890de984e48f0242a3a5c29a6a8f2ed9fd813f36985387e8d"),
    "system/lib/libcxx/LICENSE.TXT": (16703, "539dd7aed86e8a4f12cbdd0e6c50c189c7d74847e4fecc64ce2c6ee3a01da38b"),
    "system/lib/libcxxabi/LICENSE.TXT": (16706, "e2b35be49f7284a45b7baca8fc7b3ab7440e7902392b2528a457816b5bb2a15c"),
    "system/lib/libunwind/LICENSE.TXT": (16706, "b5efebcaca80879234098e52d1725e6d9eb8fb96a19fce625d39184b705f7b6d"),
}
EXPORTS = """
_main _malloc _free _manyan_explore_args _manyan_initial _manyan_next _manyan_eval
_manyan_check_ir_args _manyan_error _manyan_error_at _manyan_ir_new _manyan_ir_free
_manyan_ir_error _manyan_ir_module _manyan_ir_extends _manyan_ir_add _manyan_ir_constant
_manyan_ir_variable _manyan_ir_param _manyan_ir_define _manyan_ir_function_def
_manyan_ir_recursive _manyan_ir_instance _manyan_ir_assume _manyan_ir_theorem
_manyan_ir_bool _manyan_ir_int _manyan_ir_numeral _manyan_ir_string _manyan_ir_name
_manyan_ir_call _manyan_ir_through _manyan_ir_op _manyan_ir_lambda _manyan_ir_bounds
_manyan_ir_bind _manyan_ir_let _manyan_ir_if _manyan_ir_case _manyan_ir_record
_manyan_ir_record_set _manyan_ir_field _manyan_ir_path _manyan_ir_except _manyan_ir_at
_manyan_ir_fairness _manyan_ir_model_value _manyan_ir_model _manyan_ir_assign
_manyan_ir_replace _manyan_ir_locate _manyan_ir_locate_part _manyan_ir_label
_manyan_ir_assume_prove _manyan_ir_axiom _manyan_ir_nested _manyan_ir_end
_manyan_ir_assign_in _manyan_ir_replace_in
""".split()
FLAGS = [
    "-O3", "-std=c11", "-sSUPPORT_LONGJMP=wasm", "-fwasm-exceptions",
    "-sBINARYEN_EXTRA_PASSES=--one-caller-inline-max-function-size=0,--flexible-inline-max-function-size=0",
    "-sMODULARIZE", "-sEXPORT_ES6", "-sENVIRONMENT=web,worker,node", "-sINVOKE_RUN=0",
    "-sEXIT_RUNTIME", "-sALLOW_MEMORY_GROWTH", "-sMAXIMUM_MEMORY=4GB",
    "-sSTACK_SIZE=64MB", "-sINITIAL_MEMORY=128MB", "-sFORCE_FILESYSTEM",
    "-sEXPORTED_RUNTIME_METHODS=callMain,FS,HEAPU8,HEAPU32,UTF8ToString,stringToNewUTF8",
    "-sEXPORTED_FUNCTIONS=" + ",".join(EXPORTS),
]


def fingerprint(data):
    return len(data), hashlib.sha256(data).hexdigest()


def require_file(path, expected):
    if not path.is_file() or path.is_symlink() or path.stat().st_size != expected[0]:
        raise ValueError(f"Unexpected file type or length: {path.name}")
    data = path.read_bytes()
    if fingerprint(data) != expected:
        raise ValueError(f"Unexpected SHA-256: {path.name}")
    return data


def download(url, path, expected, *, headers=(), stderr=subprocess.PIPE):
    subprocess.run(
        ["curl", "-q", "--fail", "--silent", "--show-error", "--location", "--proto", "=https",
         "--proto-redir", "=https", "--connect-timeout", "20", "--max-time", "120",
         "--retry", "2", "--retry-max-time", "10",
         "--max-filesize", str(expected[0]), "--write-out", "%{http_code}", *headers, url, "-o", str(path)],
        check=True, timeout=130, stdout=subprocess.PIPE, stderr=stderr,
    )
    return require_file(path, expected)


def github_file(path, expected, repo, revision, relative):
    try:
        return download(f"https://raw.githubusercontent.com/{repo}/{revision}/{relative}", path, expected)
    except subprocess.CalledProcessError as error:
        transient = error.returncode == 22 and error.output in (b"500", b"502", b"503", b"504")
        if error.returncode != 63 and not transient:
            raise
        # A capped transfer can leave a matching prefix on disk.
        path.unlink(missing_ok=True)
        reason = f"HTTP {error.output.decode()}" if transient else "size limit"
        print(f"Raw download failed for {relative} ({reason}). Checking GitHub Contents at the pinned commit.",
              file=sys.stderr)
        return download(f"https://api.github.com/repos/{repo}/contents/{relative}?ref={revision}",
                        path, expected, headers=("--header", "Accept: application/vnd.github.raw+json"))


def download_source(path, expected):
    return github_file(path, expected, "soasme/manyan", REVISION, path.name)


def verify_tarball(path):
    require_file(path, TARBALL)
    expected = {**PRODUCT, "LICENSE": SOURCE["LICENSE"]}
    result = {}
    # Never extract archive paths. Require exactly one regular member for each
    # reviewed product and notice, and check bytes independently of tarball pin.
    with tarfile.open(path, "r:gz") as archive:
        for member in archive:
            name = member.name.removeprefix("package/")
            if member.name != f"package/{name}" or name not in expected:
                continue
            if name in result or not member.isfile() or member.size != expected[name][0]:
                raise ValueError(f"Invalid or duplicate package member: {name}")
            with archive.extractfile(member) as f:
                data = f.read(expected[name][0] + 1)
            if fingerprint(data) != expected[name]:
                raise ValueError(f"Unexpected package member digest: {name}")
            result[name] = expected[name]
    if result != expected:
        raise ValueError("Missing reviewed package member")
    return result


def sdk_notices(root):
    if SDK_FILES.keys() != REQUIRED_SDK_PATHS:
        raise ValueError("Unexpected SDK inventory; retain all reviewed notices and version files")
    return {name: fingerprint(require_file(root / name, expected))
            for name, expected in SDK_FILES.items()}


# Distinct members in the trace and pre-Binaryen map from the first
# byte-identical hosted observation. Also pin names from run 51521168090
# to reject a substitution that leaves both counts unchanged.
MEMBER_DIGEST = "fd2b16f561c67ad312788c66917004b5a44bd69497cd771c4692c920093a9479"
MEMBER_COUNTS = {
    "libc.a": (214, 203),
    "libclang_rt.builtins.a": (18, 18),
    "libdlmalloc.a": (2, 2),
    "libemcc-legacysjlj.a": (5, 3),
    "libstubs.a": (2, 2),
}


def archive_observation(trace, link_map):
    origins = {}

    def members(data):
        by_archive = {}
        entries = re.findall(rb"([^\s():]+\.a)\(([^()\r\n]+)\)", data)
        if len(entries) != data.count(b".a("):
            raise ValueError("Incomplete archive member in linker output")
        for path, member in entries:
            # Only parse the compiler's output. Never open a path from a trace.
            archive = path.rsplit(b"/", 1)[-1].decode("ascii")
            if origins.setdefault(archive, path) != path:
                raise ValueError(f"Ambiguous archive origin for {archive}")
            by_archive.setdefault(archive, set()).add(member.decode("ascii"))
        return by_archive

    selected, mapped = members(trace), members(link_map)
    if selected.keys() != MEMBER_COUNTS.keys() or mapped.keys() != MEMBER_COUNTS.keys():
        raise ValueError("Unexpected set of traced or mapped archives")
    result = {}
    for archive, counts in MEMBER_COUNTS.items():
        found, used = selected[archive], mapped[archive]
        if (len(found), len(used)) != counts or not used <= found:
            raise ValueError(f"Unexpected archive member counts or map outside trace for {archive}")
        result[archive] = {"trace": sorted(found), "map": sorted(used)}
    return result


def verify_members(members):
    digest = fingerprint(json.dumps(members, sort_keys=True, separators=(",", ":")).encode())[1]
    if digest != MEMBER_DIGEST:
        raise ValueError(f"Archive member lists differ from the pinned observation: {digest}")
    return digest


def compiler_args(variant, map_path):
    args = [str(SDK / "emcc"), *FLAGS]
    if variant == "link-map":
        args.extend(["-Wl,--trace", f"-Wl,-Map={map_path}"])
    elif variant != "baseline":
        raise ValueError("Unknown observation variant")
    return [*args, "manyan-cli.c", "manyan.c", "manyan-std.c", "-o", "javascript/manyan.mjs"]


def verify_llvm_headers(work, rows):
    prefix = "/emsdk/upstream/lib/clang/24/include/"
    pins = {}
    for row in rows:
        if not row["path"].startswith(prefix):
            continue
        name = row["path"][len(prefix):]
        if not re.fullmatch(r"[a-zA-Z0-9_]+\.h", name) or name in pins:
            raise ValueError("Invalid Clang resource header name")
        pins[name] = row["size"], row["sha256"]
    encoded = json.dumps(pins, sort_keys=True, separators=(",", ":")).encode()
    if len(pins) != 19 or hashlib.sha256(encoded).hexdigest() != LLVM_HEADER_DIGEST:
        raise ValueError("Unexpected Clang resource header inventory")

    directory = work / "llvm-headers"
    directory.mkdir()

    def fetch(name):
        github_file(directory / name, pins[name], "llvm/llvm-project", LLVM_REVISION, "clang/lib/Headers/" + name)

    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(fetch, sorted(pins)))


def verify_attribution(work, evidence):
    repo = Path(__file__).resolve().parents[1]
    archive = work / "emscripten.tar.gz"
    args = [
        sys.executable, str(repo / "scripts/verify-manyan-wasm-attribution.py"),
        "--emsdk", "/emsdk", "--manyan", str(work.resolve()),
        "--upstream", str(archive.resolve()),
        "--inventory", str(repo / "docs/audit"),
        "--notice", str(repo / "licenses/emscripten-7.0.0-manyan-wasm.txt"),
        "--trace", str(evidence.resolve() / "compiler.log"),
        "--link-map", str(evidence.resolve() / "link.map"),
        "--glue", str(work.resolve() / "javascript/manyan.mjs"),
    ]
    with (evidence / "attribution.log").open("wb") as log:
        download(f"https://codeload.github.com/emscripten-core/emscripten/tar.gz/{SDK_REVISION}",
                 archive, UPSTREAM_ARCHIVE, stderr=log)
        subprocess.run(args, stdout=log, stderr=subprocess.STDOUT, timeout=300, check=True)
        headers = json.loads((repo / "docs/audit/manyan-wasm-observed-headers.json").read_bytes())
        verify_llvm_headers(work, headers)
        log.write(f"Verified 19 Clang resource headers at {LLVM_REVISION} ({LLVM_HEADER_DIGEST})\n".encode())


def observe(variant, evidence):
    evidence.mkdir(parents=True, exist_ok=False)
    report = {
        "scope": "read-only candidate observation; not publication, legal clearance or build provenance",
        "variant": variant, "upstreamSourceCommit": REVISION, "sdkRevision": SDK_REVISION,
        "expectedImageManifest": IMAGE, "commit": os.environ.get("GITHUB_SHA"),
        "runId": os.environ.get("GITHUB_RUN_ID"), "runAttempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "result": "incomplete",
    }
    try:
        report["sdkFiles"] = sdk_notices(SDK)
        with tempfile.TemporaryDirectory(prefix="manyan-wasm-") as temporary:
            work = Path(temporary)
            for name, expected in SOURCE.items():
                download_source(work / name, expected)
            report["sourceFiles"] = SOURCE
            package = work / "manyan.tgz"
            download("https://registry.npmjs.org/@soasme/manyan/-/manyan-0.38.2.tgz", package, TARBALL)
            report["publishedPackageFiles"] = verify_tarball(package)
            report["publishedTarball"] = TARBALL
            (work / "javascript").mkdir()
            map_path = evidence.resolve() / "link.map"
            args = compiler_args(variant, map_path)
            report["compilerArguments"] = args
            with (evidence / "compiler.log").open("wb") as log:
                build = subprocess.run(args, cwd=work, stdout=log, stderr=subprocess.STDOUT, timeout=900)
            report["exitCode"] = build.returncode
            if build.returncode:
                raise ValueError("Compiler failed; retained log is diagnostic only")
            report["rebuiltFiles"] = {}
            for name in PRODUCT:
                path = work / "javascript" / name
                report["rebuiltFiles"][name] = fingerprint(path.read_bytes())
            if report["rebuiltFiles"] != PRODUCT:
                raise ValueError("Rebuilt WASM or glue differs from published bytes")
            if variant == "link-map":
                if not map_path.is_file() or map_path.is_symlink() or not map_path.stat().st_size:
                    raise ValueError("Link map missing or invalid")
                trace = (evidence / "compiler.log").read_bytes()
                link_map = map_path.read_bytes()
                report["compilerLog"] = fingerprint(trace)
                report["linkMap"] = fingerprint(link_map)
                members = archive_observation(trace, link_map)
                report["archiveMembers"] = members
                digest = verify_members(members)
                print(f"Archive member lists (compact sorted JSON) SHA-256 {digest}")
                verify_attribution(work, evidence)
                report["emscriptenSourceArchive"] = UPSTREAM_ARCHIVE
                report["attribution"] = "exact-observed-attribution"
                report["attributionLog"] = fingerprint((evidence / "attribution.log").read_bytes())
            report["result"] = "exact-match"
    except Exception as error:
        report["result"] = "failed"
        report["error"] = str(error)
        if isinstance(error, (subprocess.CalledProcessError, subprocess.TimeoutExpired)) and error.stderr:
            report["transferError"] = error.stderr.decode(errors="replace").strip()
            print(report["transferError"], file=sys.stderr)
        raise
    finally:
        (evidence / "observation.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--variant", choices=("baseline", "link-map"), required=True)
    parser.add_argument("--evidence", type=Path, required=True)
    arguments = parser.parse_args()
    observe(arguments.variant, arguments.evidence)
