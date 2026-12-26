"""Read-only, pinned Manyan 0.33.2 upstream WASM reproduction observation."""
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

REVISION = "0f482cce8e8aba5f0dd517e79735b25f690c8a8f"
SDK_REVISION = "777e6e5db7b4990bcaeb1b9998ed642cc84e6629"
LLVM_REVISION = "84ba7b37f02df5a5567e31a1bcfa0f607e578f12"
LLVM_HEADER_DIGEST = "98244dcbf54fd71dbd53472073bdb99793c530f2870756c1fe0862080cd5d203"
UPSTREAM_ARCHIVE = (33022062, "80dc86d6a15382f234688fd491bd30692dc1c9f019c67563ae701176b9964d16")
SDK = Path("/emsdk/upstream/emscripten")
IMAGE = "sha256:3803e37bf748ddee14d31cf712fcab09ca367fca83bbefeb78ce4c1f284e6f3f"
SOURCE = {
    "manyan.c": (2122758, "55b055d02b54a6a5f244167abb05defc13044b8fe2d9095a1bda1bc79b6a357b"),
    "manyan-std.c": (89692, "49200fd2c0292aade58522123fa809c44e632af0553fb4ac89b688f10a5e14ff"),
    "manyan.h": (16324, "b1a980e6714224e0e03f8bde7cb66416ea7e9ed139d24c0259af60b1cdaa2596"),
    "manyan-std.h": (364, "f8c6dad6ccb8c16ea46104a8eb6b65eb8c16ad7d53924bbfd2d936b372e66cc9"),
    "LICENSE": (1063, "f8f2da286645aed0a9132bbabf4c89096ad1f798513a7450dde121d05ab6fd68"),
}
TARBALL = (694335, "35a16f10d318d8acdc1461797bdd90c09ac593cd9b7800d1384ab4baadd931e9")
PRODUCT = {
    "manyan.wasm": (2191262, "029d83f23d0f8b06c7fcf914e319e9cd5d8a34d410d2471850be2a9f2b6e72ae"),
    "manyan.mjs": (72927, "8940d85542b80d987ee69c0decc8a8a53b541b663830a2c2bef94b675643999a"),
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
FLAGS = [
    "-O3", "-std=c11", "-sSUPPORT_LONGJMP=wasm", "-fwasm-exceptions",
    "-sBINARYEN_EXTRA_PASSES=--one-caller-inline-max-function-size=0,--flexible-inline-max-function-size=0",
    "-sMODULARIZE", "-sEXPORT_ES6", "-sENVIRONMENT=web,worker,node", "-sINVOKE_RUN=0",
    "-sEXIT_RUNTIME", "-sALLOW_MEMORY_GROWTH", "-sMAXIMUM_MEMORY=4GB",
    "-sSTACK_SIZE=64MB", "-sINITIAL_MEMORY=128MB", "-sFORCE_FILESYSTEM",
    "-sEXPORTED_RUNTIME_METHODS=callMain,FS,HEAPU32,UTF8ToString,stringToNewUTF8",
    "-sEXPORTED_FUNCTIONS=_main,_malloc,_free,_manyan_explore_args,_manyan_initial,_manyan_next,_manyan_eval",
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
MEMBER_DIGEST = "25e0035ebb631a56ad9adc5c9430c78ae113d99ad4c4fb0c2853eb600ba75ff7"
MEMBER_COUNTS = {
    "libc.a": (204, 193),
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
    return [*args, "manyan.c", "manyan-std.c", "-o", "javascript/manyan.mjs"]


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
            download("https://registry.npmjs.org/@soasme/manyan/-/manyan-0.33.2.tgz", package, TARBALL)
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
