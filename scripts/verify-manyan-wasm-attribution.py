"""Verify the reviewed Manyan WASM attribution observation against a pinned SDK.

Read-only audit; no publication, signing, or legal conclusion. The debug line
table is not a complete preprocessor dependency list or final retention proof.
This script expects the exact SDK image and exact previously observed upstream
Manyan source and compiled glue. It never opens paths obtained from linker logs.
"""
import argparse
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import posixpath
import re
import subprocess
import tarfile
import tempfile

SDK_REL = "upstream/emscripten"
SDK_REVISION = "777e6e5db7b4990bcaeb1b9998ed642cc84e6629"
UPSTREAM_ARCHIVE = (33022062, "80dc86d6a15382f234688fd491bd30692dc1c9f019c67563ae701176b9964d16")
ARCHIVE_REL = "cache/sysroot/lib/wasm32-emscripten/"
TRACE_PREFIX = "/emsdk/upstream/emscripten/" + ARCHIVE_REL
ARCHIVES = {
    "libc.a": (3307918, "dc443bd88ba3e24cb290c8f97a0d80da78e239a10ca8dcab33e2013d200f277a", 1075, 214, 203),
    "libclang_rt.builtins.a": (491094, "9ca589adbceae7b632ed142d8b9961fe40d9310bbc6a712896cf285eed39ac24", 156, 18, 18),
    "libdlmalloc.a": (74780, "157a208ad0806c3c16be0e0da18d9eb69b665a750ea5afee660c9ca43b042b90", 2, 2, 2),
    "libemcc-legacysjlj.a": (10164, "f8a72c42a45bf94920aed12441cd6e9c53b9c8d8a97bbeb287bac91407578487", 7, 5, 3),
    "libstubs.a": (20964, "8d69e289dc147e4029403f4b313726e4dac71ceca7d8a00707685014ecaff4f0", 2, 2, 2),
}
ATTRIBUTION_DIGEST = "4c8614f37cab98b763b7f9a6e59d167a86a9f564698b0e9a7c945afcbe272333"
MEMBER_DIGEST = "fd2b16f561c67ad312788c66917004b5a44bd69497cd771c4692c920093a9479"
INVENTORIES = {
    "manyan-wasm-runtime-members.json": (143162, "57c1e82d77fd9265a82994854c4efb0329992d226ca9d31828939cfdbb2b50eb"),
    "manyan-wasm-observed-headers.json": (30002, "a64d3f4472b3f4ee1bbfb069d8d7910074c1c0cedecd555af74511d6b34f3677"),
    "manyan-wasm-observed-js.json": (3546, "d0bfd5457143f8bc511add4360ec06694c9b0653b35622a8a3589e7c853cba99"),
}
NOTICE_PATH = Path(__file__).resolve().parents[1] / "licenses/emscripten-7.0.0-manyan-wasm.txt"
NOTICE_PIN = (151533, "4e1e8fdeb479d109ecafe7eb141a4bc731643043be8c2d3107d1aeff978b5431")
DWARFDUMP = (10292728, "6a93c8928a7bcb1d476d8023344fc4c67e82a48859294dd7429cb4b031317934")
CLANG = (168032464, "38002116f3c136454b3489b38594872d876ecb66eacc4e07b84039785f2887d6")
WASM = (2537099, "15207f9710508b533dbcc307b610935751906eb7a27668a7ace5da051a67d49c")
GLUE = (76443, "7667647de2f56588bc34aa5cebdb6a9f2a819f2ca074fcf3b4c5da9e17ae20af")
SOURCE_TUS = {
    "manyan-cli.c": (171370, "b667c81a97200bbec262bc529c6e066edbf4b94b5d268ea2f776e85b3c834496"),
    "manyan.c": (2577885, "f4454f60840206dc4b58d713f5a5d185f6c2c623f5017c5d6e19487cd2fc3f44"),
    "manyan-std.c": (120077, "95f4e9da89bdc172de9ba9f1a6590ab487ca84d288c4fb537c9afab980870722"),
}
SDK_FILES = {
    "emscripten-version.txt": (8, "f3a69123359a362e32dd3057564ecc2e77dfb5272e4d0b444d855395f56e919d"),
    "emscripten-revision.txt": (41, "1191809a1128d4bef456e42d3cddcd243fbab909fd411073f5ff2238dc8ee51f"),
    "LICENSE": (5093, "620a78084fc7ca97c0b5dea9abf891f3ffcadfdbf305276f099c9c4e12fc1d86"),
    "AUTHORS": (29224, "3fb38cc87b2b57a2a1aae3ad2e984c3bc23cf7441d20e6897739fbc3f96414c4"),
    "system/lib/libc/musl/COPYRIGHT": (6196, "b870108ec5e7790e9f9919064f1b9421d62d5f9b0e6c230c6adf7ea2da62e97b"),
    "system/lib/compiler-rt/LICENSE.TXT": (16708, "1a8f1058753f1ba890de984e48f0242a3a5c29a6a8f2ed9fd813f36985387e8d"),
    "tools/system_libs.py": (92669, "73b216379190b18c2fbf43bdc5ee56ac74fa6ac826e0fc9f0ac8db8fd08afcae"),
}

def fingerprint(data):
    return len(data), hashlib.sha256(data).hexdigest()

def checked_file(path, expected, maximum=200_000_000):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"Not a regular reviewed file: {path}")
    size = path.stat().st_size
    if size > maximum or (expected[0] is not None and size != expected[0]):
        raise ValueError(f"Wrong reviewed size: {path}")
    data = path.read_bytes()
    if len(data) != size or fingerprint(data)[1] != expected[1]:
        raise ValueError(f"Wrong reviewed SHA-256: {path}")
    return data

def safe_path(root, relative):
    if not isinstance(relative, str) or not relative or "\\" in relative:
        raise ValueError("Invalid reviewed path")
    p = PurePosixPath(relative)
    if p.is_absolute() or ".." in p.parts or str(p) != relative:
        raise ValueError(f"Noncanonical reviewed path: {relative}")
    root = root.resolve(strict=True)
    result = root.joinpath(*p.parts)
    if result.resolve(strict=True) != result:
        raise ValueError(f"Symlink in reviewed path: {relative}")
    return result

def strict_json(data):
    def unique(pairs):
        data = {}
        for k, v in pairs:
            if k in data:
                raise ValueError(f"Duplicate JSON key {k}")
            data[k] = v
        return data
    def invalid(value):
        raise ValueError(f"Invalid JSON number {value}")
    return json.loads(data, object_pairs_hook=unique, parse_constant=invalid)

def checked_headers(rows):
    required = {"path", "size", "sha256"}
    optional = {"actualObjectLineTable", "actualObjectNonzeroLine",
                "directDependencyUnits", "byteMatchingSourcePaths"}
    if not isinstance(rows, list) or len(rows) != 138:
        raise ValueError("Unexpected reviewed header inventory size")
    paths = set()
    for row in rows:
        if (not isinstance(row, dict) or not required <= row.keys()
                or not row.keys() <= required | optional
                or not isinstance(row["path"], str) or not row["path"]
                or type(row["size"]) is not int or row["size"] < 0
                or not isinstance(row["sha256"], str)
                or not re.fullmatch(r"[0-9a-f]{64}", row["sha256"])
                or row["path"] in paths):
            raise ValueError("Invalid or unverified reviewed header record")
        for key in ("actualObjectLineTable", "actualObjectNonzeroLine"):
            if key in row and type(row[key]) is not bool:
                raise ValueError("Invalid reviewed header boolean")
        for key in ("directDependencyUnits", "byteMatchingSourcePaths"):
            if key in row:
                values = row[key]
                if (not isinstance(values, list) or not values
                        or any(not isinstance(value, str) or not value for value in values)
                        or len(set(values)) != len(values)):
                    raise ValueError("Invalid reviewed header string array")
        if not set(row.get("directDependencyUnits", ())) <= SOURCE_TUS.keys():
            raise ValueError("Unknown reviewed header dependency unit")
        paths.add(row["path"])
    return rows


def checked_inventory(directory, notice=NOTICE_PATH):
    blobs = {name: checked_file(safe_path(directory, name), pin) for name, pin in INVENTORIES.items()}
    members = strict_json(blobs["manyan-wasm-runtime-members.json"])
    headers = checked_headers(strict_json(blobs["manyan-wasm-observed-headers.json"]))
    js = strict_json(blobs["manyan-wasm-observed-js.json"])
    return members, headers, js, checked_file(notice, NOTICE_PIN)


def attribution_blocks(notices):
    marker = b"===== Observed source/header/JS attribution comment blocks =====\n\n"
    if notices.count(marker) != 1:
        raise ValueError("Missing or ambiguous attribution section")
    section = notices.split(marker)[1]
    if not section.startswith(b"SHA256 ") or not section.endswith(b"\n"):
        raise ValueError("Malformed attribution section")
    blocks = {}
    digests = set()
    bindings = []
    for group in section.removeprefix(b"SHA256 ").removesuffix(b"\n").split(b"\n\nSHA256 "):
        match = re.match(rb"([0-9a-f]{64}); ([1-9][0-9]*) bytes; paths:\n((?:  [^\n]+\n)+)", group)
        if not match:
            raise ValueError("Invalid attribution record")
        digest, size, paths = match.groups()
        block = group[match.end():]
        if digest in digests or fingerprint(block) != (int(size), digest.decode()):
            raise ValueError("Duplicate or incorrect attribution block")
        digests.add(digest)
        for line in paths.splitlines():
            path = line[2:].decode()
            if path in blocks:
                raise ValueError(f"Repeated attribution path: {path}")
            blocks[path] = block
            bindings.append(digest + b" " + line[2:] + b"\n")
    if hashlib.sha256(b"".join(sorted(bindings))).hexdigest() != ATTRIBUTION_DIGEST:
        raise ValueError("Attribution paths or block assignments changed")
    return blocks


def verify_attribution_blocks(blocks, sources):
    for path, block in blocks.items():
        if path not in sources or block not in sources[path]:
            raise ValueError(f"Attribution absent from observed source: {path}")
    print(f"Verified {len(set(blocks.values()))} attribution groups across {len(blocks)} observed paths.")


def upstream_files(members, headers, js):
    pins = {name: pin for name, pin in SDK_FILES.items()
            if name not in {"emscripten-version.txt", "emscripten-revision.txt"}}

    def add(path, size, digest):
        if pins.setdefault(path, (size, digest)) != (size, digest):
            raise ValueError(f"Conflicting upstream digests for {path}")

    for row in members:
        add(row["source"], row["sourceSize"], row["sourceSha256"])
    for row in headers:
        if row["path"].startswith("system/"):
            add(row["path"], row["size"], row["sha256"])
        for candidate in row.get("byteMatchingSourcePaths", []):
            add(candidate, row["size"], row["sha256"])
    for row in js:
        add(row["path"], row["size"], row["sha256"])
    return pins


def verify_upstream(path, pins):
    raw = checked_file(path, UPSTREAM_ARCHIVE)
    expected = {f"emscripten-{SDK_REVISION}/{name}": pin for name, pin in pins.items()}
    seen = set()
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r|gz") as archive:
        for member in archive:
            if member.name not in expected:
                continue
            pin = expected[member.name]
            if member.name in seen or not member.isfile() or member.size != pin[0]:
                raise ValueError(f"Unexpected upstream entry: {member.name}")
            with archive.extractfile(member) as stream:
                if fingerprint(stream.read()) != pin:
                    raise ValueError(f"Unexpected upstream content: {member.name}")
            seen.add(member.name)
    if seen != expected.keys():
        raise ValueError(f"Missing upstream paths: {sorted(expected.keys() - seen)}")
    print(f"Verified {len(seen)} distinct paths in Emscripten {SDK_REVISION} ({UPSTREAM_ARCHIVE[1]}).")


def ar_members(data):
    """Bounded GNU ar parser for actual SDK archives; rejects ambiguous names."""
    if not data.startswith(b"!<arch>\n"):
        raise ValueError("Invalid ar magic")
    result = {}
    longnames = None
    offset = 8
    while offset < len(data):
        h = data[offset:offset+60]
        if len(h) != 60 or h[58:60] != b"`\n" or not re.fullmatch(rb"[0-9]+ *", h[48:58]):
            raise ValueError("Invalid ar member header")
        name = h[:16].rstrip(b" ")
        size = int(h[48:58])
        offset += 60
        if size > len(data)-offset:
            raise ValueError("Truncated ar member")
        b = data[offset:offset+size]
        offset += size
        if size % 2:
            if data[offset:offset+1] != b"\n":
                raise ValueError("Missing ar padding")
            offset += 1
        if name in (b"/", b"/SYM64/"):
            continue
        if name == b"//":
            if longnames is not None:
                raise ValueError("Duplicate ar name table")
            longnames = b
            continue
        if name.startswith(b"/"):
            if longnames is None or not name[1:].isdigit():
                raise ValueError("Invalid ar long-name reference")
            n = int(name[1:])
            if n >= len(longnames) or (n and longnames[n-2:n] != b"/\n"):
                raise ValueError("Ar long-name offset is not a name boundary")
            end = longnames.find(b"/\n", n)
            if end < 0:
                raise ValueError("Unterminated ar name")
            name = longnames[n:end]
        else:
            name = name.removesuffix(b"/")
        if not re.fullmatch(rb"[A-Za-z0-9_.+-]+\.o", name):
            raise ValueError("Unexpected ar object name")
        key = name.decode("ascii")
        if key in result:
            raise ValueError("Duplicate ar object")
        result[key] = b
    if offset != len(data):
        raise ValueError("Unexpected ar tail")
    return result

def traced_members(data):
    if len(data) > 2_000_000:
        raise ValueError("Unexpected linker output size")
    entries = re.findall(rb"([^\s():]+\.a)\(([^()\r\n]+)\)", data)
    if len(entries) != data.count(b".a("):
        raise ValueError("Malformed archive member in linker output")
    result = set()
    for path, member in entries:
        p = path.decode("ascii")
        name = p.rsplit("/", 1)[-1]
        if name not in ARCHIVES or p != TRACE_PREFIX + name:
            raise ValueError("Unreviewed archive origin")
        if not re.fullmatch(rb"[A-Za-z0-9_.+-]+\.o", member):
            raise ValueError("Unreviewed member spelling")
        result.add((name, member.decode("ascii")))
    return result

def normalized_dwarf_path(path):
    for prefix in ("/emsdk/emscripten/", "/emsdk/upstream/emscripten/"):
        if path.startswith(prefix):
            return path.removeprefix(prefix)
    return path

def parse_dwarf(data):
    units = []
    for m in re.finditer(r"(?m)^0x[\da-f]+: DW_TAG_compile_unit\n((?:[^\n]*\n){1,12})", data):
        a = re.search(r'(?m)^\s+DW_AT_name\s+\("([^"]+)"\)', m[1])
        if not a:
            raise ValueError("DWARF compile unit missing source")
        units.append(normalized_dwarf_path(a[1]))
    files = []
    for table in re.split(r"(?m)^debug_line\[0x[\da-f]+\]\s*$", data)[1:]:
        dirs = {int(k): v for k,v in re.findall(r'(?m)^include_directories\[\s*(\d+)\]\s*= "([^"]+)"', table)}
        names = {int(k): (v,int(idx)) for k,v,idx in re.findall(r'(?m)^file_names\[\s*(\d+)\]:\n\s+name:\s+"([^"]+)"\n\s+dir_index:\s*(\d+)', table)}
        used = {int(idx) for line,idx in re.findall(r"(?m)^0x[\da-f]+\s+(\d+)\s+\d+\s+(\d+)\s+\d+\s+\d+\s+\d+", table) if int(line)>0}
        if not used <= names.keys():
            raise ValueError("Unknown debug line file number")
        for idx,(fname,di) in names.items():
            if di and di not in dirs:
                raise ValueError("Unknown debug line directory")
            path = normalized_dwarf_path(posixpath.normpath(posixpath.join(dirs.get(di,""),fname)))
            files.append([path, idx in used])
    return units, sorted(files)

def verify_members(rows, trace, link_map):
    selected = {(r["archive"], r["member"]) for r in rows}
    mapped = {(r["archive"], r["member"]) for r in rows if r["mapObserved"] is True}
    if len(rows) != 241 or len(selected) != 241 or len(mapped) != 228:
        raise ValueError("Unexpected or duplicate reviewed member records")
    if traced_members(trace) != selected or traced_members(link_map) != mapped:
        raise ValueError("Actual archive selection differs from reviewed observation")
    members = {}
    for name, pin in ARCHIVES.items():
        t = sorted(b for a,b in selected if a == name)
        m = sorted(b for a,b in mapped if a == name)
        if (len(t),len(m)) != pin[3:] or not set(m) <= set(t):
            raise ValueError("Unexpected reviewed selected member count")
        members[name] = {"trace": t, "map": m}
    if fingerprint(json.dumps(members, sort_keys=True, separators=(",",":")).encode())[1] != MEMBER_DIGEST:
        raise ValueError("Reviewed member fingerprint changed")
    return selected

def resolve_observed_path(emsdk, manyan, path):
    if path.startswith("/emsdk/upstream/lib/clang/24/include/"):
        return safe_path(emsdk,path.removeprefix("/emsdk/"))
    if path.startswith("/manyan/"):
        return safe_path(manyan,path.removeprefix("/manyan/"))
    return safe_path(emsdk/SDK_REL,path)

def direct_dependencies(clang, sdk, manyan, name):
    path = safe_path(manyan,name)
    checked_file(path,SOURCE_TUS[name])
    # This is a separate dependency-only observation with the same Clang,
    # target/sysroot and direct source flags, not the historical driver log.
    result = subprocess.run([str(clang),"--target=wasm32-unknown-emscripten",
        f"--sysroot={sdk/'cache/sysroot'}","-std=c11","-O3","-fwasm-exceptions","-M",str(path)],
        check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=20)
    words = result.stdout.decode("utf-8").replace("\\\n"," ").split()
    if not words or not words[0].endswith(".o:"):
        raise ValueError("Invalid Clang dependency output")
    paths = set()
    for entry in words[1:]:
        entry = posixpath.normpath(entry)
        if entry.startswith(str(sdk)+"/"):
            relative=entry.removeprefix(str(sdk)+"/")
        elif entry.startswith(str(sdk.parent / "lib/clang/24/include")+"/"):
            relative="/emsdk/"+entry.removeprefix(str(sdk.parent.parent)+"/")
        elif entry.startswith(str(manyan)+"/"):
            relative="/manyan/"+entry.removeprefix(str(manyan)+"/")
        else:
            raise ValueError(f"Unexpected direct dependency origin: {entry}")
        if relative != "/manyan/"+name:
            paths.add(relative)
    return paths

def verify(emsdk,manyan,inventory,trace,link_map,glue,upstream,notice=NOTICE_PATH):
    from manyan_wasm_data import verify_data

    emsdk, manyan = emsdk.resolve(strict=True), manyan.resolve(strict=True)
    sdk = emsdk / SDK_REL
    rows, headers, js, notices = checked_inventory(inventory, notice)
    verify_upstream(upstream, upstream_files(rows, headers, js))
    selected = verify_members(rows, trace, link_map)
    for path,pin in SDK_FILES.items():
        data=checked_file(safe_path(sdk,path),pin)
        if path not in {"tools/system_libs.py", "emscripten-version.txt", "emscripten-revision.txt"} and data not in notices:
            raise ValueError("Observed original notice absent from corpus")
    glue_data=checked_file(glue,GLUE)
    dwarf=safe_path(emsdk,"upstream/bin/llvm-dwarfdump")
    clang=safe_path(emsdk,"upstream/bin/clang-24")
    checked_file(dwarf,DWARFDUMP)
    checked_file(clang,CLANG)
    inventories={}
    for name,pin in ARCHIVES.items():
        objects=ar_members(checked_file(safe_path(sdk,ARCHIVE_REL+name),pin[:2]))
        if len(objects)!=pin[2]:
            raise ValueError("Unexpected full archive member count")
        inventories[name]=objects
    verify_data(checked_file(glue.with_suffix(".wasm"), WASM), link_map, inventories)
    sources = {}
    actual_headers=set()
    actual_nonzero=set()
    with tempfile.TemporaryDirectory(prefix="manyan-dwarf-") as tmp:
        path=Path(tmp)/"selected.o"
        for r in rows:
            member=inventories[r["archive"]][r["member"]]
            if fingerprint(member)!=(r["memberSize"],r["memberSha256"]):
                raise ValueError("Wrong exact selected object bytes")
            sources[r["source"]] = checked_file(safe_path(sdk,r["source"]),(r["sourceSize"],r["sourceSha256"]))
            path.write_bytes(member)
            dump=subprocess.run([str(dwarf),"--debug-info","--debug-line",str(path)],
                check=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=20).stdout.decode("utf-8")
            units, files=parse_dwarf(dump)
            if units!=r["compileUnits"] or files!=r["lineFiles"]:
                raise ValueError(f"Actual object debug attribution differs: {r['member']}")
            if units != [r["source"]] and not (r["member"]=="__c_longjmp.o" and not units and files==[[r["source"],False]]):
                raise ValueError("Actual object source identity differs")
            for f,used in files:
                if f.endswith((".h",".inc")):
                    actual_headers.add(f)
                    if used:actual_nonzero.add(f)
    if actual_headers!={h["path"] for h in headers if h.get("actualObjectLineTable") is True} or actual_nonzero!={h["path"] for h in headers if h.get("actualObjectNonzeroLine") is True}:
        raise ValueError("Actual header line-file membership changed")
    for h in headers:
        p=resolve_observed_path(emsdk,manyan,h["path"])
        sources[h["path"]] = checked_file(p,(h["size"],h["sha256"]))
        for candidate in h.get("byteMatchingSourcePaths",[]):
            checked_file(safe_path(sdk,candidate),(h["size"],h["sha256"]))
    for name in SOURCE_TUS:
        expected={h["path"] for h in headers if name in h.get("directDependencyUnits",[])}
        if direct_dependencies(clang,sdk,manyan,name)!=expected:
            raise ValueError(f"Direct dependency-only observation changed: {name}")
    for j in js:
        data=checked_file(safe_path(sdk,j["path"]),(j["size"],j["sha256"]))
        sources[j["path"]] = data
        if not j["anchors"] or any(k.encode() not in data or k.encode() not in glue_data for k in j["anchors"]):
            raise ValueError("Generated JS source anchor differs")
    verify_attribution_blocks(attribution_blocks(notices), sources)
    print(f"Verified {len(selected)} selected objects, {len(headers)} observed header paths, {len(js)} generated-JS source candidates; exact notice corpus.")

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emsdk",type=Path,default=Path("/emsdk"))
    parser.add_argument("--manyan",type=Path,required=True)
    parser.add_argument("--upstream",type=Path,required=True)
    parser.add_argument("--inventory",type=Path,default=Path(__file__).resolve().parents[1]/"docs/audit")
    parser.add_argument("--notice",type=Path,default=NOTICE_PATH)
    parser.add_argument("--trace",type=Path,required=True)
    parser.add_argument("--link-map",type=Path,required=True)
    parser.add_argument("--glue",type=Path,required=True)
    args=parser.parse_args()
    verify(args.emsdk,args.manyan,args.inventory,args.trace.read_bytes(),args.link_map.read_bytes(),args.glue,args.upstream,args.notice)
