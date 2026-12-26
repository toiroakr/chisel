import argparse
import hashlib
import json
import lzma
import subprocess
from email.parser import Parser
from pathlib import Path
from tempfile import TemporaryDirectory

SIGNER = "F6ECB3762474EDA9D21B7022871920D1991BC93C"
RELEASES = {
    "amd64": ("20261204T125219Z", "de8b72d860ce8f5c279cdc3374c715eff5a62878ca6b9c9d8026f5ddffff8ec4"),
    "arm64": ("20261218T115810Z", "d8bcd037b705688931c1fcfccc38f6e2091e061eefa60b434c78f60fb03a067a"),
}


def check_file(path, expected, size):
    data = path.read_bytes()
    if len(data) != size or hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f"Invalid archive file {path.name}")
    return data


def fetch(root, snapshot, name, expected, size=None):
    dest = root / Path(name).name
    subprocess.run(["curl", "--fail", "--silent", "--show-error", "--location", "--proto", "=https",
                    "--retry", "2", "--max-time", "60", "--output", dest,
                    f"https://snapshot.ubuntu.com/ubuntu/{snapshot}/dists/noble-updates/{name}"], check=True)
    check_file(dest, expected, dest.stat().st_size if size is None else size)
    return dest


def signed_release(path):
    output = path.with_name("Release")
    result = subprocess.run(["gpgv", "--keyring", "/usr/share/keyrings/ubuntu-archive-keyring.gpg",
                             "--output", output, "--status-fd", "1", path],
                            check=True, capture_output=True, text=True)
    signers = [line.split()[2] for line in result.stdout.splitlines() if line.startswith("[GNUPG:] VALIDSIG ")]
    if signers != [SIGNER]:
        raise ValueError("Unexpected Ubuntu archive signer")
    return output.read_text()


def hashes(stanza, field):
    entries = {}
    for line in stanza[field].strip().splitlines():
        digest, size, name = line.split()
        if name in entries:
            raise ValueError(f"Duplicate archive entry {name}")
        entries[name] = digest, int(size)
    return entries


def index_entries(text, architecture):
    release = Parser().parsestr(text)
    if (release["Origin"], release["Suite"], release["Codename"]) != ("Ubuntu", "noble-updates", "noble"):
        raise ValueError("Unexpected Ubuntu archive suite")
    records = hashes(release, "SHA256")
    return {name: records[name] for name in [f"main/binary-{architecture}/Packages.xz", "main/source/Sources.xz"]}


def package(text, name):
    [record] = [s for s in text.split("\n\n") if s.startswith(f"Package: {name}\n")]
    return Parser().parsestr(record)


def compare(report, inputs, arch, binaries, sources):
    debs, descriptors = {}, {}
    for name, source in [("libc6-dev", "glibc"), ("libgcc-13-dev", "gcc-13")]:
        binary = package(binaries, name)
        src = package(sources, source)
        version = src["Version"]
        filename = f"{name}_{version}_{arch}.deb"
        directory = f"pool/main/g/{source}"
        if (binary["Architecture"], binary["Source"], binary["Version"], binary["Filename"], src["Directory"]) != (
                arch, source, version, f"{directory}/{filename}", directory):
            raise ValueError(f"Unexpected Ubuntu package identity for {name}")
        check_file(inputs / filename, binary["SHA256"], int(binary["Size"]))
        debs[filename] = binary["SHA256"]
        descriptor = f"{source}_{version}.dsc"
        record = report["sources"][descriptor]
        expected = {k: (v["sha256"], v["size"]) for k, v in record["payloads"].items()}
        expected[descriptor] = record["sha256"], (inputs / "sources" / descriptor).stat().st_size
        if hashes(src, "Checksums-Sha256") != expected:
            raise ValueError(f"Unexpected Ubuntu source inventory for {source}")
        for path, (sha, size) in expected.items():
            check_file(inputs / "sources" / path, sha, size)
        descriptors[descriptor] = record["sha256"]
    if debs != report["packageSha256"] or set(descriptors) != set(report["sources"]):
        raise ValueError("Observation differs from signed Ubuntu indexes")
    return {"packages": debs, "descriptors": descriptors}


def verify(arch, inputs, report, relink_output=None, save_relink_inputs=None):
    if save_relink_inputs is not None:
        if relink_output is None:
            raise ValueError("--save-relink-inputs requires --relink")
        for path in (relink_output, save_relink_inputs):
            if path.exists() or path.is_symlink():
                raise FileExistsError(path)
        if relink_output.resolve().is_relative_to(save_relink_inputs.resolve()):
            raise FileExistsError("Choose a report path outside the saved inputs")
        for path in (relink_output, save_relink_inputs):
            if not path.parent.is_dir():
                raise NotADirectoryError(path.parent)
    snapshot, digest = RELEASES[arch]
    if report["snapshot"] != snapshot:
        raise ValueError("Wrong snapshot")
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        release = signed_release(fetch(root, snapshot, "InRelease", digest))
        entries = index_entries(release, arch)
        indexes = [lzma.decompress(fetch(root, snapshot, name, *pin).read_bytes()).decode()
                   for name, pin in entries.items()]
    verified = compare(report, inputs, arch, *indexes)
    if relink_output is not None:
        from manyan_relink import relink
        evidence = relink(arch, inputs, snapshot, indexes[0], save_relink_inputs)
        with relink_output.open("x" if save_relink_inputs is not None else "w") as stream:
            stream.write(json.dumps(evidence, indent=2) + "\n")
    return {"signer": SIGNER, "snapshot": snapshot, "inReleaseSha256": digest, "indexes": entries, **verified}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("architecture", choices=RELEASES)
    parser.add_argument("directory", type=Path)
    parser.add_argument("observation", type=Path)
    parser.add_argument("--relink", type=Path)
    parser.add_argument("--save-relink-inputs", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.architecture, args.directory, json.loads(args.observation.read_bytes()),
                            args.relink, args.save_relink_inputs), indent=2))
