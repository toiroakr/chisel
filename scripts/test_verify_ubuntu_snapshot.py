import hashlib
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import verify_ubuntu_snapshot as archive


class SnapshotTests(unittest.TestCase):
    def test_saving_relink_inputs_requires_a_relink_report(self):
        with self.assertRaisesRegex(ValueError, "requires --relink"):
            archive.verify("amd64", self.root, {}, save_relink_inputs=self.root / "saved")

    def test_reject_output_collisions_before_fetch_or_export(self):
        saved = self.root / "saved"
        report = self.root / "report.json"
        report.write_bytes(b"keep")
        alias = self.root / "dangling"
        alias.symlink_to(self.root / "missing")
        for path in (report, alias, saved, saved / "manyan.c"):
            with self.subTest(path=path), self.assertRaises(FileExistsError):
                archive.verify("amd64", self.root, {}, path, saved)
        self.assertEqual(report.read_bytes(), b"keep")
        self.assertFalse(saved.exists())
        with self.assertRaises(NotADirectoryError):
            archive.verify("amd64", self.root, {}, self.root / "missing" / "new.json", saved)
        saved.mkdir()
        with self.assertRaises(FileExistsError):
            archive.verify("amd64", self.root, {}, self.root / "new.json", saved)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "sources").mkdir()
        self.report = {"packageSha256": {}, "sources": {}}
        self.binaries = self.sources = ""
        for package, source in [("libc6-dev", "glibc"), ("libgcc-13-dev", "gcc-13")]:
            deb = f"{package}_1_amd64.deb"
            directory = f"pool/main/g/{source}"
            sha = self.write(deb)
            self.binaries += (f"Package: {package}\nSource: {source}\nArchitecture: amd64\nVersion: 1\n"
                              f"Filename: {directory}/{deb}\nSHA256: {sha}\nSize: {len(deb)}\n\n")
            self.report["packageSha256"][deb] = sha
            dsc, tar = f"{source}_1.dsc", f"{source}_1.orig.tar.xz"
            desc, payload = self.write(dsc, "sources"), self.write(tar, "sources")
            self.sources += (f"Package: {source}\nVersion: 1\nDirectory: {directory}\nChecksums-Sha256:\n"
                             f" {desc} {len(dsc)} {dsc}\n {payload} {len(tar)} {tar}\n\n")
            self.report["sources"][dsc] = {"sha256": desc, "payloads": {
                tar: {"sha256": payload, "size": len(tar)}}}

    def write(self, name, folder=""):
        (self.root / folder / name).write_bytes(name.encode())
        return hashlib.sha256(name.encode()).hexdigest()

    def compare(self):
        return archive.compare(self.report, self.root, "amd64", self.binaries, self.sources)

    def test_both_binary_and_source_chains(self):
        self.assertEqual(self.compare()["packages"], self.report["packageSha256"])
        self.assertEqual(set(self.compare()["descriptors"]), set(self.report["sources"]))

    def test_wrong_architecture_or_source_identity(self):
        original = self.binaries
        for field in ["Architecture: amd64", "Source: gcc-13", "Version: 1", "Filename: pool"]:
            self.binaries = original.replace(field, field + "x")
            with self.assertRaises(ValueError):
                self.compare()

    def test_missing_or_duplicate_source_payload(self):
        line = next(s for s in self.sources.splitlines(True) if "glibc_1.orig" in s)
        original = self.sources
        for count in [0, 2]:
            self.sources = original.replace(line, line * count)
            with self.assertRaises(ValueError):
                self.compare()

    def test_modified_inputs_even_if_same_size(self):
        for name in ["libgcc-13-dev_1_amd64.deb", "sources/glibc_1.dsc", "sources/gcc-13_1.orig.tar.xz"]:
            path = self.root / name
            original = path.read_bytes()
            path.write_bytes(b"x" * len(original))
            with self.assertRaises(ValueError):
                self.compare()
            path.write_bytes(original)

    def test_observation_not_bound_to_packages(self):
        self.report["packageSha256"].clear()
        with self.assertRaises(ValueError):
            self.compare()

    def test_wrong_signer_missing_status_and_nonzero_exit(self):
        with patch.object(subprocess, "run") as run:
            for status in ["", "[GNUPG:] VALIDSIG other"]:
                run.return_value.stdout = status
                with self.assertRaises(ValueError):
                    archive.signed_release(self.root / "InRelease")
            run.side_effect = subprocess.CalledProcessError(2, "gpgv")
            with self.assertRaises(subprocess.CalledProcessError):
                archive.signed_release(self.root / "InRelease")
            self.assertTrue(run.call_args.kwargs["check"])

    def test_unexpected_suite_or_missing_index(self):
        text = ("Origin: Ubuntu\nSuite: noble-updates\nCodename: noble\nSHA256:\n"
                " a 2 main/binary-amd64/Packages.xz\n b 4 main/source/Sources.xz\n")
        self.assertEqual(len(archive.index_entries(text, "amd64")), 2)
        with self.assertRaises(ValueError):
            archive.index_entries(text.replace("updates", "proposed"), "amd64")
        with self.assertRaises(KeyError):
            archive.index_entries(text, "arm64")
