"""Regression tests for the pinned Windows Z3 build recipe's local caches."""
import hashlib
import importlib.util
import io
import pathlib
import tarfile
import tempfile
import unittest
from unittest import mock

spec = importlib.util.spec_from_file_location("builder", pathlib.Path(__file__).with_name("build-z3-windows.py"))
builder = importlib.util.module_from_spec(spec)
spec.loader.exec_module(builder)


class BuilderCacheTests(unittest.TestCase):
    def test_download_is_atomic_and_recoverable(self):
        blob = b"verified archive"
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.object(builder, "SOURCE_SIZE", len(blob)), \
                mock.patch.object(builder, "SOURCE_SHA256", hashlib.sha256(blob).hexdigest()), \
                mock.patch.object(builder.urllib.request, "urlopen", side_effect=lambda *a, **k: io.BytesIO(blob)):
            path = pathlib.Path(tmp) / "source.tar.gz"
            with mock.patch.object(builder.os, "replace", side_effect=OSError("interrupted")):
                with self.assertRaisesRegex(OSError, "interrupted"):
                    builder.source_archive(path)
            self.assertFalse(path.exists())
            self.assertEqual(list(path.parent.iterdir()), [])
            builder.source_archive(path)
            self.assertEqual(path.read_bytes(), blob)
            self.assertEqual(list(path.parent.iterdir()), [path])

    def test_incomplete_extraction_is_not_reused(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = pathlib.Path(tmp)
            archive_path = work / "source.tar"
            name = f"z3-z3-{builder.VERSION}"
            with tarfile.open(archive_path, "w") as archive:
                data = b"source"
                member = tarfile.TarInfo(f"{name}/CMakeLists.txt")
                member.size = len(data)
                archive.addfile(member, io.BytesIO(data))
            extracted = work / name
            extracted.mkdir()
            with self.assertRaisesRegex(RuntimeError, "Invalid extracted source cache"):
                builder.prepare_source(work, archive_path)
            extracted.rmdir()
            with mock.patch.object(tarfile.TarFile, "extractall", side_effect=OSError("interrupted")):
                with self.assertRaisesRegex(OSError, "interrupted"):
                    builder.prepare_source(work, archive_path)
            self.assertFalse(extracted.exists())
            self.assertEqual(builder.prepare_source(work, archive_path), extracted)
            self.assertEqual((extracted / "CMakeLists.txt").read_bytes(), data)
            self.assertEqual(builder.prepare_source(work, archive_path), extracted)

    def test_build_tools_are_resolved_from_python_environment(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            cmake, ninja = root / "cmake", root / "ninja"
            cmake.touch()
            ninja.touch()
            with mock.patch.object(builder.sys, "executable", str(root / "python")), \
                    mock.patch.object(builder.subprocess, "check_output", side_effect=[
                        "cmake version 4.5.1\n", "1.13.2.git.kitware.jobserver-pipe-1\n"
                    ]) as call:
                self.assertEqual(builder.build_tools(), (str(cmake), str(ninja)))
                self.assertEqual(call.call_args_list, [
                    mock.call([str(cmake), "--version"], text=True),
                    mock.call([str(ninja), "--version"], text=True),
                ])


if __name__ == "__main__":
    unittest.main()
