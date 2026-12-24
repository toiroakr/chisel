import importlib.util
import io
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location("observe_manyan_wasm", Path(__file__).with_name("observe-manyan-wasm.py"))
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


class ObservationTest(unittest.TestCase):
    def test_literal_published_identity_and_command(self):
        self.assertEqual(MODULE.REVISION, "0f482cce8e8aba5f0dd517e79735b25f690c8a8f")
        self.assertEqual(MODULE.IMAGE, "sha256:3803e37bf748ddee14d31cf712fcab09ca367fca83bbefeb78ce4c1f284e6f3f")
        self.assertEqual(MODULE.PRODUCT, {
            "manyan.wasm": (2191262, "029d83f23d0f8b06c7fcf914e319e9cd5d8a34d410d2471850be2a9f2b6e72ae"),
            "manyan.mjs": (72927, "8940d85542b80d987ee69c0decc8a8a53b541b663830a2c2bef94b675643999a"),
        })
        baseline = MODULE.compiler_args("baseline", Path("/tmp/map"))
        traced = MODULE.compiler_args("link-map", Path("/tmp/map"))
        self.assertEqual(baseline, ["/emsdk/upstream/emscripten/emcc", "-O3", "-std=c11",
            "-sSUPPORT_LONGJMP=wasm", "-fwasm-exceptions",
            "-sBINARYEN_EXTRA_PASSES=--one-caller-inline-max-function-size=0,--flexible-inline-max-function-size=0",
            "-sMODULARIZE", "-sEXPORT_ES6", "-sENVIRONMENT=web,worker,node", "-sINVOKE_RUN=0",
            "-sEXIT_RUNTIME", "-sALLOW_MEMORY_GROWTH", "-sMAXIMUM_MEMORY=4GB",
            "-sSTACK_SIZE=64MB", "-sINITIAL_MEMORY=128MB", "-sFORCE_FILESYSTEM",
            "-sEXPORTED_RUNTIME_METHODS=callMain,FS,HEAPU32,UTF8ToString,stringToNewUTF8",
            "-sEXPORTED_FUNCTIONS=_main,_malloc,_free,_manyan_explore_args,_manyan_initial,_manyan_next,_manyan_eval",
            "manyan.c", "manyan-std.c", "-o", "javascript/manyan.mjs"])
        self.assertEqual(traced, baseline[:-4] + ["-Wl,--trace", "-Wl,-Map=/tmp/map"] + baseline[-4:])
        with self.assertRaises(ValueError):
            MODULE.compiler_args("unknown", Path("/tmp/map"))

    def test_file_pin_rejects_changed_same_size_and_symlink(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            original = root / "original"
            original.write_bytes(b"abc")
            expected = (3, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
            self.assertEqual(MODULE.require_file(original, expected), b"abc")
            alias = root / "alias"
            alias.symlink_to(original)
            with self.assertRaises(ValueError):
                MODULE.require_file(alias, expected)
            original.write_bytes(b"abd")
            with self.assertRaises(ValueError):
                MODULE.require_file(original, expected)

    def test_package_requires_members_independent_of_archive_digest(self):
        files = {"manyan.wasm": b"wasm", "manyan.mjs": b"glue", "LICENSE": b"notice"}
        product = {name: MODULE.fingerprint(files[name]) for name in ("manyan.wasm", "manyan.mjs")}
        source = {"LICENSE": MODULE.fingerprint(files["LICENSE"])}
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "fixture.tgz"
            for variant in ("positive", "duplicate", "missing", "mutated", "symlink"):
                with tarfile.open(path, "w:gz") as archive:
                    entries = list(files.items())
                    if variant == "duplicate":
                        entries.append(entries[0])
                    if variant == "missing":
                        entries.pop()
                    if variant == "mutated":
                        entries[0] = ("manyan.wasm", b"wAsm")
                    for name, body in entries:
                        member = tarfile.TarInfo("package/" + name)
                        if variant == "symlink" and name == "manyan.wasm":
                            member.type = tarfile.SYMTYPE
                            member.linkname = "../outside"
                            archive.addfile(member)
                        else:
                            member.size = len(body)
                            archive.addfile(member, io.BytesIO(body))
                # Deliberately give each mutant its own correct outer digest:
                # member validation, not only the archive pin, must reject it.
                with patch.multiple(MODULE, TARBALL=MODULE.fingerprint(path.read_bytes()),
                                    PRODUCT=product, SOURCE=source):
                    if variant == "positive":
                        self.assertEqual(MODULE.verify_tarball(path), {**product, **source})
                    else:
                        with self.assertRaises(ValueError, msg=variant):
                            MODULE.verify_tarball(path)


if __name__ == "__main__":
    unittest.main()
