"""Check cold replay source selection and the module result without invoking Lake."""
import contextlib
import io
import json
from pathlib import Path
import runpy
import sys
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
REBUILD = runpy.run_path(str(ROOT / "scripts/proofs/rebuild-sdk-scalar.py"))
GLOBALS = REBUILD["main"].__globals__
HISTORICAL = {"commit": "a50551c0b43169fe82ded5dacedc00da23f568f7",
              "tree": "a14b475b55c73a13cadfa6152a25c2871f037fed"}
QUOTATION = {"commit": "a50551c0b43169fe82ded5dacedc00da23f568f7",
             "tree": "a14b475b55c73a13cadfa6152a25c2871f037fed"}


class ModuleQuotationRebuild(unittest.TestCase):
    def test_retained_cold_build(self):
        path = ROOT / "docs/development/sdk-module-rebuild-2026-12-18.json"
        data = json.loads(REBUILD["VERIFY"]["checked"](
            path, "5b03c25878f5d26c35c2a43d71ba7cfb6e0172daf3b938386d59689ed0e0d91d"))
        self.assertEqual({key: data[key] for key in QUOTATION}, QUOTATION)
        self.assertEqual(data["sourceInventorySha256"], REBUILD["QUOTATION_INVENTORY"])
        self.assertEqual(data["registrySha256"], "8824961be754eb33c005254a8bceb5774aed545e5ef5fa107b6fe26075b96275")
        self.assertEqual(len(data["emissionSha256"]), 27)
        self.assertEqual(data["moduleQuotation"]["sourceRoles"], [0, 6, 8])
        self.assertEqual(data["moduleQuotation"]["scopedSourceRoles"], 0)
        self.assertEqual(data["keyRegeneration"]["parametersSha256"], REBUILD["SRS"])
        self.assertIs(data["releaseApproved"], False)

    def test_both_rebuilds_bind_the_restart_and_the_current_registry(self):
        files = {"a": "b" * 64}
        inventory = REBUILD["digest"](REBUILD["BUILD"]["canonical"](files))
        restart = REBUILD["restart_identity"]("1" * 40 + ":" + "2" * 40 + ":" + inventory)
        identity = dict(commit=restart[0], tree=restart[1], sha256=inventory, files=files)
        for mode in (False, True):
            check = REBUILD["check_source"]
            check(identity, module_quotation=mode, restart=restart)
            for edit in ({"commit": "3" * 40}, {"tree": "4" * 40}, {"files": {}},
                         {"sha256": "5" * 64}, {"symlinks": {"link": "file"}}):
                reason = "different SDK commit or tree" if "commit" in edit or "tree" in edit else "different restart inventory"
                with self.subTest(edit=edit, mode=mode), self.assertRaisesRegex(ValueError, f"^{reason}$"):
                    check({**identity, **edit}, module_quotation=mode, restart=restart)
        first = dict(commit=restart[0], tree=restart[1], sourceInventorySha256=inventory,
                     registrySha256=REBUILD["SDK"]["registry_pin"], keyRegeneration={"states": 2},
                     releaseApproved=False, exportSha256={"model": "6" * 64})
        second = dict(first, moduleQuotation={"operations": 4})
        pair = REBUILD["check_pair"]
        pair(first, second, restart)
        for edit in ({"tree": "7" * 40}, {"registrySha256": "8" * 64}, {"releaseApproved": 0},
                     {"exportSha256": {}}, {"keyRegeneration": None}, {"moduleQuotation": None}):
            with self.subTest(edit=edit), self.assertRaisesRegex(ValueError, "^cold rebuilds differ$"):
                pair(first, {**second, **edit}, restart)
        for key in ("commit", "tree", "sourceInventorySha256", "registrySha256"):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "^wrong restart or registry$"):
                pair({**first, key: "0"}, {**second, key: "0"}, restart)

    def test_fixed_tree_and_quotation_inventory(self):
        check = REBUILD["check_source"]
        self.assertEqual(QUOTATION, HISTORICAL)
        check(HISTORICAL, module_quotation=False)
        files = {"Noctium/Authoring/QuoteModule.lean": "a" * 64}
        pin = REBUILD["digest"](REBUILD["BUILD"]["canonical"](files))
        identity = dict(QUOTATION, files=files, sha256=pin)
        with self.assertRaisesRegex(ValueError, "different module quotation source inventory"):
            check(identity, module_quotation=True)
        # A small synthetic inventory exercises the comparison without Git history.
        other = {"commit": "1" * 40, "tree": "2" * 40}
        with patch.dict(GLOBALS, QUOTATION_INVENTORY=pin, COMMIT=other["commit"], TREE=other["tree"]):
            check(other, module_quotation=False)
            check(identity, module_quotation=True)
            with self.assertRaisesRegex(ValueError, "different SDK commit or tree"):
                check(identity, module_quotation=False)
            for edit, text in (
                (other, "different SDK commit or tree"),
                ({"commit": other["commit"]}, "different SDK commit or tree"),
                ({"tree": other["tree"]}, "different SDK commit or tree"),
                ({"sha256": "0" * 64}, "different module quotation source inventory"),
                ({"files": {}}, "different module quotation source inventory"),
                (
                    {"files": dict(files, extra="b" * 64)},
                    "different module quotation source inventory",
                ),
                ({"symlinks": {"extra": "file"}}, "different module quotation source inventory"),
            ):
                with self.subTest(edit=edit), self.assertRaisesRegex(ValueError, text):
                    check(dict(identity, **edit), module_quotation=True)

    def test_exact_module_result_from_the_archived_source(self):
        check = REBUILD["check_module_quotation"]
        work = Path("cold")
        expected = REBUILD["QUOTATION_RESULT"] + b"\n"
        command = Mock(return_value=b"Lake build complete\n" + expected)
        with patch.dict(GLOBALS, command=command, environment=lambda folder: {"HOME": str(folder / "home")}):
            self.assertEqual(check(work), {
                "contract": "ModuleLedger", "sourceRoles": [0, 6, 8], "modelSourceRoles": 8,
                "scopedSourceRoles": 0, "operations": 4, "ledgerFilesCompared": 9,
                "nativeVerification": False, "deployedVerification": False,
            })
            command.assert_called_once_with(["bash", "tests/modules/positive-coverage.sh"],
                                            work / "source", {"HOME": "cold/home"})
            for output in (b"", expected + expected, expected + b"unexpected\n",
                           expected.replace(b"then 8/8", b"then 6/8"),
                           expected.replace(b"concrete checked 8/8", b"concrete checked 0/8"),
                           expected.replace(b"has 0/8", b"has 8/8"),
                           expected.replace(b"Matched 4", b"Matched 3"),
                           expected.replace(b"Rejected 4", b"Rejected 0"),
                           expected.replace(b"No native or deployment claim.", b"")):
                command.return_value = output
                with (
                    self.subTest(output=output),
                    self.assertRaisesRegex(
                        ValueError, "missing or changed ModuleLedger source coverage"
                    ),
                ):
                    check(work)

    def test_each_regenerated_export_joins_its_proof_role(self):
        exports = {"model": "1", "proofs": "2", "native-model": "3", "native-proofs": "4"}
        source, native = ({"modelSha256": model, "proofExportSha256": proof} for model, proof in (("1", "2"), ("3", "4")))
        roles = {"functional": source, "privacy": source, "native-soundness": native, "native-completeness": native}
        check = REBUILD["compare_exports"]
        check(exports, roles)
        for name in exports:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "export"):
                check({**exports, name: "0"}, roles)
        for role in roles:
            with self.subTest(role=role), self.assertRaisesRegex(ValueError, "SDK roles"):
                check(exports, {key: pins for key, pins in roles.items() if key != role})

    def test_cli_routes_the_same_selection_to_build_and_comparison(self):
        for flags, chosen in (([], False), (["--module-quotation"], True)):
            cold, compare = Mock(return_value=object()), Mock(return_value={})
            stream = io.StringIO()
            with patch.object(sys, "argv", ["rebuild-sdk-scalar.py", "before", *flags]), \
                    patch.dict(GLOBALS, reviewed_reports=Mock(), VERIFY={"checked": Mock()},
                               cold_lean=cold, rebuild_profile=Mock(), compare=compare), \
                    contextlib.redirect_stdout(stream):
                REBUILD["main"]()
            work, = cold.call_args.args
            cold.assert_called_once_with(work, module_quotation=chosen)
            compare.assert_called_once_with(work, Path("before"), cold.return_value, module_quotation=chosen)
            self.assertEqual(json.loads(stream.getvalue()), {"keyRegeneration": None})


if __name__ == "__main__":
    unittest.main()
