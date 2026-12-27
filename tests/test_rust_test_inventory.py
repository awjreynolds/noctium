#!/usr/bin/env python3
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import rust_test_inventory as rust  # noqa: E402


class SourceReader(unittest.TestCase):
    def read(self, files, features=frozenset()):
        with tempfile.TemporaryDirectory() as directory:
            for name, text in files.items():
                path = Path(directory) / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            tests = rust.SourceReader(Path(directory) / "root.rs", Path(directory)).read()
        return {test.name: test.ignored for test in tests if test.exists(features)}

    def test_modules_files_and_conditions(self):
        found = self.read({
            "root.rs": '''
                mod plain;
                #[path = "other/renamed.rs"]
                mod moved;
                #[cfg(feature = "localnet")]
                mod live { #[test] fn absent() {} }
                mod tests {
                    fn helper() { let brace = '{'; let text = "#[test] fn fake() {"; }
                    include!("shared.rs");
                    #[cfg(not(feature = "localnet"))]
                    #[test]
                    fn present() {}
                }
                // #[test] fn commented() {}
                #[test]
                #[ignore = "requires } a node"]
                fn last() {}
            ''',
            "plain.rs": "mod below;\n#[test]\nfn a() {}",
            "plain/below.rs": "#[test]\nfn b() {}",
            "other/renamed.rs": "#[test]\nfn c() {}",
            "shared.rs": "#[test]\nfn d() {}",
        })
        self.assertEqual(found, {"plain::below::b": False, "plain::a": False, "moved::c": False,
                                 "tests::d": False, "tests::present": False, "last": True})

    def test_condition_of_an_included_file_applies_to_its_tests_only(self):
        found = self.read({
            "root.rs": '#[cfg(feature = "localnet")]\ninclude!("live.rs");\n#[test]\nfn a() {}',
            "live.rs": "#[test]\nfn b() {}",
        })
        self.assertEqual(found, {"a": False})

    def test_condition_of_an_item_without_a_body_ends_there(self):
        live = '#[cfg(feature = "localnet")]\n'
        for item in ("use live::node;", 'compile_error!("choose one");', "mod live;",
                     "const LIMIT: u8 = 1;"):
            found = self.read({"root.rs": f"{live}{item}\nmod tests {{ #[test] fn a() {{}} }}",
                               "live.rs": "#[test]\nfn absent() {}"})
            self.assertEqual(found, {"tests::a": False}, item)

    def test_macro_tests(self):
        macro = '''macro_rules! cases {
            ($($name:ident: $index:literal),*) => { $(#[test] #[ignore] fn $name() {})* };
        }
        cases! { first: 0, second: 1 }'''
        self.assertEqual(self.read({"root.rs": macro}), {"first": True, "second": True})
        for change in (("$name", "$other"), ("$name:ident:", "$name:ident =")):
            with self.assertRaisesRegex(rust.InventoryError, r"root\.rs: cannot read tests from cases!$"):
                self.read({"root.rs": macro.replace(*change)})

    def test_unknown_condition_fails(self):
        self.assertEqual(self.read({"root.rs": "#[test]\nfn a() {}"}), {"a": False})
        with self.assertRaisesRegex(rust.InventoryError, "^unknown cfg predicate 'windows'$"):
            self.read({"root.rs": "#[cfg(windows)]\n#[test]\nfn a() {}"})


if __name__ == "__main__":
    unittest.main()
