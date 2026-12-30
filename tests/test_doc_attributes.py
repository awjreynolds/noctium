import unittest

from tests.test_code_rules import CHECK, example_hits


class DocAttributes(unittest.TestCase):
    def test_rust_doc_attributes_are_not_promises(self):
        path = "runtime/src/example.rs"
        for attr in ['#[doc = "text"]', '#[doc=include_str!("a.md")]', '#[ doc = r#"text"# ]']:
            for visibility in ["", "pub ", "pub(crate) "]:
                with self.subTest(attr=attr, visibility=visibility):
                    code = f"{attr}\n{visibility}fn example() {{}}\n"
                    self.assertEqual(example_hits({path: code}), {path: {"doc-attribute": 1}})
            diff = f"+++ b/{path}\n@@ -0,0 +1 @@\n+{attr}\n"
            self.assertEqual(list(CHECK["new_docs"](diff, set())), [(path, 1)])
        self.assertEqual(example_hits({path: "#[doc(hidden)]\npub fn example() {}\n"}), {})


if __name__ == "__main__":
    unittest.main()
