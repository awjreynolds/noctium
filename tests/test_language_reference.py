import runpy
import unittest
from pathlib import Path
from unittest.mock import patch

root = Path(__file__).resolve().parents[1]
language = runpy.run_path(str(root / "scripts/check-language.py"))

EVERY_PULL_REQUEST = True


class LanguageReferenceTests(unittest.TestCase):
    def test_string_spaces_survive(self):
        self.assertNotEqual(language["excerpt"]('assert x, "lower  limit"'),
                            language["excerpt"]('assert x, "lower limit"'))

    def test_published_rows_pass(self):
        rows = language["read_rows"]()
        language["check_variants"](rows)
        for key, row in rows.items():
            with self.subTest(key=key):
                language["check_row"](key, row)

    def test_status_for_every_form(self):
        rows = language["read_rows"]()
        for key, row in rows.items():
            expected = language["coverage"](*key)
            self.assertEqual(row.status, expected, key)
            for status in {"Rule", "After", "No", "Context", "Refused"} - {expected}:
                with self.subTest(key=key, status=status), self.assertRaisesRegex(ValueError, "wrong check label"):
                    language["check_row"](key, row._replace(status=status))

    def test_required_variants(self):
        rows = language["read_rows"]()
        for key in language["VARIANTS"]:
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "Missing or unknown variants"):
                language["check_variants"]({k: v for k, v in rows.items() if k != key})

    def test_receipt_filters(self):
        rows = language["read_rows"]()
        for key, row in rows.items():
            if "ReceiveCoin" in key[1]:
                with self.subTest(key=key), self.assertRaisesRegex(ValueError, "wrong colour filter"):
                    language["check_row"](key, row._replace(meaning="Restricted." if "anyColor" in row.snippet
                                                          else "Unrestricted."))

    def test_event_omission(self):
        events = language["read_events"]()
        with self.assertRaisesRegex(ValueError, "Expected event fields and labels"):
            language["check_events"]({k: v for k, v in events.items() if k != "Misc"}, events)

    def test_event_fields_and_status(self):
        events = language["read_events"]()
        language["check_events"](events, events)
        for name, (fields, status) in events.items():
            items = fields.split(", ")
            for i in range(len(items)):
                for changes in ([], ["wrong Bool"], [items[i], items[i]]):
                    changed = ", ".join(items[:i] + changes + items[i + 1:])
                    with self.subTest(name=name, fields=changed), self.assertRaisesRegex(ValueError, "Expected event fields and labels"):
                        language["check_events"]({**events, name: (changed, status)}, events)
            for label in {"Rule", "After", "No", "Context", "Refused"} - {status}:
                with self.subTest(name=name, status=label), self.assertRaisesRegex(ValueError, "Expected event fields and labels"):
                    language["check_events"]({**events, name: (fields, label)}, events)

    def test_duplicate_kind(self):
        with self.assertRaisesRegex(ValueError, "Duplicate parser kind"):
            language["check"]({}, 'kind ["nlexpr","nlexprTrue"]\n' * 2)

    def test_required_qualifications(self):
        for key, row in language["read_rows"]().items():
            if "KeepingNumber" in key[1] or key[1] in {"nlexprToBytes32(_)", "nlupdateEmitEvent(_,_)"}:
                with self.assertRaisesRegex(ValueError, "missing numbering behaviour|Missing toBytes32 operand restriction|Missing ledger event limit"):
                    language["check_row"](key, row._replace(meaning="Keep the number."))

    def test_token_helper_expansions(self):
        status = language["rules"]["expression_status"]
        env = status.__globals__
        for form, name in (("NativeToken()", "nativeToken"), ("TokenType(_,_)", "tokenType")):
            self.assertEqual(status(form), "After")
            for key in ("READ_HASHES", "LOWER_HASH"):
                branch = next(line for line in env[key].splitlines() if "." + name in line)
                for replacement in ("", branch + " changed", branch.replace(name, "other"), branch + "\n" + branch):
                    with self.subTest(form=form, key=key, replacement=replacement), patch.dict(
                        env, {key: env[key].replace(branch, replacement)}
                    ), self.assertRaisesRegex(ValueError, "Review whole-call coverage"):
                        status(form)
            source = env["definition"](env["HASHES"], name + "Source")
            for replacement in ("", source + " changed", source.replace("bytes32", "other")):
                with self.subTest(form=form, replacement=replacement), patch.dict(
                    env, definition=lambda *_: replacement
                ), self.assertRaisesRegex(ValueError, "Review whole-call coverage"):
                    status(form)

    def test_changed_checker_rules(self):
        rules = language["rules"]
        check = rules["check_mapping"]
        sets = [rules["EFFECTS"], rules["CONTEXT"]]
        for index, original in enumerate(sets):
            for name in original:
                for replacement in (set(), {"unexpectedRule"}, {name, "extraRule"}):
                    with self.subTest(index=index, name=name, replacement=replacement):
                        changed = sets.copy()
                        changed[index] = original - {name} | replacement
                        with self.assertRaisesRegex(ValueError, "Review whole-call coverage for"):
                            check(*changed)


if __name__ == "__main__":
    unittest.main()
