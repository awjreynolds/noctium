"""Compare the theorem page with the list of published theorems, without Lean."""
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile
import unittest

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/published-statements.py"))
START = CHECK["HEADER"]


def faults(value):
    for key in list(value) if isinstance(value, dict) else range(len(value)):
        original = value[key]
        if isinstance(original, (list, dict)):
            yield from faults(original)
        value[key] = "changed"
        yield
        del value[key]
        yield
        if isinstance(value, list):
            value.insert(key, original)
            value.insert(key, original)
            yield
            del value[key]
        else:
            value[key] = original
            value[f"extra-{key}"] = original
            yield
            del value[f"extra-{key}"]
    if value == []:
        value.append("added")
        yield
        value.pop()


class PublishedTable(unittest.TestCase):
    def setUp(self):
        self.page = CHECK["PAGE"].read_text()
        self.rows = json.loads(CHECK["RECORD"].read_text())["theorems"]

    def test_the_page_holds_the_table_of_the_list(self):
        self.assertEqual(CHECK["with_table"](self.page, self.rows), self.page)
        self.assertEqual(CHECK["unlisted"](self.rows), ([], []))

    def test_every_change_of_the_table_is_seen(self):
        before, table = self.page.split(START)
        table = table[:table.index("\n\n") + 1]
        names = [row["name"] for row in self.rows]
        changes = [table.replace(f"`{name}`", new, 1) for name in names for new in ("`sorryAx`", "", f"`{name}`, `sorryAx`")]
        lines = table.splitlines(True)
        self.assertEqual(len(lines), len(CHECK["ITEMS"]))
        for index, line in enumerate(lines):
            changes += ["".join(lines[:index] + lines[index + 1:]), table.replace(line, line + line)]
        for extra in ("| Another | `ghost` |\n", "|Another|`ghost`|\n", "  | Another | `ghost` |\n"):
            changes += [table + extra, extra + table]
        for changed in changes:
            damaged = self.page.replace(table, changed)
            self.assertNotEqual(damaged, self.page)
            self.assertEqual(CHECK["with_table"](damaged, self.rows), self.page, changed)

    def test_every_change_of_the_list_is_seen(self):
        rows = [{**row, "modules": ["A"]} for row in self.rows]
        record = json.loads(CHECK["RECORD"].read_text())
        self.assertEqual(CHECK["RECORD"].read_text(), CHECK["listed"](rows))
        self.assertEqual({key for row in record["theorems"] for key in row}, {"name", "statement", "premises", "axioms", "fingerprint"})
        self.assertEqual([*CHECK["differences"](CHECK["listed"](rows), rows)], [])
        count = 0
        for _ in faults(record):
            changes = "".join(CHECK["differences"](json.dumps(record, ensure_ascii=False, indent=2) + "\n", rows, below=str))
            self.assertIn("published evidence changed", changes)
            count += 1
        self.assertGreater(count, 300)
        for row in record["theorems"]:
            good, row["fingerprint"] = row["fingerprint"], "0" * 64
            changes = "".join(CHECK["differences"](json.dumps(record), rows, below=str))
            self.assertEqual([line for line in changes.splitlines() if "theorem " in line and line.startswith("changed")],
                             [f"changed theorem {row['name']}. ['A']"])
            row["fingerprint"] = good
            changes = "".join(CHECK["differences"](json.dumps(record), [item for item in rows if item["name"] != row["name"]], below=str))
            self.assertIn(f"removed theorem {row['name']}\n", changes)

    def test_a_difference_names_the_changed_files_below_the_theorem(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)

            def commit(**files):
                for name, text in files.items():
                    (root / f"{name}.lean").write_text(text)
                subprocess.run(["git", "add", "."], cwd=root, check=True)
                subprocess.run(["git", "-c", "user.name=a", "-c", "user.email=a@example.invalid", "commit", "-qm", "a"], cwd=root, check=True)

            changed = lambda: CHECK["changed_modules"](["Sub.Low", "High", "New", "Same"], root)
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            (root / "Sub").mkdir()
            commit(High="1", Same="1", Other="1", **{"Sub/Low": "1"})
            self.assertEqual(changed(), "The list is in no commit yet")
            record = root / CHECK["RECORD"].relative_to(ROOT)
            record.parent.mkdir(parents=True)
            record.write_text("{}")
            commit()
            self.assertIn("no Lean file, look at the Lean version", changed())
            commit(Other="2", **{"Sub/Low": "2"})
            (root / "High.lean").write_text("2")
            (root / "New.lean").write_text("1")
            self.assertTrue(changed().endswith(": High.lean, New.lean, Sub/Low.lean"), changed())

    def test_the_table_stands_there_once(self):
        for damaged in (self.page.replace(START, ""), self.page + START):
            with self.assertRaisesRegex(ValueError, "must stand there once"):
                CHECK["with_table"](damaged, self.rows)

    def test_a_row_without_a_theorem_says_none(self):
        page = CHECK["with_table"](self.page, [])
        self.assertIn(START + "".join(f"| {item} | None |\n" for item in CHECK["ITEMS"]) + "\n", page)

    def test_an_unclassified_premise_is_refused(self):
        for row in self.rows:
            changed = [{**item, "premises": [*item["premises"], "law : Demo.Law"]} if item is row else item for item in self.rows]
            with self.assertRaisesRegex(ValueError, "classify new premises.*Demo.Law"):
                CHECK["with_table"](self.page, changed)

    def test_the_list_and_the_linked_theorems_are_the_same(self):
        for row in self.rows:
            rest = [item for item in self.rows if item is not row]
            self.assertEqual(CHECK["unlisted"](rest), ([row["name"].rsplit(".", 1)[1]], []))
        self.assertEqual(CHECK["unlisted"]([*self.rows, {"name": "Demo.ghost"}]), ([], ["Demo.ghost"]))

    def test_a_new_theorem_on_a_page_must_be_listed(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "docs").mkdir()
            shutil.copy(CHECK["PAGE"], root / "docs")
            (root / "docs/compiler.md").write_text("[`added`](../Added.lean)\n")
            (root / "Added.lean").write_text("theorem added : True := trivial\n")
            for name in ("proofs", "Noctium"):
                (root / name).symlink_to(ROOT / name)
            self.assertIn("added", CHECK["unlisted"](self.rows, root)[0])


if __name__ == "__main__":
    unittest.main()
