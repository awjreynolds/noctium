import json
import re
import unittest

from test_guide_examples import FENCE, ROOT, check, linked_repository, shell

ROWS = json.loads((ROOT / "tests/fixtures/opaque-texts.json").read_text())
STORED = [row for row in ROWS if row["stored"] is not None]
REFUSED = [row for row in ROWS if row["stored"] is None]
ENDS_IN_ZERO = (
    "Midnight refuses a text that ends with a zero byte. Remove the zero byte at the end."
)
HALF = (
    "half of a surrogate pair is not a character, and Lean would put a zero byte in its place. "
    "Write the whole character, for example 😀."
)
SHOWN = {
    "empty": '""',
    "composed letter": '"é"',
    "decomposed letter": '"e\\u0301"',
    "outside the basic plane": '"😀"',
    "1000 bytes": '"' + "x" * 60 + '…" (1000 bytes)',
    "zero byte inside": '"a\\u0000b"',
    "byte order mark": '"\\ufeff日本語"',
}

CONTRACT = """import Noctium.Frontend
open scoped Noctium

noctium_circuit written where
  public slot : Bytes32
  public text : OpaqueString
end
noctium_circuit asked where
  public slot : Bytes32
end
noctium_circuit expectedTexts where
  public slot : Bytes32
  public noteText : OpaqueString
  public slotText : OpaqueString
end
noctium_circuit counted where
  public text : OpaqueString
  public number : UInt 64
end
noctium_circuit named where
  public text : OpaqueString
end
noctium_circuit hidden where
  private text : OpaqueString
end
noctium_circuit nothing where
end

noctium_contract Texts where
  sealed cell title : OpaqueString
  cell note : OpaqueString
  tree notes : Bytes32 => OpaqueString
  map amounts : OpaqueString => UInt 64
  constructor(name : OpaqueString) where
    initialize title := name
  end
  entry store uses written where
    write note := disclose(text)
    insert notes[disclose(slot)] := disclose(text)
  end
  entry readNote uses nothing where
    read note as saved
    return text : OpaqueString := saved
  end
  entry readSlot uses asked where
    read notes[disclose(slot)] as saved
    return text : OpaqueString := saved
  end
  entry verify uses expectedTexts where
    read note as current
    read notes[disclose(slot)] as saved
    assert current == noteText, "wrong note"
    assert saved == slotText, "wrong slot"
  end
  entry count uses counted where
    insert amounts[disclose(text)] := disclose(number)
  end
  entry amount uses named where
    read amounts[disclose(text)] as saved
    return stored : UInt 64 := saved
  end
  entry once uses named where
    assert missing(amounts[disclose(text)]), "already counted"
    insert amounts[disclose(text)] := 1
  end
  entry keep uses hidden where
    write note := disclose(text)
  end
end
"""

HEAD = """import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Texts

private def slot (n : Nat) := List.replicate 32 n
"""


def literal(text):
    """Return a Lean expression for a text without relying on Lean's escapes."""
    codes = ", ".join(str(ord(letter)) for letter in text)
    return f"(String.ofList ([{codes}].map Char.ofNat))"


def run(work, tests):
    (work / "Contract.lean").write_text(CONTRACT)
    (work / "Tests.lean").write_text(
        HEAD + "def tests : List Test := [\n" + ",\n".join(tests) + "]\n"
    )
    result = shell("noctium test", work)
    return result.returncode, result.stdout + result.stderr


def round_trip(number, row):
    return f"""  unit "{row["name"]}" do
    let text := {literal(row["text"])}
    let s ← Texts.deploy text
    unless Texts.title s == some text do throw "wrong title"
    let s ← call s (Texts.store (slot {number}) text)
    unless Texts.note s == some text do throw "wrong note"
    let s ← call s Texts.readNote
    unless Texts.readNote.text s == some text do throw "wrong note answer"
    let s ← call s (Texts.readSlot (slot {number}))
    unless Texts.readSlot.text s == some text do throw "wrong slot answer"
    let s ← call s (Texts.count text 7)
    let s ← call s (Texts.amount text)
    unless Texts.amount.stored s == some 7 do throw "wrong amount\""""


class ReplayTexts(unittest.TestCase):
    def test_last_byte_in_cell_and_tree(self):
        body = """  unit "last byte" do
    let stem := "".pushn 'é' 16381
    let text := stem ++ "é"
    let changed := stem ++ "è"
    let s ← call (← Texts.deploy "") (Texts.store (slot 1) "")
    let s ← call s (Texts.store (slot 2) text)
    let s ← call s (Texts.verify (slot 1) text "")
    let s ← refuse s "wrong note" (Texts.verify (slot 2) changed text)
    let s ← refuse s "wrong slot" (Texts.verify (slot 2) text changed)
    let s ← call s (Texts.verify (slot 2) text text)
    let s ← call s Texts.readNote
    unless Texts.readNote.text s == some text do throw "wrong note answer"
    let s ← call s (Texts.readSlot (slot 2))
    unless Texts.readSlot.text s == some text do throw "wrong slot answer\""""
        with linked_repository("texts-") as work:
            code, output = run(work, [body])
        self.assertEqual(code, 0, output)
        self.assertIn("PASS compiled circuit replay (8 calls)", output)
        self.assertIn("Texts.verify compiled replay: 2 accepted, 2 refused by the circuit", output)

    def test_one_byte_too_many(self):
        for action, site in (
            ("Texts.deploy long", "constructor input 1 'name'"),
            ('call (← Texts.deploy "") (Texts.store (slot 1) long)', "call input 2 'text'"),
        ):
            body = f"""  unit "too long" do
    let long := "".pushn 'é' 16382 ++ "a"
    discard ({action})"""
            with self.subTest(site=site), linked_repository("texts-") as work:
                code, output = run(work, [body])
                self.assertEqual(code, 1, output)
                self.assertIn(f"{site}: OpaqueString has 32765 bytes, the limit is 32764 bytes", output)
                self.assertNotIn("PASS compiled circuit replay", output)

    def test_unsupported_text_storage_names_the_alternative(self):
        for original, invalid, help_text in (
            ("tree notes", "map notes", "tree notes : Bytes32 => OpaqueString"),
            ("read note as saved", "read title as saved", "cell title : OpaqueString"),
            ("write note :=", "write title :=", "cell title : OpaqueString"),
        ):
            with self.subTest(invalid=invalid):
                code, output = check(CONTRACT.replace(original, invalid, 1))
                self.assertEqual(code, 1, output)
                self.assertIn(f"help: Use '{help_text}'", output)

    def test_texts_in_fields_maps_and_answers(self):
        with linked_repository("texts-") as work:
            code, output = run(work, [round_trip(n, row) for n, row in enumerate(STORED, 1)])
        self.assertEqual(code, 0, output)
        self.assertIn(f"PASS compiled circuit replay ({5 * len(STORED)} calls)", output)
        self.assertNotIn("NOT CHANGED", output)
        for unjudged in re.findall("NOT JUDGED: (.*)", output):
            self.assertRegex(unjudged, r"^saved \(\d+\)$")
        self.assertNotIn("FAIL", output)

    def test_zero_byte_at_the_end_is_refused(self):
        for row in REFUSED:
            text = literal(row["text"])
            for body, site in (
                (f"discard (Texts.deploy {text})", "constructor input 1 'name'"),
                (
                    f'discard (call (← Texts.deploy "") (Texts.store (slot 1) {text}))',
                    "call input 2 'text'",
                ),
            ):
                with self.subTest(row=row["name"], site=site), linked_repository("texts-") as work:
                    code, output = run(work, [f'  unit "zero" do {body}'])
                    self.assertNotEqual(code, 0, output)
                    self.assertIn(f"{site}: {ENDS_IN_ZERO}", output)

    def test_half_surrogate_is_refused(self):
        with linked_repository("texts-") as work:
            code, output = run(
                work,
                [
                    '  unit "half" do discard (call (← Texts.deploy "a\\ud800b") Texts.readNote)',
                    '  unit "whole" do discard (call (← Texts.deploy "\\\\ud800") Texts.readNote)',
                ],
            )
        self.assertNotEqual(code, 0, output)
        self.assertEqual(output.count(HALF), 1, output)

    def test_failure_shows_the_text(self):
        for row in ROWS:
            if row["name"] not in SHOWN:
                continue
            text = literal(row["text"])
            with self.subTest(row=row["name"]), linked_repository("texts-") as work:
                body = f'let s ← call (← Texts.deploy "") (Texts.once {text})\n    '
                code, output = run(
                    work, [f'  unit "twice" do\n    {body}discard (call s (Texts.once {text}))']
                )
                self.assertNotEqual(code, 0, output)
                self.assertIn(f"once(text={SHOWN[row['name']]})", output)

    def test_private_text_stays_hidden(self):
        with linked_repository("texts-") as work:
            code, output = run(
                work,
                [
                    """  unit "keep" do
    let s ← call (← Texts.deploy "") (Texts.keep "secret")
    discard (refuse s "no rule" (Texts.keep "secret"))"""
                ],
            )
        self.assertNotEqual(code, 0, output)
        self.assertIn("keep()", output)
        self.assertNotIn("secret", output)

    def test_guide_text_example(self):
        page = (ROOT / "docs/guide/testing.md").read_text()
        example = dict(FENCE.findall(page))["lean text"].strip().replace("\n", "\n    ")
        with linked_repository("texts-") as work:
            code, output = run(work, [f'  unit "guide" do\n    {example}'])
        self.assertEqual(code, 0, output)
        self.assertIn("PASS compiled circuit replay (1 calls)", output)


if __name__ == "__main__":
    unittest.main()
