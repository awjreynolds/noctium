import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

audit = runpy.run_path(str(Path(__file__).with_name("check-core-promises.py")))
root = audit["ROOT"]
prepare = audit["prepare"]


def field_faults(value):
    for key, item in value.items():
        yield {**value, key: "changed"}
        yield {name: data for name, data in value.items() if name != key}
        yield {**value, key + "_extra": item}
        if isinstance(item, list):
            for index in range(len(item)):
                for replacement in ([], ["changed"], ["extra", item[index]]):
                    yield {**value, key: item[:index] + replacement + item[index + 1:]}


def structural_controls(project):
    challenge = (project / "CoreChallenge.lean").read_text()
    config = json.loads((project / "comparator.json").read_text())
    refused = 0
    for mutant in field_faults(config):
        try:
            audit["check_config"](mutant, challenge)
        except ValueError:
            refused += 1
        else:
            raise ValueError(f"accepted configuration {mutant}")
    print(f"{refused} comparator configuration faults refused")
    refused = 0
    for name, pin in json.loads((audit["REVIEW"] / "lines.json").read_text()).items():
        file, line = audit["check"](project, project, pin["source"], True)
        rows = (project / file).read_text().splitlines()
        audit["check_selection"](name, pin, rows, line)
        for key in pin["lines"]:
            index = line + int(key)
            for replacement in ([], ["changed"], ["extra", rows[index]]):
                changed = rows[:index] + replacement + rows[index + 1:]
                try:
                    audit["check_selection"](name, pin, changed, line)
                except ValueError:
                    refused += 1
                else:
                    raise ValueError(f"accepted changed source at {name} + {key}")
    print(f"{refused} selected source line faults refused")


def mutations(project, local):
    config = project / "comparator.json"
    settings = json.loads(config.read_text())
    command = ["lake", "comparator", "--paranoid"]
    if local:
        command.append("--inadvisably-no-sandbox")
        if sys.platform == "darwin" and (root / ".lake/build").exists():
            (project / ".lake").mkdir()
            subprocess.run(["cp", "-cR", root / ".lake/build", project / ".lake"], check=True)
    solution = project / "Noctium/CoreSolution.lean"
    original = solution.read_text()

    def compare(name, label, mutant, reason=None):
        settings["theorem_names"] = [name]
        config.write_text(json.dumps(settings))
        solution.write_text(mutant)
        run = subprocess.run(command, cwd=project, text=True, capture_output=True)
        output = run.stdout + run.stderr
        reason = reason or f"theorem statement do not match: '{name}'"
        if reason not in output or (run.returncode == 0) != (label == "restored"):
            raise ValueError(output)
        print(label, reason, flush=True)

    name = "Noctium.Backend.Impact.checkpointGroup"
    statement = "Op.checkpoint.fieldGroups = [[.native 0xff]]"
    compare(name, "weakened", original.replace(statement + " := rfl", "True := trivial"))
    compare(name, "hypothesis", original.replace("checkpointGroup :", "checkpointGroup (_ : True) :"))
    compare(name, "axiom", original.replace("theorem checkpointGroup",
            "axiom extra : False\ntheorem checkpointGroup").replace(
                statement + " := rfl", statement + " := False.elim extra"),
            "Illegal axiom detected: 'Noctium.Backend.Impact.extra'")
    compare(name, "restored", original, "Your solution is okay!")
    aligned = "nested.activityGuards.length = nested.operations.length"
    compare("Noctium.Backend.Impact.guardsAligned", "one guard short",
            original.replace(aligned, f"({aligned} ∨ nested.activityGuards.length + 1 = nested.operations.length)")
            .replace(".imp List.isEmpty_iff.mp id", ".imp List.isEmpty_iff.mp Or.inl"))
    group = 'rows.toList.countP (fun row => opcode row == "impact")'
    missing = original.replace(f"{group} = expected.groups.length",
                               f"({group} = expected.groups.length ∨ {group} + 1 = expected.groups.length)")
    missing = missing.replace("  validate_schedule accepted", """  by
    obtain ⟨rows, raw, seed, final, parsed, header, size, seeded, loop, groups, rest⟩ :=
      validate_schedule accepted
    exact ⟨rows, raw, seed, final, parsed, header, size, seeded, loop, Or.inl groups, rest⟩""")
    compare("Noctium.Backend.Native.acceptedSchedule", "missing group", missing)
    ordered = "(plan.operations.flatMap instructionOpcodes).map (fun n => some (Expr.native n))"
    shared = original.replace(ordered + " := by", ordered + """ ∨
      (plan.operations = [.dup, .checkpoint] ∧ plan.fieldGroups = [[.native 0x30, .native 0xff]]) := by
  left""")
    compare("Noctium.Backend.Impact.instructionOrder", "two operations sharing a group", shared)
    solution.write_text(original)
    witness_execution = project / "runtime/src/witness_execution.rs"
    saved = witness_execution.read_text()
    witness_execution.write_text(saved.replace("self.ledger = None;", "self.ledger = Some(ledger);"))
    try:
        audit["check_text_pins"](project)
    except ValueError as error:
        if not str(error).startswith("advanceText differs at "):
            raise
        print("changed cleanup", error)
    else:
        raise ValueError("accepted missing cleanup")
    witness_execution.write_text(saved)
    audit["check_text_pins"](project)
    impact = project / "Noctium/Backend/Impact/FieldGroups.lean"
    source = impact.read_text()
    impact.write_text(source.replace(".dup => [[.native 0x30]]", ".dup => [[.native 0x31]]"))
    (project / "lakefile.lean").write_bytes((root / "lakefile.lean").read_bytes())
    with patch.dict(prepare.__globals__, ROOT=project):
        try:
            prepare(project / "changed")
        except ValueError as error:
            if str(error) != "review changed imports or core sources: ['Noctium/Backend/Impact/FieldGroups.lean']":
                raise
            print("changed definition", error)
        else:
            raise ValueError("accepted changed dup opcode")
    impact.write_text(source)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--local", action="store_true")
    args = parser.parse_args()
    (root / ".lake").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=root / ".lake") as directory:
        project = Path(directory)
        prepare(project)
        structural_controls(project)
        mutations(project, args.local)
