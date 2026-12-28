import argparse
import json
from pathlib import Path
import runpy
import sys
import subprocess
from tempfile import TemporaryDirectory
from unittest.mock import patch

audit = runpy.run_path(str(Path(__file__).with_name("check-core-promises.py")))
root = audit["ROOT"]
prepare = audit["prepare"]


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
    impact = project / "Noctium/Backend/Impact.lean"
    source = impact.read_text()
    impact.write_text(source.replace(".dup => [[.native 0x30]]", ".dup => [[.native 0x31]]"))
    (project / "lakefile.lean").write_bytes((root / "lakefile.lean").read_bytes())
    with patch.dict(prepare.__globals__, ROOT=project):
        try:
            prepare(project / "changed")
        except ValueError as error:
            if str(error) != "review changed imports or core sources: ['Noctium/Backend/Impact.lean']":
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
        mutations(project, args.local)
