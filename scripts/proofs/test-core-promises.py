import argparse
import json
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory
from unittest.mock import patch

audit = runpy.run_path(str(Path(__file__).with_name("check-core-promises.py")))
root = audit["ROOT"]
prepare = audit["prepare"]


def mutations(project, local):
    config = project / "comparator.json"
    settings = json.loads(config.read_text())
    name = "CoreLines.finishOrder"
    settings["theorem_names"] = [name]
    config.write_text(json.dumps(settings))
    command = ["lake", "comparator", "--paranoid"]
    if local:
        command.append("--inadvisably-no-sandbox")
    solution = project / "Noctium/CoreSolution.lean"
    for file in (solution, project / "CoreChallenge.lean"):
        text = file.read_text().split("namespace CoreLines\n")[1]
        file.write_text("import Noctium.CoreLines\nnamespace CoreLines\n" + text)
    original = solution.read_text()
    statement = original.split("theorem finishOrder : ")[1].split(" := rfl")[0]
    mismatch = f"theorem statement do not match: '{name}'"
    for label, mutant, reason in [
        ("weakened", original.replace(statement + " := rfl", "True := trivial"), mismatch),
        ("hypothesis", original.replace("finishOrder :", "finishOrder (_ : True) :"), mismatch),
        ("axiom", original.replace("theorem finishOrder", "axiom extra : False\ntheorem finishOrder")
         .replace(statement + " := rfl", statement + " := False.elim extra"),
         "Illegal axiom detected: 'CoreLines.extra'"),
        ("restored", original, "Your solution is okay!"),
    ]:
        solution.write_text(mutant)
        run = subprocess.run(command, cwd=project, text=True, capture_output=True)
        output = run.stdout + run.stderr
        if reason not in output or (run.returncode == 0) != (label == "restored"):
            raise ValueError(output)
        print(label, reason, flush=True)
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
