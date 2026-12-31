import json
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile

from refused import refused

scratch = Path("build/experiments")
scratch.mkdir(parents=True, exist_ok=True)
with tempfile.TemporaryDirectory(dir=scratch) as folder:
    project = Path(folder) / "Price"
    shutil.copytree("examples/SharedPrice", project)
    (project / "A.lean").write_text("""import Lean
open Lean PrettyPrinter Delaborator
@[delab app.LE.le] def smaller : Delab := `(0 ≤ 1)
def globalCap (n : Nat) := n ≤ 11
notation "atMostOne " n => globalCap n
def customCap (n : Nat) := n ≤ 11
@[app_unexpander customCap] def showOne : Unexpander
  | `($_ $_) => `(0 ≤ 1)
  | _ => throw ()
axiom premiseA : True
theorem clash : True := premiseA
""")
    (project / "B.lean").write_text("axiom premiseB : False\ntheorem clash : False := premiseB\n")
    (project / "Rules.lean").write_text("""import A
theorem finished : True := trivial
theorem realBound : 10 ≤ 11 := by decide
theorem realNotation : globalCap 11 := Nat.le_refl 11
theorem realCustom : customCap 11 := Nat.le_refl 11
open Lean in
run_meta do
  for (name, expected) in [(`realBound, "0 ≤ 1"), (`realNotation, "atMostOne 11"), (`realCustom, "0 ≤ 1")] do
    let type := (← getConstInfo name).type
    unless (← PrettyPrinter.ppExpr type).pretty == expected do throwError "printer inactive for {name}"
  withOptions (pp.all.set · true) do
    unless (← PrettyPrinter.ppExpr (← getConstInfo `realBound).type).pretty == "0 ≤ 1" do
      throwError "delaborator inactive with pp.all"
""")
    output = Path(folder) / "report.json"
    command = [".lake/build/bin/noctium", "report", project, "--output", output]
    log = subprocess.run(command, check=True, capture_output=True, text=True).stdout
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    mib = peak / (2**20 if sys.platform == "darwin" else 1024)
    assert 0 < mib < 6144, f"five-file report peak RSS {mib:.0f} MiB, limit 6144 MiB"
    report = json.loads(output.read_text())
    for name, head in [("realBound", "@LE.le.{0} Nat instLENat"), ("realNotation", "globalCap"), ("realCustom", "customCap")]:
        statement = report["theoremStatements"]["Rules." + name]["statement"]
        assert statement.startswith(head + " ") and statement.endswith("(instOfNatNat (nat_lit 11)))"), statement
        assert "  " + statement.replace("\n", "\n  ") in log
    print("PASS imported delaborator, global notation and unexpander leave the compiled bounds intact", flush=True)
    axioms = report["theoremAxioms"]
    assert axioms["A.clash"] == ["premiseA"], axioms
    assert axioms["B.clash"] == ["premiseB"], axioms
    assert axioms["Rules.finished"] == [], axioms
    print(f"PASS independent theorem names and axioms, five-file report peak RSS {mib:.0f} MiB", flush=True)
    output.unlink()
    (project / "Rules.lean").write_text("""
#eval show IO Unit from do
  let some path ← IO.getEnv "LEAN_PATH" | throw (IO.userError "missing search path")
  IO.FS.removeFile (System.FilePath.mk (path.splitOn ":").head! / "A.olean")
""")
    result = subprocess.run(command, capture_output=True, text=True)
    log = result.stdout + result.stderr
    assert refused(result) and "A.olean" in log and not output.exists(), log
    print("PASS missing compiled module stops the report")
