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
    marker = "Token.claim source rule proved: "
    proof = f"«proof\x1b[31m\n{marker}forged»"
    premise = f"«premise\n{marker}bogus»"
    binder = f"«z\u2028\n{marker}bound»"
    (project / "B.lean").write_text(f"""axiom premiseB : False
theorem clash : False := premiseB
axiom {premise} : True
theorem {proof} : True := {premise}
theorem named ({binder} : Nat) : {binder} = 11 → True := fun _ => trivial
""")
    brief = project / "Brief.json"
    description = f"author\r\n{marker}from brief\u202e"
    brief.write_text(json.dumps({**json.loads(brief.read_text()), "ruleDescriptions": {"B.named": description}}))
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
    result = subprocess.run(command, capture_output=True, text=True)
    assert result.returncode == 0, result.stdout + result.stderr
    log = result.stdout
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    mib = peak / (2**20 if sys.platform == "darwin" else 1024)
    assert 0 < mib < 6144, f"five-file report peak RSS {mib:.0f} MiB, limit 6144 MiB"
    report = json.loads(output.read_text())
    for name, head in [("realBound", "@LE.le.{0} Nat instLENat"), ("realNotation", "globalCap"), ("realCustom", "customCap")]:
        statement = report["theoremStatements"]["Rules." + name]["statement"]
        assert statement.startswith(head + " ") and statement.endswith("(instOfNatNat (nat_lit 11)))"), statement
        assert "  " + statement.replace("\n", "\n  ") in log
    print("PASS imported delaborator, global notation and unexpander leave the compiled bounds intact", flush=True)
    assert report["theoremAxioms"]["B." + proof] == [premise]
    assert report["contractBrief"]["ruleDescriptions"]["B.named"] == description
    assert not any(line.lstrip().startswith(marker) for line in log.splitlines()), repr(log)
    assert all(ch not in log for ch in "\x1b\r\u2028\u202e")
    escaped = r"B.«proof\u{1b}[31m\u{a}" + marker + "forged»"
    assumption = r"«premise\u{a}" + marker + "bogus»"
    assert escaped + " (module B): not registered" in log
    assert escaped + " depends on " + assumption in log
    assert "additional axioms: " + assumption in log
    assert r"«z\u{2028}\u{a}" + marker + "bound»" in log
    assert r"B.named author description: author\u{d}\u{a}" + marker + r"from brief\u{202e}" in log
    print("PASS names, statements, axioms and descriptions stay on their report lines", flush=True)
    axioms = report["theoremAxioms"]
    assert axioms["A.clash"] == ["premiseA"], axioms
    assert axioms["B.clash"] == ["premiseB"], axioms
    assert axioms["Rules.finished"] == [], axioms
    print(f"PASS independent theorem names and axioms, five-file report peak RSS {mib:.0f} MiB", flush=True)
    output.unlink()
    bad_module = project / "Rules\nmodule marker.lean"
    bad_module.write_text("theorem other : True := trivial\n")
    result = subprocess.run(command, capture_output=True, text=True)
    assert refused(result) and "control character in project module name" in result.stderr
    assert not output.exists() and "module marker" not in result.stdout + result.stderr
    bad_module.unlink()
    print("PASS refused a line break in a module name", flush=True)
    (project / "Rules.lean").write_text("""
#eval show IO Unit from do
  let some path ← IO.getEnv "LEAN_PATH" | throw (IO.userError "missing search path")
  IO.FS.removeFile (System.FilePath.mk (path.splitOn ":").head! / "A.olean")
""")
    result = subprocess.run(command, capture_output=True, text=True)
    log = result.stdout + result.stderr
    assert refused(result) and "A.olean" in log and not output.exists(), log
    print("PASS missing compiled module stops the report")
