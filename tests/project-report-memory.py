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
    (project / "A.lean").write_text("axiom premiseA : True\ntheorem clash : True := premiseA\n")
    (project / "B.lean").write_text("axiom premiseB : False\ntheorem clash : False := premiseB\n")
    (project / "Rules.lean").write_text("theorem finished : True := trivial\n")
    output = Path(folder) / "report.json"
    command = [".lake/build/bin/noctium", "report", project, "--output", output]
    subprocess.run(command, check=True)
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    mib = peak / (2**20 if sys.platform == "darwin" else 1024)
    assert 0 < mib < 6144, f"five-file report peak RSS {mib:.0f} MiB, limit 6144 MiB"
    axioms = json.loads(output.read_text())["theoremAxioms"]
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
