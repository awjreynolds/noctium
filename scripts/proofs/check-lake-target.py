import os
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[2]
os.chdir(root)
runner = runpy.run_path("scripts/check-unrun-lean.py")
files = {name for name in runner["repository_files"](root) if name.endswith(".lean")}
graph = runner["imports"](root, files)
proofs = sorted(name for name in graph if name.startswith("proofs/"))
if not proofs:
    sys.exit("No proof sources found")
if sys.argv[1:]:
    selected = sys.argv[1].replace(".", "/") + ".lean"
    if selected not in proofs:
        sys.exit(f"Unknown proof module: {sys.argv[1]}")
    proofs = [selected]
jobs = runner["jobs_for"](proofs, graph)
parent = root / "build/experiments"
parent.mkdir(parents=True, exist_ok=True)
with TemporaryDirectory(dir=parent, prefix="proofs.") as directory:
    scratch = Path(directory)
    lean = runner["lean_command"](scratch)
    sources = [source for _, source in jobs]
    if any(runner["TOKEN_FIXTURE"] in Path(source).read_text() for source in sources):
        subprocess.run(["lake", "build", "noctium"], check=True)
        runner["emit_token"](sources, scratch)
    os.environ["LEAN_NUM_THREADS"] = "1"
    failures = runner["compile_jobs"](lean, jobs, {}, 4, scratch)
print(f"{len(proofs)} proof modules, {len(jobs)} files including imports, {failures} failures")
sys.exit(1 if failures else 0)
