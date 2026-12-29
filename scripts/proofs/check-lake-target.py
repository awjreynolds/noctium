import os
from pathlib import Path
import runpy
import sys

root = Path(__file__).resolve().parents[2]
os.chdir(root)
runner = runpy.run_path("scripts/check-unrun-lean.py")
proofs = runner["hosted_proofs"](root)
if not proofs:
    sys.exit("No proof sources found")
if sys.argv[1:]:
    selected = sys.argv[1].replace(".", "/") + ".lean"
    proofs = [*proofs, *(name for name in runner["LOCAL"] if name.startswith("proofs/"))]
    if selected not in proofs:
        sys.exit(f"Unknown proof module: {sys.argv[1]}")
    proofs = [selected]
else:
    for name, (script, option) in runner["LOCAL"].items():
        print(f"NOT RUN: {name}. Run {script} {option}.", file=sys.stderr)
sys.exit(1 if runner["check_selected"](proofs, all_library=len(sys.argv) == 1) else 0)
