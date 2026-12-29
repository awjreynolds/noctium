import os
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[2]


def main():
    os.chdir(ROOT)
    runner = runpy.run_path("scripts/check-unrun-lean.py")
    proofs = sorted(path.as_posix() for path in Path("proofs").rglob("*.lean"))
    if not proofs:
        sys.exit("No proof sources found")
    if sys.argv[1:]:
        selected = sys.argv[1].replace(".", "/") + ".lean"
        if selected not in proofs:
            sys.exit(f"Unknown proof module: {sys.argv[1]}")
        proofs = [selected]
    sys.exit(1 if runner["check_selected"](proofs, all_library=len(sys.argv) == 1) else 0)


if __name__ == "__main__":
    main()
