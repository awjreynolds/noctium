import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[2]
sources = {p.stem: p.read_text() for p in (root / "proofs").glob("*.lean")}
imports = {name: set(re.findall(r"^import proofs\.(\w+)", source, re.M))
           for name, source in sources.items()}
readers = {name for name, source in sources.items()
           if re.search(r'let some \w+ ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR"', source)}
excluded = set(readers)
while more := {name for name, deps in imports.items() if deps & excluded} - excluded:
    excluded.update(more)
included = sources.keys() - excluded
leaves = sorted(included - set().union(*(imports[name] for name in included)))
library = (root / "lakefile.lean").read_text().split("lean_lib Proofs where", 1)[1]
modules = {"proofs." + name for name in included}
pending = list(modules)
while pending:
    source = root / (pending.pop().replace(".", "/") + ".lean")
    for module in re.findall(r"^import ((?:examples|tests|scripts)\.[\w.]+)", source.read_text(), re.M):
        if module not in modules:
            modules.add(module)
            pending.append(module)
support = sorted(module for module in modules if not module.startswith("proofs."))
targets = ["proofs", *support, *("proofs." + name for name in leaves)]
expected = ",\n".join(f"    .one `{name}" for name in targets)
if library.split("  globs := #[\n", 1)[-1].split("\n  ]", 1)[0] != expected:
    sys.exit(f"Expected Proofs globs:\n{expected}")
for name in sorted(excluded):
    print("reads" if name in readers else "imports", f"proofs.{name}")
print(f"Proofs: {len(included)} modules, {len(readers)} fixture readers, "
      f"{len(excluded - readers)} dependent modules excluded")
