import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CASES = [
    ("read supply as before", "read supply[to] as before", "supply",
     "Cell 'supply' holds one value.\nhelp: Read the cell as 'read supply as before'."),
    ("read balances[sender] as held", "read balances as held", "balances",
     "Map 'balances' needs one key, found 0.\nhelp: Use 'read balances[key] as held' with a Bytes32 key."),
    ("member balances[to] as known", "member balances as known", "balances",
     "Map 'balances' needs one key, found 0.\nhelp: Use 'member balances[key] as known' with a Bytes32 key."),
    ("initialize supply := 0", "initialize balances := 0", "balances",
     "'initialize' needs a cell. 'balances' is a map.\nhelp: Set one map entry with 'insert balances[key] := value'."),
    ("initialize supply := 0", "initialize suply := 0", "suply",
     "Unknown constructor cell 'suply'.\nhelp: Did you mean 'supply'?"),
    ("cell supply : UInt 32", "cell supply : UInt 32\n  cell supply : UInt 32", "supply",
     "State 'supply' is already declared.\nhelp: Give each state declaration a unique name and update its uses."),
    ("entry transfer uses", "entry mint uses", "mint",
     "Entry 'mint' is already declared.\nhelp: Give each entry a unique name and update its callers."),
    ("initialize supply := 0", "initialize supply := 0\n    initialize supply := 1", "initialize",
     "The constructor sets 'supply' twice.\nhelp: Combine both initial values in one 'initialize supply' statement."),
    ("persistentHash32(secret)", "persistentHash32(amount)", "amount",
     "persistentHash32 expects Bytes32, found UInt 32.\nhelp: Pass the 32-byte value you want to hash."),
    ("persistentHash32(secret), expected", "persistentHash32(secret), amount", "amount",
     "eq compares Bytes32 with UInt 32.\nhelp: Compare two Bytes32 values, for example a hash and a stored hash."),
]


def main():
    source = (ROOT / "examples/Owned/Contract.lean").read_text()
    experiments = ROOT / "build/experiments"
    experiments.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=experiments) as folder:
        for old, new, token, message in CASES:
            prefix, match, suffix = source.partition(old)
            if not match:
                raise ValueError(old)
            before = prefix + new[:new.rindex(token)]
            line = before.count("\n") + 1
            column = len(before.rsplit("\n", 1)[-1])
            expected = f"Contract.lean:{line}:{column}: error: {message}\n"
            Path(folder, "Contract.lean").write_text(prefix + new + suffix)
            result = subprocess.run(
                ["lean", "Contract.lean"], cwd=folder, text=True,
                env=dict(os.environ, LEAN_PATH=str(ROOT / ".lake/build/lib/lean")),
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            if result.returncode != 1 or result.stdout != expected:
                raise AssertionError(f"{new}\nexpected {expected}got {result.stdout}")
            print(f"PASS Owned line {line} {new.splitlines()[-1].strip()}")


if __name__ == "__main__":
    main()
