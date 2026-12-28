from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / ".lake/build/bin/noctium"
CRASH = "Lean stopped with exit code"
HEADER = "import Noctium.Frontend\nopen scoped Noctium\n"
CIRCUIT = "noctium_circuit request where\n  public amount : {}\nend\n"
LOOP = """noctium_contract Batch where
  entry applyBatch uses request where
    for i in 0 ..< 16385 do end
  end
end
"""
SET = """noctium_contract Batch where
  set registered : Native
  constructor(key : Native) where
%s  end
  entry inspect uses request where
    member registered[amount] as found
    return present : Bool := found
  end
end
"""
INTERFACE = """noctium_interface Batch where
  entry inspect accepts [%s] yields [answer : Native]
end
"""
ROOT_LAYOUT = """open Noctium.Backend.Impact
#eval show IO Unit from do
  match Plan.nestRoot 3375 {} with
  | .ok _ => pure ()
  | .error e => throw (IO.userError e)
  match Plan.nestRoot 3376 {} with
  | .ok _ => pure ()
  | .error e => throw (IO.userError e)
"""
PROBES = [
    (ROOT_LAYOUT, "a contract has 3376 ledger fields; the limit is 3375"),
    (INTERFACE % ", ".join(f"arg{i} : Native" for i in range(257)), "contract interface ABI exceeds 256 fields"),
    (CIRCUIT.format("UInt 249"), "Use UInt 248 or fewer bits"),
    (CIRCUIT.format(f"UIntRange {2**248+1}"), "Use an exclusive UIntRange bound of at most 2^248."),
    (CIRCUIT.format("Bytes 16777217"), "byte string length exceeds the maximum of 16777216"),
    (CIRCUIT.format("Native") + LOOP, "Use at most 16384 ledger loop iterations"),
    (CIRCUIT.format("Native") + SET % ("    insert registered[disclose(key)]\n" * 65),
     "Use at most 64 collection actions in a constructor."),
]


def main():
    parent = ROOT / "build/experiments"
    parent.mkdir(parents=True, exist_ok=True)
    failures = []
    with tempfile.TemporaryDirectory(dir=parent) as tmp:
        path = Path(tmp) / "Over.lean"
        for body, expected in PROBES:
            path.write_text(HEADER + body)
            result = subprocess.run([CLI, "check", path], cwd=ROOT, capture_output=True, text=True)
            output = result.stdout + result.stderr
            if result.returncode != 1 or CRASH in output or expected not in output:
                failures.append(f"expected {expected!r}, got {output}")
            else:
                print("PASS", expected)
    if failures:
        raise SystemExit("\n".join(failures))


if __name__ == "__main__":
    main()
