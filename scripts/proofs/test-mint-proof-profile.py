"""Local rejection checks against small Lean exports. Run after building the auditor."""
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CHECK = runpy.run_path(str(HERE / "check-mint-proof-profile.py"))
PROOFS = [CHECK["CASE"]["SOURCE_POLICY"][key + "Theorem"] for key in CHECK["ROLES"]]
ANCHORS = ["MintAudit." + key for key in CHECK["ROLES"]]


def main():
    with tempfile.TemporaryDirectory(dir="build/experiments") as name:
        work = Path(name).resolve()
        env = dict(os.environ, LEAN_PATH=str(work) + os.pathsep + os.environ["LEAN_PATH"])

        def export(module, body, names):
            source = work / (module + ".lean")
            source.write_text(body)
            subprocess.run(["lean", "--root", work, "-o", source.with_suffix(".olean"), source],
                           env=env, check=True)
            path = work / (module + ".ndjson")
            with path.open("wb") as stream:
                subprocess.run(["leanexport", module, "--", *names], stdout=stream,
                               env=env, check=True)
            return path

        model = export("Model", "".join(f"def {anchor} : Prop := True\n" for anchor in ANCHORS),
                       ANCHORS + CHECK["AXIOMS"])
        try:
            CHECK["audit"](work, "0" * 64)
        except ValueError as error:
            if str(error) != "mint model pin mismatch":
                raise
        else:
            raise AssertionError("accepted changed model pin")

        def exercise(module, first, error=None, roots=PROOFS):
            other = "".join(f"theorem {proof} : True := True.intro\n" for proof in PROOFS[1:])
            candidate = export(module, first + "\n" + other, roots)
            result = subprocess.run(["lean", "--run", HERE / "AuditMintExport.lean", model, candidate],
                                    env=env, capture_output=True, text=True, timeout=120)
            if error:
                if result.returncode != 1 or error not in result.stderr:
                    raise AssertionError((module, result.stderr))
            else:
                result.check_returncode()
                try:
                    CHECK["roles"](json.loads(result.stdout))
                except ValueError as exc:
                    if "mint role mismatch" not in str(exc):
                        raise
                else:
                    raise AssertionError("accepted an unrelated model")

        valid = f"theorem {PROOFS[0]} : True := True.intro"
        exercise("OtherModel", valid)
        exercise("Missing", valid, "missing_proof", PROOFS[1:])
        exercise("Weaker", f"theorem {PROOFS[0]} : True → True := fun x => x", "wrong_statement")
        exercise("Forbidden", "axiom forbidden : True\ntheorem intermediate : True := forbidden\n"
                 f"theorem {PROOFS[0]} : True := intermediate", "forbidden_axiom: forbidden")
        print("Mint model, role, missing proof, weakened statement and forbidden axiom controls passed")


if __name__ == "__main__":
    main()
