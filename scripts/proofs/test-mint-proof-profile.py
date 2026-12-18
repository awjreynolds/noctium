"""Local rejection checks against small Lean exports. Run after building the auditor."""
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CHECK = runpy.run_path(str(HERE / "check-mint-proof-profile.py"))
PROOFS = [proof for proof, _ in CHECK["ROLES"].values()]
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

        def exercise(module, error=None, roots=PROOFS, *, replacement=None, statements=model):
            declarations = {proof: f"theorem {proof} : True := True.intro" for proof in PROOFS}
            if replacement:
                proof, declaration = replacement
                declarations[proof] = declaration
            candidate = export(module, "\n".join(declarations.values()) + "\n", roots)
            result = subprocess.run(["lean", "--run", HERE / "AuditMintExport.lean", statements, candidate],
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

        exercise("OtherModel")
        exercise("Missing", "missing_proof", PROOFS[1:])
        exercise("MissingPacked", "missing_proof: " + PROOFS[-1], PROOFS[:-1])
        old = export("ThreeRoles", "".join(f"def {anchor} : Prop := True\n" for anchor in ANCHORS[:-1]),
                     ANCHORS[:-1] + CHECK["AXIOMS"])
        exercise("MissingAnchor", "missing_trusted_model_root: MintAudit.packed", statements=old)
        for module, proof in (("Weaker", PROOFS[0]), ("WeakerPacked", PROOFS[-1])):
            exercise(module, "wrong_statement: " + proof,
                     replacement=(proof, f"theorem {proof} : True → True := fun x => x"))
        for module, proof in (("Forbidden", PROOFS[0]), ("ForbiddenPacked", PROOFS[-1])):
            exercise(module, "forbidden_axiom: forbidden",
                     replacement=(proof, "axiom forbidden : True\ntheorem intermediate : True := forbidden\n"
                                  f"theorem {proof} : True := intermediate"))
        # Keep the other role exports fixed. Each substitute is a valid theorem
        # at the expected callee name, with one required effect removed.
        processor = CHECK["ROLES"]["processor"][0]
        credit_proof = CHECK["ROLES"]["credit"][0]
        supply = "oldSupply + amount - oldSupply = amount"
        credit = "oldCredit + amount - oldCredit = amount"
        processor_body = f"∀ oldSupply oldCredit amount : Nat, {supply} ∧ {credit}"
        callee_model = export(
            "CalleeEffects",
            "".join(f"def {anchor} : Prop := {processor_body if anchor == 'MintAudit.processor' else 'True'}\n"
                    for anchor in ANCHORS),
            ANCHORS + CHECK["AXIOMS"],
        )
        exercise("MissingCredit", "missing_proof: " + credit_proof,
                 roots=[proof for proof in PROOFS if proof != credit_proof])
        exercise("BothEffects", replacement=(processor, f"theorem {processor} : {processor_body} := by simp"),
                 statements=callee_model)
        for module, weaker in (("SupplyOnly", f"∀ oldSupply _ amount : Nat, {supply}"),
                               ("CreditOnly", f"∀ _ oldCredit amount : Nat, {credit}")):
            exercise(module, "wrong_statement: " + processor,
                     replacement=(processor, f"theorem {processor} : {weaker} := by simp"),
                     statements=callee_model)
        print("Mint model, role, weakened callee effects and forbidden axiom controls passed")


if __name__ == "__main__":
    main()
