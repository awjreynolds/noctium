#!/usr/bin/env python3
"""Exercise the standalone ScalarWitness audit against synthetic export variants."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
AUDIT = ROOT / "scripts/proofs/audit-sdk-scalar-registration.py"
NAMESPACE = "Noctium.SDKScalarRegistration"
ANCHOR = NAMESPACE + ".Preservation"
PROOF = NAMESPACE + ".preservation"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def main():
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    toolchain = Path(prefix) / "bin"
    exporter = toolchain / "leanexport"
    with tempfile.TemporaryDirectory(prefix="scalar-registration-controls.") as tmp:
        work = Path(tmp)
        env = dict(os.environ)
        env["PATH"] = str(toolchain) + os.pathsep + env.get("PATH", "")
        lean_path = env.get("LEAN_PATH")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(work), lean_path)))

        def exported(name, body, roots, imports=""):
            source = imports + f"namespace {NAMESPACE}\n{body}\nend {NAMESPACE}\n"
            (work / (name + ".lean")).write_text(source, encoding="utf-8")
            subprocess.run([toolchain / "lean", "-o", name + ".olean", name + ".lean"],
                           cwd=work, env=env, check=True)
            output = work / (name + ".ndjson")
            with output.open("wb") as stream:
                subprocess.run([exporter, name, "--", *roots], cwd=work, env=env,
                               stdout=stream, check=True)
            return output

        model = exported("Model", "def Preservation : Prop := ∀ n : Nat, n = n",
                         [ANCHOR, *AXIOMS])
        proof = exported("Proof", "theorem preservation : Preservation := fun _ => rfl",
                         [PROOF], "import Model\n")
        model_pin = hashlib.sha256(model.read_bytes()).hexdigest()

        def run(trusted, candidate, pin):
            return subprocess.run([
                sys.executable, "-B", AUDIT, "--model-export", trusted,
                "--trusted-model-sha256", pin, "--proof-export", candidate,
            ], env=env, text=True, capture_output=True, check=False)

        def rejects(label, trusted, candidate, error, pin=None):
            approved = pin if pin is not None else hashlib.sha256(trusted.read_bytes()).hexdigest()
            result = run(trusted, candidate, approved)
            assert result.returncode == 1 and error in result.stderr, (label, result)
            print(f"{label}: {error}")

        result = run(model, proof, model_pin)
        assert result.returncode == 0, result.stderr
        data = json.loads(result.stdout)
        assert data["operation"] == "TypedWitness.ScalarWitness.claim" and data["entrypointIndex"] == 0
        assert data["trustedModelSha256"] == model_pin
        assert data["proofExportSha256"] == hashlib.sha256(proof.read_bytes()).hexdigest()
        record = data["roleRecord"]
        assert record["role"] == "elaboration" and record["proofDeclaration"] == PROOF
        assert record["obligationDeclaration"] == record["policyDeclaration"] == record["proposition"] == ANCHOR
        assert "∀" in record["policyNormalizedProposition"] and record["axioms"] == []
        print("exact model and proof: accepted")

        with_axiom = exported("AllowedAxiom", """
theorem preservation : Preservation :=
  Eq.mp (propext ⟨fun _ _ => rfl, fun _ => True.intro⟩) True.intro
""", [PROOF], "import Model\n")
        result = run(model, with_axiom, model_pin)
        assert result.returncode == 0, result.stderr
        assert json.loads(result.stdout)["roleRecord"]["axioms"] == ["propext"]
        print("approved axiom: accepted and reported")

        rejects("wrong model pin", model, proof, "wrong trusted model digest", "0" * 64)
        missing = exported("Missing", "theorem alternate : True := True.intro",
                           [NAMESPACE + ".alternate"])
        model_with_proof = exported("ModelWithProof", """
def Preservation : Prop := ∀ n : Nat, n = n
theorem preservation : Preservation := fun _ => rfl
""", [ANCHOR, PROOF, *AXIOMS])
        rejects("proof only supplied by model", model_with_proof, missing, "missing_proof: " + PROOF)
        rejects("wrong proof root", model, missing, "missing_proof: " + PROOF)
        axiom_model = exported("AxiomsOnlyModel", "", AXIOMS)
        rejects("anchor only supplied by candidate", axiom_model, proof,
                "missing_trusted_model_root: " + ANCHOR)
        weaker = exported("Weaker", "theorem preservation : True := True.intro", [PROOF])
        rejects("weakened statement", model, weaker, "wrong statement for " + PROOF)
        unnamed = exported("Unnamed", "theorem preservation : ∀ n : Nat, n = n := fun _ => rfl",
                           [PROOF])
        rejects("equivalent unnamed statement", model, unnamed, "wrong statement for " + PROOF)
        definition = exported("Definition", "set_option linter.defProp false in def preservation : Preservation := fun _ => rfl",
                              [PROOF], "import Model\n")
        rejects("candidate definition", model, definition, "expected theorem " + PROOF)
        forbidden = exported("Forbidden", """
axiom assumed : Preservation
theorem preservation : Preservation := assumed
""", [PROOF], "import Model\n")
        rejects("forbidden axiom", model, forbidden, "forbidden_axiom: " + NAMESPACE + ".assumed")
        replacement = exported("Replacement", """
def Preservation : Prop := True
theorem preservation : Preservation := True.intro
""", [PROOF])
        rejects("changed model in proof export", model, replacement, "model_declaration_mismatch: " + ANCHOR)
        axiom_anchor = exported("AxiomAnchor", "axiom Preservation : Prop", [ANCHOR, *AXIOMS])
        rejects("model axiom anchor", axiom_anchor, weaker, "expected definition " + ANCHOR)
        non_prop = exported("NonProp", "def Preservation : Type := Nat", [ANCHOR, *AXIOMS])
        rejects("non-Prop model anchor", non_prop, weaker, "expected monomorphic Prop " + ANCHOR)
        polymorphic = exported("Polymorphic", "def Preservation.{u} : Prop := ∀ _ : Type u, True",
                               [ANCHOR, *AXIOMS])
        rejects("polymorphic model anchor", polymorphic, weaker, "expected monomorphic Prop " + ANCHOR)


if __name__ == "__main__":
    main()
