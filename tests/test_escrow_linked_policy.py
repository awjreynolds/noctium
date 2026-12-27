"""Exercise policy and artifact refusals using the retained linked-vault candidate."""

import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import runpy
import shutil
import tempfile


ROOT = Path(__file__).resolve().parents[1]
CHECKER = runpy.run_path(str(ROOT / "scripts/proofs/check-escrow-linked-policy.py"))
check = CHECKER["check"]


def reject(expected, action):
    try:
        action()
    except ValueError as error:
        if str(error) != expected:
            raise AssertionError(f"expected {expected}, received {error}") from error
    else:
        raise AssertionError(f"expected refusal {expected}")


def controls(candidate, pin, artifacts):
    result = check(candidate, pin, artifacts)
    assert (result["theoremRoots"], result["operation"]) == (17, "EscrowVault.release")
    assert result["independentPolicyReviewVerified"] is False and result["releaseApproved"] is False
    policy = json.loads(candidate.read_bytes())

    experiments = ROOT / "build/experiments"
    experiments.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="escrow-linked-policy-controls.", dir=experiments) as scratch:
        work = Path(scratch)
        trial = work / "candidate.json"
        trial.write_bytes(candidate.read_bytes() + b"\n")
        reject("candidate_pin_mismatch", lambda: check(trial, pin, artifacts))

        def reject_candidate(changed, expected):
            raw = json.dumps(changed, sort_keys=True).encode()
            trial.write_bytes(raw)
            # Bypass the outer candidate pin in this control to reach the bound input checks.
            reject(expected, lambda: check(trial, sha256(raw).hexdigest(), artifacts))

        crossed = deepcopy(policy)
        roots = crossed["evidence"]["roots"]
        roots[0]["declaration"], roots[-1]["declaration"] = roots[-1]["declaration"], roots[0]["declaration"]
        reject_candidate(crossed, "candidate_evidence_mismatch")

        missing_observer = deepcopy(policy)
        del missing_observer["scope"]["observers"]["committedPair"]
        reject_candidate(missing_observer, "candidate_scope_mismatch")
        changed_scope = deepcopy(policy)
        changed_scope["scope"]["observers"]["committedPair"]["scope"] = "all host messages, including failed calls"
        reject_candidate(changed_scope, "candidate_scope_mismatch")

        reject_candidate(policy | {"releaseApproved": 0}, "candidate_approval_mismatch")
        substituted_source = deepcopy(policy)
        name = "proofs/EligibilityEscrowLinkedPrivacy.lean"
        substituted_source["sourceSha256"][name] = "0" * 64
        reject_candidate(substituted_source, "candidate_source_mismatch:" + name)

        emitted = work / "artifacts"
        shutil.copytree(artifacts, emitted)
        manifest = emitted / "noctium.json"
        original = manifest.read_bytes()
        metadata = json.loads(original)
        metadata["qualification"] = "different qualification"
        manifest.write_text(json.dumps(metadata))
        reject("candidate_manifest_mismatch", lambda: check(candidate, pin, emitted))
        manifest.write_bytes(original)

        registry = emitted / "EligibilityRegistry.authorize.zkir"
        vault = emitted / "EscrowVault.release.zkir"
        registry.write_bytes(vault.read_bytes())
        reject("circuit_manifest_digest_mismatch", lambda: check(candidate, pin, emitted))
        metadata = json.loads(original)
        entries = {row["nativeCircuitFile"]: row
                   for contract in metadata["contracts"] for row in contract["entrypoints"]}
        entries[registry.name]["nativeCircuitSha256"] = entries[vault.name]["nativeCircuitSha256"]
        manifest.write_text(json.dumps(metadata))
        reject("registry_artifact_mismatch", lambda: check(candidate, pin, emitted))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("candidate_sha256")
    parser.add_argument("artifacts", type=Path)
    args = parser.parse_args()
    controls(args.candidate, args.candidate_sha256, args.artifacts)
    print("Linked vault candidate matched the retained inputs. Nine substitutions rejected.")
