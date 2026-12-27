#!/usr/bin/env python3
"""Check PrivateClaim native VM preservation and fresh plan/call JSON certificates."""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import runpy
import tempfile

ROOT = Path(__file__).resolve().parents[2]
HELPERS = runpy.run_path(str(ROOT / "scripts/proofs/check-private-claim-lowering.py"))
require = HELPERS["require"]
run = HELPERS["run"]
lake_command_with_imports = HELPERS["lake_command_with_imports"]
run_with_imports = HELPERS["run_with_imports"]
quote_tree = HELPERS["quote_tree"]
strict_json_bytes = HELPERS["strict_json_bytes"]
exported_axioms = HELPERS["exported_axioms"]
NS = "Noctium.PrivateClaimNativeState"
PROOF_NAMES = ["actual_schema_order", "actual_effect_order", "groups_encoding", "execute_plan",
               "native_execution_sound", "source_native_preservation", "eligible_native_complete",
               "eligible_admitted_complete", "native_replay_rejected", "entries_frame", "native_frame",
               "invariant_preserved", "public_transcript_preserved", "decoded_execution_sound",
               "decoded_execution_complete"]


def certificate_source(plan: object, call: object, namespace: str) -> str:
    return f'''import proofs.PrivateClaimNativeState
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace {namespace}
open Noctium Noctium.PrivateClaimProofs Noctium.PrivateClaimLowering
open Noctium.Verification.NativeRelation Noctium.Verification.NativeState
open Noctium.PrivateClaimNativeState
def planJson : Lean.Json := {quote_tree(plan)}
def callJson : Lean.Json := {quote_tree(call)}
theorem planDecoded : Noctium.Verification.NativeStateJson.decode planJson =
    .ok symbolicPlan := by
  have check : (Noctium.Verification.NativeStateJson.decode planJson).toOption =
      some symbolicPlan := by decide +kernel
  cases h : Noctium.Verification.NativeStateJson.decode planJson with
  | error message => rw [h] at check; contradiction
  | ok value => rw [h] at check; exact congrArg Except.ok (Option.some.inj check)
theorem callDecoded : Noctium.Verification.NativeRelationJson.decode callJson =
    .ok callProgram := by
  have check : (Noctium.Verification.NativeRelationJson.decode callJson).toOption =
      some callProgram := by decide +kernel
  cases h : Noctium.Verification.NativeRelationJson.decode callJson with
  | error message => rw [h] at check; contradiction
  | ok value => rw [h] at check; exact congrArg Except.ok (Option.some.inj check)
theorem sound (ctx : EvalContext) (hash : Hash) (agreement : HashAgreement ctx hash)
    (input : Inputs) (sr sc presence : Scalar) (w : Assignment) (root campaign : Scalar)
    (entries : List (Scalar × _root_.Bool)) (publicGroups : List (List Scalar)) (after : Machine)
    (execution : DecodedExecution planJson callJson hash (callStreams input sr sc presence)
      w root campaign entries publicGroups after) :
    claimEntry.run ctx (inputEnvironment input.source) (state root.val campaign.val (sourceValues entries)) =
      .ok ([("nullifier", .native input.nullifier.val)],
        state input.root.val input.campaign.val (sourceValues (mark input.nullifier entries))) ∧
    after.stack = (initial input.root input.campaign (encodedEntries (mark input.nullifier entries))).stack :=
  {NS}.decoded_execution_sound planJson callJson planDecoded callDecoded
    ctx hash agreement input sr sc presence w root campaign entries publicGroups after execution
theorem complete (ctx : EvalContext) (hash : Hash) (agreement : HashAgreement ctx hash)
    (sourceInput : InputValues) (canonical : CanonicalInputs ctx sourceInput) (leaf node : Nat)
    (hashes : HashTrace ctx sourceInput leaf node) (entries : List (Scalar × _root_.Bool))
    (unused : (typedEntries (sourceValues entries)).lookup (.native sourceInput.nullifier) = none) :
    let input := Inputs.ofSource ctx sourceInput canonical agreement.modulus
    ∃ w after, DecodedExecution planJson callJson hash (callStreams input input.root input.campaign zero)
      w input.root input.campaign entries (groups (operations w)) after :=
  {NS}.decoded_execution_complete planJson callJson planDecoded callDecoded
    ctx hash agreement sourceInput canonical leaf node hashes entries unused
#print axioms planDecoded
#print axioms callDecoded
#print axioms sound
#print axioms complete
end {namespace}
'''


def join_impact_emissions(ledger_plan: bytes, ledger_call: bytes,
                          combined_plan: bytes, combined_call: bytes) -> tuple[dict, dict]:
    """Join the checked ledger-only artifacts to the fresh combined certificate inputs."""
    if ledger_call != combined_call:
        raise ValueError("PrivateClaim call bytes differ between emissions")
    ledger = strict_json_bytes(ledger_plan)
    combined = strict_json_bytes(combined_plan)
    call = strict_json_bytes(combined_call)
    if not isinstance(call, dict):
        raise ValueError("expected PrivateClaim call object")
    for plan in (ledger, combined):
        if not isinstance(plan, dict) or not isinstance(plan.get("circuit"), dict):
            raise ValueError("expected PrivateClaim circuit metadata")
    if "file" in ledger["circuit"] or combined["circuit"].get("file") != "claimRelation.zkir":
        raise ValueError("unexpected PrivateClaim standalone circuit file")
    projected = {**combined, "circuit": dict(combined["circuit"])}
    del projected["circuit"]["file"]
    # Direct Python equality would equate false with 0 and true with 1.
    if json.dumps(projected, sort_keys=True) != json.dumps(ledger, sort_keys=True):
        raise ValueError("PrivateClaim plan differs beyond the standalone circuit file")
    return combined, call


def check_impact_lowering(imports: Path, environment: dict[str, str],
                          ledger: Path) -> tuple[dict, bytes, bytes]:
    """Check the ledger-only compiler path separately from the combined certificate."""
    source = "proofs/PrivateClaimImpactLowering.lean"
    flags = ["lean", "-D", "Elab.async=false", "-D", "warningAsError=true"]
    run_with_imports(imports, [*flags, "-o", str(imports / Path(source).with_suffix(".olean")),
                               source], environment)
    run([str(ROOT / ".lake/build/bin/noctium"), "compile", "examples/PrivateClaim.lean",
         "--target", "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json",
         "--emit", "ledger", "--output", str(ledger)])
    checked = run_with_imports(imports, [*flags, "--run", "scripts/proofs/PrivateClaimImpactLowering.lean",
                                         str(ledger)], environment)
    artifacts = {path.name: path.read_bytes() for path in sorted(ledger.iterdir())}
    return {
        "ledgerSha256": {name: hashlib.sha256(data).hexdigest() for name, data in artifacts.items()},
        "check": checked.stdout.strip(),
        "exactImpactPlanAndBoundariesProved": True,
        "strictPlanDecodeSuccessRequired": True,
        "zkirEmissionSuccessRequired": True,
        "separateKernelReplay": False,
    }, artifacts["PrivateClaim.claim.impact.json"], artifacts["PrivateClaim.claim.zkir"]


def check_native_samples(raw: bytes, plan: bytes, call: bytes) -> bool:
    report = strict_json_bytes(raw)
    names = ("slot", "path", "key", "value", "read", "opcode-group", "alignment", "storage")
    flags = ("allGroupsActive", "partitionedOpcodeOrderPreserved", "exactSuccessor", "replayRejected",
             "wrongConfiguredRootRejected", "wrongConfiguredCampaignRejected", "presentFalseValueRejected",
             "unrelatedEntryPreserved", "initialStateUnchanged", "emptyCommunicationCommitmentChecked")
    if not (isinstance(report, dict) and report.get("status", "passed") == "passed"
            and report.get("nativeVersion") == "4.0.0-rc.2"
            and report.get("planSha256") == hashlib.sha256(plan).hexdigest()
            and report.get("callSha256") == hashlib.sha256(call).hexdigest()
            and report.get("opcodeGroups") == 21 and report.get("activity") == [None] * 21
            and all(report.get(key) is True for key in flags)):
        raise ValueError("invalid native claim samples or artifact identity")
    mutations = report.get("mutations")
    if not (isinstance(mutations, list) and len(mutations) == len(names)
            and all(isinstance(row, dict) and row.get("id") == name and row.get("nativeRelationRejected") is True
                    for row, name in zip(mutations, names))):
        raise ValueError("missing native claim mutation rejections")
    return True


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=ROOT / ".noctium/audits/private-claim-state")
    parser.add_argument("--native-checker", action="store_true")
    args = parser.parse_args()
    output = args.output_dir.resolve()
    output.mkdir(parents=True, exist_ok=True)
    run(["lake", "build", "noctium", "Noctium", "Noctium.Frontend",
         "Noctium.Verification.NativeRelationJson", "Noctium.Verification.NativeStateJson",
         "Noctium.Verification"])
    run(["lake", "env", "lean", "tests/NativeState.lean"])
    with tempfile.TemporaryDirectory(prefix="noctium-claim-state-") as directory:
        scratch = Path(directory)
        imports = scratch / "imports"
        for child in ["examples", "proofs"]:
            (imports / child).mkdir(parents=True)
        environment = dict(os.environ, LEAN_PATH=str(imports))
        for source in ["examples/PrivateClaim.lean", "proofs/PrivateClaim.lean", "proofs/PrivateClaimVerification.lean",
                       "proofs/PrivateClaimLowering.lean", "proofs/PrivateClaimNativeState.lean"]:
            built = run_with_imports(imports, ["lean", "-D", "Elab.async=false", "-o",
                                               str(imports / Path(source).with_suffix(".olean")), source], environment)
            if source.endswith("PrivateClaimNativeState.lean"):
                (output / "direct-axioms.txt").write_text(built.stdout)
        impact, ledger_plan, ledger_call = check_impact_lowering(imports, environment, scratch / "ledger")
        flags = ["lean", "-D", "Elab.async=false", "-D", "warningAsError=true"]
        for name in ("PrivateClaimHistory", "PrivateClaimNativeHistory"):
            run_with_imports(imports, [*flags, "-o", str(imports / f"proofs/{name}.olean"),
                                       f"proofs/{name}.lean"], environment)
        history = run_with_imports(imports, [*flags, "--run", "scripts/proofs/PrivateClaimNativeHistory.lean",
                                             str(scratch / "ledger")], environment)
        emitted = output / "emitted"
        run([str(ROOT / ".lake/build/bin/noctium"), "compile", "examples/PrivateClaim.lean",
             "--target", "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json", "--output", str(emitted)])
        plan_bytes = (emitted / "PrivateClaim.claim.impact.json").read_bytes()
        call_bytes = (emitted / "PrivateClaim.claim.zkir").read_bytes()
        plan, call = join_impact_emissions(ledger_plan, ledger_call, plan_bytes, call_bytes)
        impact["combinedCallBytesMatch"] = True
        impact["combinedPlanMatchesWithoutStandaloneFile"] = True
        require(len(plan["operations"]) == 21, "claim operation count")
        require(len(call["instructions"]) == 55, "claim instruction count")
        source_dir = scratch / "source"
        (source_dir / "proofs").mkdir(parents=True)

        def check_certificate(p: object, c: object, namespace: str, negative: str | None = None) -> str:
            contents = certificate_source(p, c, namespace)
            filename = namespace + ".lean"
            source = source_dir / "proofs" / filename
            source.write_text(contents)
            (output / filename).write_text(contents)
            result = run_with_imports(imports, ["lean", "-D", "Elab.async=false", "--root", str(source_dir),
                                                "-o", str(imports / "proofs" / Path(filename).with_suffix(".olean")),
                                                str(source)], environment, allow_failure=negative is not None)
            if negative:
                require(result.returncode, namespace)
                marker = "some " + ("symbolicPlan" if negative == "plan" else "callProgram") + " := by decide +kernel"
                proof_line = next(i for i, line in enumerate(contents.splitlines(), 1) if marker in line)
                require(f"{filename}:{proof_line}:" in result.stdout, result.stdout + result.stderr)
                require("decide" in result.stdout and "error:" in result.stdout, result.stdout)
                require("unknown module" not in result.stdout, "missing certificate module")
                require("unknown identifier" not in result.stdout, "unknown certificate identifier")
                require("theorems cannot use" not in result.stdout, "invalid certificate theorem")
                (output / (filename + ".rejection.txt")).write_text(result.stdout + result.stderr)
            return result.stdout

        positive = check_certificate(plan, call, "PrivateClaimStateCertificate")
        (output / "certificate-axioms.txt").write_text(positive)
        mutants = []
        for name, edit in [
            ("WrongSlot", lambda p: p["operations"][7].update(slot=1)),
            ("WrongPath", lambda p: p["operations"][17].update(pushPath=False)),
            ("WrongKey", lambda p: p["operations"][18]["expression"].update(name="campaign")),
            ("WrongValue", lambda p: p["operations"][19]["expression"]["yes"].update(value="0")),
            ("WrongRead", lambda p: p["operations"][8]["expression"].update(name="storedCampaign")),
            ("WrongAlignment", lambda p: p["operations"][16].update(alignment="field")),
            ("WrongStorage", lambda p: p["operations"][19].update(storage=False)),
            ("WrongReadOrder", lambda p: p["reads"].reverse()),
        ]:
            changed = copy.deepcopy(plan)
            edit(changed)
            check_certificate(changed, call, name + "StateCertificate", negative="plan")
            mutants.append(name)
        changed_call = copy.deepcopy(call)
        first_impact = next(i for i, op in enumerate(changed_call["instructions"]) if op["op"] == "impact")
        changed_call["instructions"][first_impact], changed_call["instructions"][first_impact + 1] = (
            changed_call["instructions"][first_impact + 1], changed_call["instructions"][first_impact])
        check_certificate(plan, changed_call, "WrongOpcodeGroupStateCertificate", negative="call")
        mutants.append("WrongOpcodeGroup")
        inactive = copy.deepcopy(call)
        next(op for op in inactive["instructions"] if op["op"] == "impact")["guard"] = "0x00"
        check_certificate(plan, inactive, "InactiveGroupStateCertificate", negative="call")
        mutants.append("InactiveGroup")
        roots = [f"{NS}.{name}" for name in PROOF_NAMES] + [
            "PrivateClaimStateCertificate." + name for name in ["planDecoded", "callDecoded", "sound", "complete"]]
        export = run_with_imports(imports, ["leanexport", "proofs.PrivateClaimStateCertificate", "--", *roots],
                                  environment)
        exported = output / "proof-closure.ndjson"
        exported.write_text(export.stdout)
        axioms = exported_axioms(exported)
        replay = run(["lake", "env", "leanchecker", "--from-export", str(exported)])
        (output / "kernel-replay.txt").write_text(replay.stdout + replay.stderr)
        samples_checked = False
        if args.native_checker:
            native = run(["node", "tests/private-claim-state-checker.mjs",
                          str(emitted / "PrivateClaim.claim.impact.json"), str(emitted / "PrivateClaim.claim.zkir")])
            samples_checked = check_native_samples(native.stdout.encode(), plan_bytes, call_bytes)
            (output / "native-checker.json").write_text(native.stdout)
        summary = {"status": "passed", "scope": "actual claim native state/public transcript preservation and decoded plan/call JSON trees",
                   "impactLowering": impact,
                   "decodedHistory": {"check": history.stdout.strip(), "persistentStackOnly": True,
                                      "ledgerFinalityProved": False},
                   "sourceSha256": hashlib.sha256((ROOT / "examples/PrivateClaim.lean").read_bytes()).hexdigest(),
                   "planSha256": hashlib.sha256(plan_bytes).hexdigest(), "callSha256": hashlib.sha256(call_bytes).hexdigest(),
                   "proofExportSha256": hashlib.sha256(exported.read_bytes()).hexdigest(), "axioms": axioms,
                   "kernelReplayed": True, "mutantsRejected": mutants,
                   "nativeSamplesChecked": samples_checked, "arbitrarySatisfyingWitnessAndTraceSoundness": True,
                   "eligibleSourceCompleteness": True, "nativeStatePreservationProved": True,
                   "resourceAdmission": "21 operations and map length + 1; actual ledger cost/size agreement remains explicit",
                   "byteParserCorrespondenceProved": False, "compilerBuildAuthenticated": False,
                   "compiledContractVerified": False, "retainedArtifacts": str(output)}
        (output / "summary.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
        print(json.dumps(summary, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
