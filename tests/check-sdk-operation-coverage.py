#!/usr/bin/env python3
"""Exercise the offline SDK coverage CLI against an actual replay directory."""
import copy
from itertools import permutations
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / "scripts/proofs/sdk-operation-coverage.py"
COVERAGE = runpy.run_path(str(CLI))
if not __debug__:
    raise RuntimeError("Run coverage checks with Python assertions enabled")
DIRECTORY = Path(sys.argv[1])
SCALAR = COVERAGE["OP"]
PAIR = "TypedWitness.PairWitness.claim"
ARGUMENTS = "TypedWitness.PairCallArguments.claim"
INSPECT = "ConstructorPreflight.inspect"
CONSTRUCTOR = "ConstructorPreflight.constructor"
CALLER = "TypedWitness.PairCaller.forward"
UNPROVED = [f"TypedWitness.{name}.constructor" for name in
            ("ScalarWitness", "PairWitness", "PairCallArguments", "PairCaller")]
REPORTS = {SCALAR: "", PAIR: "pair-witness", ARGUMENTS: "pair-arguments",
           INSPECT: "constructor-inspect", CALLER: "pair-caller", CONSTRUCTOR: "initializer"}
SDK_TEST = ROOT / "sdk/typescript/test"
sys.path.insert(0, str(SDK_TEST))
try:
    import scalar_review
    import synthetic_run
    REPLAY = runpy.run_path(str(SDK_TEST / "check-scalar-profile.py"))
finally:
    sys.path.pop(0)


def run(directory, code, policy="sdk-development-v1", output="json", inventory=None):
    result = subprocess.run([sys.executable, "-B", str(CLI), str(directory), "--policy", policy,
                             "--format", output] + ([] if inventory is None else ["--inventory", str(inventory)]),
                            capture_output=True, text=True)
    if result.returncode != code:
        raise AssertionError((policy, output, result.returncode, result.stderr))
    return result


def check_supporting_trace(trace, checker, retained, markdown):
    digest = COVERAGE["SDK"]["digest"]
    assert trace["sourceSha256"] == digest((ROOT / trace["source"]).read_bytes())
    retained = (ROOT / retained).read_bytes()
    assert trace["reportSha256"] == digest(retained)
    assert trace["evidence"] and trace["evidence"] == json.loads(retained)["evidence"]
    assert trace["modelSha256"] == checker["MODEL"]
    assert trace["proofExportSha256"] == checker["PROOFS"]
    for key in ("sourceSha256", "reportSha256", "modelSha256", "proofExportSha256"):
        assert trace[key] in markdown
    for item in trace["evidence"]:
        assert item["declaration"] in markdown and item["proposition"] in markdown


def check_framed_trace(trace, checker, retained, markdown):
    digest = COVERAGE["SDK"]["digest"]
    assert trace["supportSha256"] == checker["SUPPORT"]
    for path, pin in trace["supportSha256"].items():
        assert pin == digest((ROOT / path).read_bytes())
        assert path in markdown and pin in markdown
    frame = (ROOT / trace["frameSource"]).read_bytes()
    assert trace["frameSourceSha256"] == digest(frame)
    assert trace["frameSourceSha256"] in markdown
    check_supporting_trace(trace, checker, retained, markdown)


def check_reports():
    development = run(DIRECTORY, 0)
    strict = run(DIRECTORY, 1, "sdk-strict-v1")
    human = run(DIRECTORY, 1, "sdk-strict-v1", "markdown")
    assert not development.stderr and development.stdout == strict.stdout
    assert strict.stderr == human.stderr
    assert run(DIRECTORY, 0, output="markdown").stdout == human.stdout
    data = json.loads(development.stdout)
    assert data["releaseApproved"] is False
    assert data["schemaVersion"] == 2
    assert data["reports"].keys() == REPORTS.keys()
    reports = {}
    for operation, prefix in REPORTS.items():
        assert set(data["reports"][operation]) == {"evidence", "sha256"}
        pin = data["reports"][operation]["sha256"]
        report = reports[operation] = data["reports"][operation]["evidence"]
        assert report["operation"] == operation
        assert report == json.loads((DIRECTORY / prefix / "proof-profile.json").read_bytes())
        assert pin == COVERAGE["VERIFY"]["PINS"][operation][0] and pin in human.stdout
        assert (DIRECTORY / prefix / "proof-profile.md").read_text() in human.stdout
        premises = [a for a in report["assumptions"] if a["kind"] == "premise"]
        if operation == ARGUMENTS:
            premise, = premises
            assert premise["identity"] == "Noctium.SDKPairArgumentsVerification.HeaderMatches"
            assert premise["status"] == "assumed" and premise["identity"] in human.stdout
            assert premise["usedBy"] == ["Noctium.SDKPairArgumentsVerification.soundness"]
        elif operation == CALLER:
            premise, = premises
            prefix = "Noctium.SDKPairCallerVerification."
            assert premise["identity"] == prefix + "HashAgrees" and premise["status"] == "assumed"
            assert premise["usedBy"] == [prefix + "completeness", prefix + "soundness"]
        else:
            assert not premises
        if operation in (CALLER, CONSTRUCTOR):
            prefix = "Noctium.SDK" + ("PairCaller" if operation == CALLER else "Initializer") + "Verification."
            for role, anchor in zip(report["roles"], ("Functional", "Privacy", "Soundness", "Completeness"), strict=True):
                assert role["proposition"] == role["obligationDeclaration"] == role["policyDeclaration"] == prefix + anchor
    rows = data["operations"]
    (trace, init_abi_trace, init_elab_trace, inspect_abi_trace, pair_trace, linked_trace, abi_trace, provider_trace,
     staged_trace, pending_lookup_trace, agreement_trace, source_trace, body_trace, host_trace, conformance, inspection,
     ctor_source, scalar_abi, witness_read, argument_read, caller_read,
     constructor_agreement, pair_source, caller_source, pair_registration, registration) = data["supportingTraces"]
    for related, scope, subjects, roots in (
        (constructor_agreement, "constructor-agreement", [CONSTRUCTOR, INSPECT], 2),
        (pair_source, "pair-source", [PAIR, ARGUMENTS], 4),
        (caller_source, "caller-source", [CALLER], 5),
        (pair_registration, "pair-registration", [PAIR, ARGUMENTS], 3),
    ):
        assert related["scope"] == scope and related["operations"] == subjects
        assert len(related["evidence"]) == roots
        assert related["reportSha256"] in human.stdout
        assert related["proofExportSha256"] in human.stdout
        assert all(item["declaration"] in human.stdout for item in related["evidence"])
    assert caller_read["operations"] == [CALLER] and caller_read["scope"] == "caller-conformance"
    assert [r["declaration"] for r in caller_read["evidence"]] == [
        "Noctium.SDKPairCallerConformance." + name for name in ("decode_iff", "refused", "agreement", "continuation")]
    section = human.stdout.split("## Caller conformance\n", 1)[1].split("\n## ", 1)[0]
    assert "HashAgrees" in section and "No foreign dispatch" in section
    check_framed_trace(caller_read, COVERAGE["CALLER_ABI"], "docs/development/sdk-caller-conformance.json", section)
    raw = (ROOT / "docs/development/sdk-caller-readback.json").read_bytes()
    assert caller_read["readbackSha256"] == COVERAGE["SDK"]["digest"](raw)
    assert caller_read["readbackSha256"] in section and "No release role is discharged." in section
    assert caller_read["readback"] == json.loads(raw) and caller_read["readback"]["operation"] == CALLER
    assert caller_read["readback"]["resultsSha256"] in section
    assert caller_read["readback"]["proofReportSha256"] == caller_read["reportSha256"]
    pair_reads = {PAIR: witness_read, ARGUMENTS: argument_read}
    for op, tag, title in ((PAIR, "witness", "Pair witness"), (ARGUMENTS, "arguments", "Pair arguments")):
        read = pair_reads[op]
        assert read["operations"] == [op] and read["scope"] == f"pair-{tag}-conformance"
        roots = ["agreement"] if op == PAIR else ["agreement", "refused", "tampered_header"]
        assert [e["declaration"] for e in read["evidence"]] == [
            f"Noctium.SDKPair{tag.title()}Conformance.{root}" for root in roots]
        section = human.stdout.split(f"## {title} conformance\n", 1)[1].split("\n## ", 1)[0]
        if op == ARGUMENTS:
            assert "caller must authenticate the ordered header" in section
        check_framed_trace(read, COVERAGE["PAIR_PROFILES"][tag],
                           f"docs/development/sdk-pair-{tag}-conformance.json", section)
        raw = (ROOT / f"docs/development/sdk-pair-{tag}-readback.json").read_bytes()
        assert read["readbackSha256"] == COVERAGE["SDK"]["digest"](raw)
        assert read["readbackSha256"] in section and "No release role is discharged." in section
        assert read["readback"] == json.loads(raw) and read["readback"]["operation"] == op
        assert read["readback"]["resultsSha256"] in section
        assert read["readback"]["proofReportSha256"] == read["reportSha256"]
    assert witness_read["readback"]["resultsSha256"] != argument_read["readback"]["resultsSha256"]
    assert scalar_abi["operations"] == [SCALAR] and scalar_abi["scope"] == "scalar-conformance"
    assert [r["declaration"] for r in scalar_abi["evidence"]] == [
        "Noctium.SDKScalarConformance." + name for name in
        ("callback_frame", "successor_readback", "agreement", "refused")]
    section = human.stdout.split("## Scalar conformance\n", 1)[1]
    check_framed_trace(scalar_abi, COVERAGE["SCALAR_CONFORMANCE"],
                       "docs/development/sdk-scalar-conformance.json", section)
    raw = (ROOT / "docs/development/sdk-scalar-readback.json").read_bytes()
    assert scalar_abi["readbackSha256"] == COVERAGE["SDK"]["digest"](raw)
    assert scalar_abi["readbackSha256"] in section and "No release role is discharged." in section
    assert scalar_abi["readback"] == json.loads(raw)
    assert scalar_abi["readback"]["resultsSha256"] in section
    assert scalar_abi["readback"]["proofReportSha256"] == scalar_abi["reportSha256"]
    assert ctor_source["operations"] == [CONSTRUCTOR, INSPECT]
    assert ctor_source["scope"] == "constructor-source"
    assert [r["declaration"] for r in ctor_source["evidence"]] == [
        "Noctium.SDKConstructorSource." + name for name in
        ("unreviewed", "exact_declaration", "execution", "initialization", "initialized_iff", "rejected_iff")]
    section = human.stdout.split("## Constructor source reconstruction\n", 1)[1]
    assert "Syntax parsing is trusted." in section
    assert "scripts/proofs/SDKConstructorSource.lean" in ctor_source["supportSha256"]
    check_framed_trace(ctor_source, COVERAGE["CTOR_SOURCE"], "docs/development/sdk-constructor-source.json", section)
    assert trace["operations"] == [CONSTRUCTOR, INSPECT]
    assert trace["scope"] == "decoded-operations"
    assert trace["source"] == "proofs/SDKInitializerInspection.lean"
    check_supporting_trace(trace, COVERAGE["TRACE"], "docs/development/sdk-initializer-inspection.json", human.stdout)
    assert len(trace["evidence"]) == 12
    assert [row["declaration"] for row in trace["evidence"][-7:]] == [
        "Noctium.SDKInitializerInspection.release_trace",
        "Noctium.SDKInitializerInspection.inspection_two_run",
        "Noctium.SDKInitializerInspection.spent_history",
        "Noctium.SDKInitializerInspection.first_permitted",
        "Noctium.SDKInitializerInspection.history_state",
        "Noctium.SDKInitializerInspection.history_release",
        "Noctium.SDKInitializerInspection.next_inspection",
    ]
    assert pair_trace.keys() == trace.keys() | {"frameSource", "frameSourceSha256", "supportSha256"}
    assert pair_trace["operations"] == [PAIR, ARGUMENTS]
    assert pair_trace["scope"] == "elaborated-pair-inputs"
    assert [item["declaration"] for item in pair_trace["evidence"]] == [
        "Noctium.SDKPairWitnessElaboration.run_iff",
        "Noctium.SDKPairArgumentsElaboration.run_iff",
        "Noctium.SDKPairArgumentsElaboration.rejection_iff",
        "Noctium.SDKPairArgumentsFrame.project_encoded",
        "Noctium.SDKPairArgumentsFrame.sibling_iff",
        "Noctium.SDKPairArgumentsFrame.frame_iff",
        "Noctium.SDKPairArgumentsFrame.crossed_header",
        "Noctium.SDKPairArgumentsFrame.crossed_source",
    ]
    assert pair_trace["source"] == "proofs/SDKPairArgumentsElaboration.lean"
    assert pair_trace["frameSource"] == "proofs/SDKPairArgumentsFrame.lean"
    check_framed_trace(pair_trace, COVERAGE["PAIR_TRACE"], "docs/development/sdk-pair-arguments-elaboration.json",
                       human.stdout)
    assert init_abi_trace.keys() == pair_trace.keys()
    assert init_abi_trace["operations"] == [CONSTRUCTOR]
    assert init_abi_trace["scope"] == "initializer-abi"
    assert init_abi_trace["source"] == "proofs/SDKInitializerABI.lean"
    assert init_abi_trace["frameSource"] == "tests/ConstructorPreflight.lean"
    assert [item["declaration"] for item in init_abi_trace["evidence"]] == [
        "Noctium.SDKInitializerABI.decode_iff",
        "Noctium.SDKInitializerABI.encode_roundtrip",
        "Noctium.SDKInitializerABI.initialize_iff",
        "Noctium.SDKInitializerABI.malformed_refused",
        "Noctium.SDKInitializerABI.encoded_source_and_slots",
    ]
    heading = "\n## Constructor ABI\n"
    assert human.stdout.count(heading) == 1
    init_abi_section = human.stdout.split(heading)[1].split("\n## ")[0]
    assert "No release role is discharged." in init_abi_section
    check_framed_trace(init_abi_trace, COVERAGE["INITIALIZER_ABI_TRACE"],
                       "docs/development/sdk-initializer-abi.json", init_abi_section)
    assert init_elab_trace["operations"] == [CONSTRUCTOR]
    assert init_elab_trace["scope"] == "initializer-elaboration"
    assert init_elab_trace["source"] == "proofs/SDKInitializerElaboration.lean"
    assert init_elab_trace["frameSource"] == "tests/ConstructorPreflight.lean"
    heading = "\n## Constructor argument elaboration\n"
    assert human.stdout.count(heading) == 1
    init_elab_section = human.stdout.split(heading)[1].split("\n## ")[0]
    assert "No release role is discharged." in init_elab_section
    check_framed_trace(init_elab_trace, COVERAGE["INITIALIZER_ELAB_TRACE"],
                       "docs/development/sdk-initializer-elaboration.json", init_elab_section)
    assert conformance["operations"] == [CONSTRUCTOR] and conformance["scope"] == "constructor-conformance"
    assert [r["declaration"] for r in conformance["evidence"]] == [
        "Noctium.SDKConstructorConformance." + name for name in
        ("projected_iff", "native_iff", "readback_slots", "agreement", "malformed_refused", "extra_refused")]
    heading = "\n## Constructor conformance\n"
    assert human.stdout.count(heading) == 1
    section = human.stdout.split(heading)[1].split("\n## ")[0]
    check_framed_trace(conformance, COVERAGE["CONFORMANCE"], "docs/development/sdk-constructor-conformance.json", section)
    raw = (ROOT / "docs/development/sdk-constructor-readback.json").read_bytes()
    assert conformance["readbackSha256"] == COVERAGE["SDK"]["digest"](raw)
    assert conformance["readbackSha256"] in section and "No release role is discharged." in section
    readback = conformance["readback"]
    assert readback == json.loads(raw) and readback["operation"] == CONSTRUCTOR
    assert readback["releaseCredit"] is False and readback["count"] == 65536
    assert readback["cellsSha256"] in section
    assert readback["proofReportSha256"] == conformance["reportSha256"]
    assert inspection["operations"] == [INSPECT] and inspection["scope"] == "inspect-conformance"
    assert [r["declaration"] for r in inspection["evidence"]] == [
        "Noctium.SDKInspectConformance." + name for name in
        ("successor_readback", "no_private_witnesses", "native_readback", "agreement", "refused")]
    heading = "\n## Inspection conformance\n"
    assert human.stdout.count(heading) == 1
    section = human.stdout.split(heading)[1].split("\n## ")[0]
    check_framed_trace(inspection, COVERAGE["INSPECT_CONFORMANCE"], "docs/development/sdk-inspect-conformance.json", section)
    raw = (ROOT / "docs/development/sdk-inspect-readback.json").read_bytes()
    assert inspection["readbackSha256"] == COVERAGE["SDK"]["digest"](raw)
    assert inspection["readbackSha256"] in section and "No release role is discharged." in section
    assert inspection["readback"] == json.loads(raw) and inspection["readback"]["operation"] == INSPECT
    assert inspection["readback"]["releaseCredit"] is False and inspection["readback"]["count"] == 65536
    assert inspection["readback"]["resultsSha256"] in section
    assert inspection["readback"]["proofReportSha256"] == inspection["reportSha256"]
    assert inspection["readback"]["constructorReadbackSha256"] == conformance["readbackSha256"]
    assert inspect_abi_trace.keys() == pair_trace.keys()
    assert inspect_abi_trace["operations"] == [INSPECT]
    assert inspect_abi_trace["scope"] == "inspect-abi"
    assert inspect_abi_trace["source"] == "proofs/SDKInspectABI.lean"
    assert inspect_abi_trace["frameSource"] == "tests/ConstructorPreflight.lean"
    assert [item["declaration"] for item in inspect_abi_trace["evidence"]] == [
        "Noctium.SDKConstructorInspectVerification.source_layout",
        *("Noctium.SDKInspectABI." + name for name in (
            "no_private_inputs", "public_iff", "private_iff", "state_iff", "result_iff",
            "encode_roundtrip", "malformed_refused", "agreement", "refused")),
    ]
    heading = "\n## Inspection ABI\n"
    assert human.stdout.count(heading) == 1
    inspect_section = human.stdout.split(heading)[1].split("\n## ")[0]
    assert "No release role is discharged." in inspect_section
    check_framed_trace(inspect_abi_trace, COVERAGE["INSPECT_ABI_TRACE"],
                       "docs/development/sdk-inspect-abi.json", inspect_section)
    assert linked_trace.keys() == pair_trace.keys()
    assert linked_trace["operations"] == [CALLER, ARGUMENTS]
    assert linked_trace["scope"] == "linked-pair-inputs"
    assert linked_trace["source"] == "proofs/SDKPairLinkedFrame.lean"
    assert linked_trace["frameSource"] == "proofs/SDKPairNativeJoin.lean"
    assert [item["declaration"] for item in linked_trace["evidence"]] == [
        "Noctium.SDKPairLinkedFrame.decoded_source",
        "Noctium.SDKPairLinkedFrame.projected_iff",
        "Noctium.SDKPairLinkedFrame.replaced_header_rejected",
    ]
    heading = "\n## Linked pair inputs\n"
    assert human.stdout.count(heading) == 1
    linked_section = human.stdout.split(heading)[1].split("\n## ")[0]
    assert "Decoded caller and callee inputs only. Offer authentication remains external." in linked_section
    check_framed_trace(linked_trace, COVERAGE["LINKED_TRACE"], "docs/development/sdk-pair-linked.json", linked_section)
    assert abi_trace.keys() == pair_trace.keys()
    assert abi_trace["operations"] == [PAIR, ARGUMENTS]
    assert abi_trace["scope"] == "pair-abi"
    assert abi_trace["source"] == "proofs/SDKPairABI.lean"
    assert abi_trace["frameSource"] == "proofs/SDKPairArgumentsFrame.lean"
    assert [item["declaration"] for item in abi_trace["evidence"]] == [
        "Noctium.SDKPairABI.pair_iff",
        "Noctium.SDKPairABI.pair_roundtrip",
        "Noctium.SDKPairABI.frame_iff",
        "Noctium.SDKPairABI.frame_roundtrip",
        "Noctium.SDKPairABI.frame_fields_iff",
        "Noctium.SDKPairABI.decoded_source",
    ]
    heading = "\n## Pair ABI\n"
    assert human.stdout.count(heading) == 1
    abi_section = human.stdout.split(heading)[1].split("\n## ")[0]
    assert "Projected codec fields only. Provider argument equality is checked separately." in abi_section
    check_framed_trace(abi_trace, COVERAGE["ABI_TRACE"], "docs/development/sdk-pair-abi.json", abi_section)
    assert provider_trace.keys() == pair_trace.keys()
    assert provider_trace["operations"] == [PAIR, ARGUMENTS]
    assert provider_trace["scope"] == "pair-provider"
    assert provider_trace["source"] == "proofs/SDKPairProvider.lean"
    assert provider_trace["frameSource"] == "proofs/SDKPairABI.lean"
    assert [item["declaration"] for item in provider_trace["evidence"]] == [
        "Noctium.SDKPairProvider.source_schedule",
        "Noctium.SDKPairProvider.erased_schedule",
        "Noctium.SDKPairProvider.source_observation",
        "Noctium.SDKPairProvider.erased_observation",
        "Noctium.SDKPairProvider.decoded_observation",
        "Noctium.SDKPairProvider.decoded_observers_iff",
        "Noctium.SDKPairPending.reply_roundtrip",
        "Noctium.SDKPairPending.rejected_iff",
        "Noctium.SDKPairPending.mismatch_rejected",
        "Noctium.SDKPairPending.malformed_rejected",
        "Noctium.SDKPairPending.rejected_prefix",
        "Noctium.SDKPairPending.provider_failure_terminal",
        "Noctium.SDKPairPending.value_ready",
        "Noctium.SDKPairPending.late_rejected",
        "Noctium.SDKPairPending.late_prefix",
        "Noctium.SDKPairPending.advance_observation",
        "Noctium.SDKPairPending.eventual_journal",
    ]
    heading = "\n## Pair provider\n"
    assert human.stdout.count(heading) == 1
    provider_section = human.stdout.split(heading)[1].split("\n## ")[0]
    assert "Provider arguments and invocation journal only. Durable commits remain external." in provider_section
    check_framed_trace(provider_trace, COVERAGE["PROVIDER_TRACE"],
                       "docs/development/sdk-pair-provider.json", provider_section)
    assert staged_trace.keys() == pair_trace.keys()
    assert staged_trace["operations"] == [SCALAR]
    assert staged_trace["scope"] == "scalar-staged-refusal"
    assert staged_trace["source"] == COVERAGE["STAGED_TRACE"]["SOURCE"]
    assert staged_trace["frameSource"] == COVERAGE["STAGED_TRACE"]["FRAME"]
    assert [item["declaration"] for item in staged_trace["evidence"]] == [
        "Noctium.SDKScalarStagedRefusal.lookup_failure",
        "Noctium.SDKScalarStagedRefusal.lookup_failure_before_handoff",
    ]
    staged_heading = "\n## Scalar staged refusal\n"
    assert human.stdout.count(staged_heading) == 1
    staged_section = human.stdout.split(staged_heading)[1].split("\n## ")[0]
    check_framed_trace(staged_trace, COVERAGE["STAGED_TRACE"],
                       "docs/development/sdk-scalar-staged-refusal.json", staged_section)
    assert pending_lookup_trace.keys() == staged_trace.keys()
    assert pending_lookup_trace["operations"] == [SCALAR]
    assert pending_lookup_trace["scope"] == "scalar-pending-lookup"
    assert pending_lookup_trace["source"] == "proofs/SDKScalarPendingLookup.lean"
    assert pending_lookup_trace["frameSource"] == "tests/WitnessSource.lean"
    assert [item["declaration"] for item in pending_lookup_trace["evidence"]] == [
        "Noctium.SDKScalarPendingLookup.first_lookup_after_two_cache_reads",
        "Noctium.SDKScalarPendingLookup.acknowledged_prefix",
        "Noctium.SDKScalarPendingLookup.interrupted_replay",
        "Noctium.SDKScalarPendingLookup.premature_completion_rejected",
        "Noctium.SDKScalarPendingLookup.interrupted_no_frame",
    ]
    heading = "\n## Scalar pending lookup\n"
    assert human.stdout.count(heading) == 1
    pending_section = human.stdout.split(heading)[1].split("\n## ")[0]
    assert ("Synchronous erased replay of a projected interrupted snapshot after two acknowledged "
            "cache replies and before the first lookup reply.") in pending_section
    assert "No release role is discharged." in pending_section
    check_framed_trace(pending_lookup_trace, COVERAGE["PENDING_LOOKUP_TRACE"],
                       "docs/development/sdk-scalar-pending-lookup.json", pending_section)
    assert agreement_trace.keys() == staged_trace.keys()
    assert agreement_trace["operations"] == [SCALAR]
    assert agreement_trace["scope"] == "scalar-compiler-agreement"
    assert agreement_trace["source"] == "proofs/SDKScalarCompilerAgreement.lean"
    assert agreement_trace["frameSource"] == "tests/WitnessSource.lean"
    assert [item["declaration"] for item in agreement_trace["evidence"]] == [
        "Noctium.SDKScalarCompilerAgreement.circuit_eq",
        "Noctium.SDKScalarCompilerAgreement.agrees_iff",
        "Noctium.SDKScalarCompilerAgreement.eligible",
        "Noctium.SDKScalarCompilerAgreement.admission",
        "Noctium.SDKScalarCompilerAgreement.checked_iff",
        "Noctium.SDKScalarCompilerAgreement.run_iff",
        "Noctium.SDKScalarCompilerAgreement.replay_iff",
    ]
    heading = "\n## Scalar compiler agreement\n"
    assert human.stdout.count(heading) == 1
    agreement_section = human.stdout.split(heading)[1].split("\n## ")[0]
    assert ("The admitted scalar circuit matches the quoted circuit apart from its name. "
            "Lean evaluation uses the quoted ledger effects. "
            "Replay equivalence assumes static checks, control agreement and pure typed replies. "
            "Artifact execution, host behavior and durable effects require replay. "
            "No release role is discharged.") in agreement_section
    check_framed_trace(agreement_trace, COVERAGE["AGREEMENT_TRACE"],
                       "docs/development/sdk-scalar-compiler-agreement.json", agreement_section)
    for trace, checker, title, module, names, assumption in (
        (source_trace, "SOURCE_TRACE", "Scalar source reconstruction", "SDKScalarSourceReconstruction",
         "exact_declaration execution success_iff refusal_iff crossed_entry", "parser and decoder are trusted"),
        (body_trace, "BODY_TRACE", "Scalar body", "SDKScalarBody",
         "exact_program exact_schedule success_iff refusal_iff", "fixed program"),
        (host_trace, "HOST_INPUTS_TRACE", "Scalar host inputs", "SDKScalarHostInputs",
         "encode_iff bigint_refused_iff seed_iff reply_iff ordered_iff project_iff decode_iff native_iff",
         "stable own fields"),
    ):
        scope = title.lower().replace(" ", "-")
        assert trace.keys() == staged_trace.keys() and trace["operations"] == [SCALAR]
        assert trace["scope"] == scope and trace["frameSource"] == "tests/WitnessSource.lean"
        assert trace["source"] == f"proofs/{module}.lean"
        assert [row["declaration"] for row in trace["evidence"]] == [
            f"Noctium.{module}.{name}" for name in names.split()]
        heading = f"\n## {title}\n"
        assert human.stdout.count(heading) == 1
        section = human.stdout.split(heading)[1].split("\n## ")[0]
        assert assumption in section and "No release role is discharged." in section
        check_framed_trace(trace, COVERAGE[checker], f"docs/development/sdk-{scope}.json", section)
    registry = json.loads((DIRECTORY / "sdk-registry.json").read_bytes())
    expected = [(src, op) for src in registry["sources"] for op in src["operations"]]
    unproved = [op["operation"] for _, op in expected if op["operation"] not in reports]
    assert len(rows) == len(expected) and unproved == UNPROVED
    diagnostics = []
    proofs = []
    for row, (source, op) in zip(rows, expected, strict=True):
        assert all(row[key] == value for key, value in op.items())
        name = row["operation"]
        assert human.stdout.count(f"## {name}\n") == 1
        section = human.stdout.split(f"## {name}\n")[1].split("\n#")[0]
        assert ("(#constructor-and-inspection-proof)" in section) == (name in (CONSTRUCTOR, INSPECT))
        assert ("(#pair-argument-elaboration)" in section) == (name in (PAIR, ARGUMENTS))
        assert ("(#linked-pair-inputs)" in section) == (name in (CALLER, ARGUMENTS))
        assert ("(#pair-abi)" in section) == (name in (PAIR, ARGUMENTS))
        assert ("(#inspection-abi)" in section) == (name == INSPECT)
        assert ("(#inspection-conformance)" in section) == (name == INSPECT)
        assert ("(#constructor-conformance)" in section) == (name == CONSTRUCTOR)
        assert ("(#constructor-abi)" in section) == (name == CONSTRUCTOR)
        assert ("(#pair-provider)" in section) == (name in (PAIR, ARGUMENTS))
        assert ("(#scalar-staged-refusal)" in section) == (name == SCALAR)
        assert ("(#scalar-pending-lookup)" in section) == (name == SCALAR)
        assert ("(#scalar-compiler-agreement)" in section) == (name == SCALAR)
        for scope in ("scalar-source-reconstruction", "scalar-body", "scalar-host-inputs"):
            assert (f"(#{scope})" in section) == (name == SCALAR)
        assert row["source"] == f"tests/{source['source']}.lean"
        assert row["sourceSha256"] == source["sourceSha256"]
        assert f"`{row['source']}` SHA-256 `{row['sourceSha256']}`." in section
        if op["kind"] == "constructor":
            embeddings = [item for item in source["operations"]
                          if item["kind"] == "entrypoint" and item["declaration"] == op["declaration"]]
            assert embeddings and op["schemaSha256"] in section
            paths = {item[key] for item in embeddings for key in ("plan", "binding")}
        else:
            paths = {op["zkir"], op["binding"], op["plan"]}
            paths.update(path for path in source["files"] if path.startswith(name + ".witness."))
        artifacts = {path: source["files"][path] for path in paths}
        artifacts["noctium.json"] = source["manifestSha256"]
        assert row["artifactSha256"] == artifacts, name
        assert all(f"- `{path}` SHA-256 `{digest}`" in section for path, digest in artifacts.items())
        assert [role["role"] for role in row["roles"]] == COVERAGE["FOUNDATION"]["ASSURANCE_ROLE_NAMES"]
        for role in row["roles"]:
            key = role["role"]
            if name in UNPROVED:
                assert role["status"] == "missing" and role["repairAction"] in section
                diagnostics.append((name, key, role["repairAction"]))
            elif key == "artifact-bytes":
                assert role["status"] == "fixture-identity" and "repairAction" not in role
                if name == CONSTRUCTOR:
                    evidence = role["evidence"]
                    assert evidence["scope"] == "fixed-entropy-uint16" and evidence["count"] == 65536
                    for field, filename in (("sampleReportSha256", "sdk-initializer-deployment.json"),
                                            ("corpusReportSha256", "sdk-deployment-corpus.json")):
                        raw = (ROOT / "docs/development" / filename).read_bytes()
                        assert evidence[field] == COVERAGE["SDK"]["digest"](raw) and evidence[field] in section
                    assert evidence["addressCorpusSha256"] == json.loads(raw)["addressCorpusSha256"]
                    assert evidence["addressCorpusSha256"] in section and "Fixed test entropy" in section
                else:
                    assert "evidence" not in role
            elif key == "deployed-identity" and "finality" in role:
                record = role["finality"]
                assert role["status"] == "fixture-identity" and role["scope"] == record["scope"]
                assert record["operation"] == name and record["artifactSha256"] == artifacts
                assert record["releaseCredit"] is False and "No release credit." in section
                assert f"evidence on {data['target']['name']}." in section
                assert record["genesis"] in section and record["registrySha256"] == data["registrySha256"]
                if name == SCALAR:
                    assert record["reportSha256"] in section and record["verifierKeySha256"] in section
                    assert set(record["receipts"]) == {"rust", "cpp", "swift", "android"}
                elif name in (PAIR, ARGUMENTS, CALLER):
                    assert record["reportSha256"] == COVERAGE["PAIR_FINALITY_PIN"]
                    assert record["reportSha256"] in section and record["verifierKeySha256"] in section
                    call_fields = ("deployments", "call", "callee", "result", "inclusionAudit")
                    assert ("composedCall" in record) == (name == CALLER)
                    if name == CALLER:
                        composed = record["composedCall"]
                        assert composed["reportSha256"] == COVERAGE["RECOVERY_PIN"]
                        assert composed["reportSha256"] in section
                        original = json.loads((ROOT / COVERAGE["RECOVERY_PATH"]).read_bytes())
                        assert composed == {"reportSha256": COVERAGE["RECOVERY_PIN"],
                                            **{field: original[field] for field in call_fields}}
                        callee, caller = composed["deployments"]
                        assert composed["call"]["contractAddress"] == caller["receipt"]["contractAddress"]
                        assert composed["callee"]["contractAddress"] == callee["receipt"]["contractAddress"]
                        assert composed["result"] == {"total": "14", "route": composed["callee"]["contractAddress"]}
                    for field, prefix in (("calleeRecovery", "RECOVERY"), ("calleeInterruption", "INTERRUPT")):
                        assert (field in record) == (name == ARGUMENTS)
                        if name == ARGUMENTS:
                            raw = (ROOT / COVERAGE[prefix + "_PATH"]).read_bytes()
                            pin = COVERAGE[prefix + "_PIN"]
                            assert pin == COVERAGE["SDK"]["digest"](raw) and pin in section
                            replay = json.loads(raw)
                            assert record[field] == {
                                "reportSha256": pin,
                                **{key: replay[key] for key in (*call_fields, "recovery")},
                            }
                    assert ("independentAudit" in record) == (name == PAIR)
                    assert ("fundedCall" in record) == (name == PAIR)
                    if name == PAIR:
                        funded = record["fundedCall"]
                        audit = record["independentAudit"]
                        raw = (ROOT / "docs/development/sdk-pair-witness-audit.json").read_bytes()
                        assert audit["reportSha256"] == COVERAGE["SDK"]["digest"](raw)
                        assert audit["reportSha256"] in section
                        assert audit["scope"] == "independentPublicLedgerReceiptAndProof"
                        assert audit["releaseCredit"] is False
                        assert audit["deployment"]["contractAddress"] != funded["deployment"]["contractAddress"]
                        for key in ("deployment", "call"):
                            assert audit[key] == json.loads(raw)["auditedPair"][key]
                        assert funded["reportSha256"] in section
                        assert funded["deployment"]["contractAddress"] == funded["receipt"]["contractAddress"]
                        assert funded["privateCommits"] == funded["recovery"]["broadcasts"] == 1
                    entry = record["deployment"]
                    assert entry["operation"] == name and entry["installedVerifierSha256"] == record["verifierKeySha256"]
                    assert entry["receipt"]["event"] == "Deploy"
                    assert entry["circuitSha256"] == artifacts[row["zkir"]]
                    assert entry["planSha256"] == artifacts[row["plan"]]
                    assert entry["compilerManifestSha256"] == artifacts["noctium.json"]
                else:
                    assert record["inspectVerifierSha256"] in section
                    assert record["seeds"] == ["0", "19", "65535"]
                    expected_files = ({"sdk-initializer-finality.json"} if name == CONSTRUCTOR else
                                      {"sdk-inspection-finality.json", "sdk-generated-inspection-finality.json"})
                    assert set(record["finalityReportSha256"]) == expected_files
                    for filename, pin in record["finalityReportSha256"].items():
                        assert pin in section and pin == COVERAGE["SDK"]["digest"]((ROOT / "docs/development" / filename).read_bytes())
            elif key == "elaboration":
                selected = {SCALAR: registration, CONSTRUCTOR: constructor_agreement, INSPECT: constructor_agreement,
                            PAIR: pair_registration, ARGUMENTS: pair_registration, CALLER: caller_source}[name]
                declaration = {SCALAR: "Noctium.SDKScalarRegistration.preservation",
                               PAIR: "Noctium.SDKPairRegistration.witness_preservation",
                               ARGUMENTS: "Noctium.SDKPairRegistration.arguments_preservation",
                               CALLER: "Noctium.SDKCallerSource.route_preserved",
                               CONSTRUCTOR: "Noctium.SDKConstructorElaborationAgreement.initializer_agreement",
                               INSPECT: "Noctium.SDKConstructorElaborationAgreement.inspect_agreement"}[name]
                expected = {"role": key, "status": "development-proof", "scope": selected["scope"],
                            "reportSha256": selected["reportSha256"], "proofDeclaration": declaration}
                if name in (SCALAR, PAIR, ARGUMENTS):
                    expected["replaySha256"] = selected["replaySha256"]
                assert role == expected and declaration in section
                proofs.append(declaration)
            elif name in pair_reads and key == "abi-witness":
                read = pair_reads[name]
                assert role == {"role": key, "status": "development-proof", "scope": read["scope"],
                                "proofDeclaration": read["evidence"][0]["declaration"],
                                "reportSha256": read["reportSha256"],
                                "readbackSha256": read["readbackSha256"]}
                proofs.append(role["proofDeclaration"])
            elif name == CALLER and key == "abi-witness":
                assert role == {"role": key, "status": "development-proof", "scope": "caller-conformance",
                                "proofDeclaration": "Noctium.SDKPairCallerConformance.agreement",
                                "reportSha256": caller_read["reportSha256"],
                                "readbackSha256": caller_read["readbackSha256"]}
                proofs.append(role["proofDeclaration"])
            elif name == SCALAR and key == "abi-witness":
                assert role == {"role": key, "status": "development-proof", "scope": "scalar-conformance",
                                "proofDeclaration": "Noctium.SDKScalarConformance.agreement",
                                "reportSha256": scalar_abi["reportSha256"],
                                "readbackSha256": scalar_abi["readbackSha256"]}
                proofs.append(role["proofDeclaration"])
            elif name == INSPECT and key == "abi-witness":
                assert role == {"role": key, "status": "development-proof", "scope": "inspect-conformance",
                                "proofDeclaration": "Noctium.SDKInspectConformance.agreement",
                                "reportSha256": inspection["reportSha256"],
                                "readbackSha256": inspection["readbackSha256"]}
                proofs.append(role["proofDeclaration"])
            elif name == CONSTRUCTOR and key == "abi-witness":
                assert role == {"role": key, "status": "development-proof", "scope": "constructor-conformance",
                                "proofDeclaration": "Noctium.SDKConstructorConformance.agreement",
                                "reportSha256": conformance["reportSha256"],
                                "readbackSha256": conformance["readbackSha256"]}
                proofs.append(role["proofDeclaration"])
            elif name in reports and key in ("source-policy", "privacy", "native-soundness", "native-completeness"):
                assert role["status"] == "development-proof"
                proof = next(item for item in reports[name]["roles"]
                             if item["role"] == ("functional" if key == "source-policy" else key))
                assert role["proofDeclaration"] == proof["proofDeclaration"]
                assert proof["proposition"] in human.stdout
                proofs.append(proof["proofDeclaration"])
            else:
                assert role["status"] == "missing" and role["repairAction"] in section
                diagnostics.append((name, key, role["repairAction"]))
    assert len(proofs) == len(set(proofs)) == 36
    for supporting in (init_abi_trace, init_elab_trace, inspect_abi_trace, pair_trace, linked_trace, abi_trace, provider_trace,
                       staged_trace, pending_lookup_trace, agreement_trace):
        assert set(proofs).isdisjoint(item["declaration"] for item in supporting["evidence"])
    reviews = data["reviews"]
    credited = all(reviews["runs"][run] == "signed" for run in ("hosts", "native"))
    open_roles = [(name, key) for name in UNPROVED for key in COVERAGE["FOUNDATION"]["ASSURANCE_ROLE_NAMES"]]
    known = [] if credited else [(SCALAR, "deployed-identity")]
    assert sorted((name, key) for name, key, _ in diagnostics) == sorted(open_roles + known)
    if reviews["parts"]["source"] != "signed":
        diagnostics.append((SCALAR, "review/source", "Review the program and its proofs, then sign the source part."))
    for review_run, state in reviews["runs"].items():
        path = scalar_review.RUNS[review_run]
        assert f"- run `{path}` {state}" in human.stdout
        if state not in {"signed", "paused"}:
            diagnostics.append((SCALAR, f"review/run/{review_run}", f"{state}: {path}"))
    gates = []
    for operation, report in reports.items():
        checked = {"source-functional", "source-privacy", "fixture-identity", "decoded-operation"}
        assert {g["name"] for g in report["gates"] if g["status"] == "checked"} == checked
        missing = [gate for gate in report["gates"] if gate["status"] == "missing"]
        assert [g["name"] for g in missing] == ["policy-review", "processor", "host", "deployment"]
        for gate in missing:
            gates.append((operation, "gate/" + gate["name"], gate["repairAction"]))
    assert len(gates) == 24
    assert strict.stderr.splitlines() == [
        f"sdk-strict-v1 {data['target']['name']} {name} {key}: {repair}"
        for name, key, repair in diagnostics + gates]
    return data


def check_pin(directory, filename, mutate):
    path = directory / filename
    original = path.read_bytes()
    try:
        value = json.loads(original)
        mutate(value)
        render = COVERAGE["SDK"]["encoded"] if filename == "sdk-registry.json" else (
            lambda record: COVERAGE["VERIFY"]["RENDER"]["render_json"](record).encode())
        assert render(json.loads(original)) == original
        path.write_bytes(render(value))
        result = run(directory, 2)
        assert not result.stdout and result.stderr.endswith(
            f": error: {filename} differs from reviewed evidence, repeat the source audit and review\n")
    finally:
        path.write_bytes(original)


def check_readback_refusals(directory):
    """Refuse each changed record in a complete set, then take the set away."""
    paths = [directory / Path(spec["RUNTIME"]).name for spec in COVERAGE["READBACKS"]]
    for path in paths:
        path.write_bytes((ROOT / "docs/development" / path.name).read_bytes())
    COVERAGE["check_readbacks"](directory)
    for path in paths:
        original = path.read_bytes()
        path.write_bytes(original + b" ")
        rejected = run(directory, 2, policy="sdk-strict-v1")
        assert not rejected.stdout and path.name in rejected.stderr
        assert "unexpected bytes" in rejected.stderr
        path.write_bytes(original)
    for path in paths:
        path.unlink()


def check_deployment_identity(data, directory):
    identity = COVERAGE["constructor_identity"]
    index = {row["operation"]: row for row in data["operations"]}
    identity(index, data["target"], directory)
    for op, key in ((CONSTRUCTOR, "schemaSha256"), (CONSTRUCTOR, "operation"), (INSPECT, "operation"),
                    (INSPECT, "zkir"), (CONSTRUCTOR, "artifactSha256"), (INSPECT, "artifactSha256")):
        crossed = copy.deepcopy(index)
        if key == "artifactSha256":
            path = index[INSPECT]["zkir"] if op == INSPECT else index[INSPECT]["plan"]
            crossed[op][key][path] = "0" * 64
        else:
            crossed[op][key] = "wrong"
        try:
            identity(crossed, data["target"], directory)
        except ValueError:
            continue
        raise AssertionError((op, key))
    check_readback_refusals(directory)
    for filename in ("sdk-initializer-deployment.json", "sdk-deployment-corpus.json"):
        path = directory / filename
        original = (ROOT / "docs/development" / filename).read_bytes()
        path.write_bytes(original)
        identity(index, data["target"], directory)
        path.write_bytes(original + b" ")
        rejected = run(directory, 2, policy="sdk-strict-v1")
        reason = "unexpected bytes" if "corpus" in filename else "differs from reviewed evidence"
        assert not rejected.stdout and filename in rejected.stderr and reason in rejected.stderr
        if "corpus" in filename:
            render = COVERAGE["CONFORMANCE"]["NAMED"]["render"]
            later = {**json.loads(original), "commit": "1" * 40}
            path.write_bytes(render(later))
            identity(index, data["target"], directory)
            path.write_bytes(render({**later, "corpusSha256": "0" * 64}))
            assert "another corpusSha256" in run(directory, 2, policy="sdk-strict-v1").stderr
        path.unlink()


def check_join(data):
    # Exercise the actual join separately from the outer file pins.
    rows = {row["operation"]: row for row in data["operations"]}
    assert rows[PAIR]["circuit"] == rows[ARGUMENTS]["circuit"]
    def change_observer(record, _operation):
        role = record["roles"][1]
        role["policyDeclaration"] = "Wrong.observer"
        render = COVERAGE["VERIFY"]["RENDER"]
        identity = render["_stable"](render["_role_identity"](role)).encode()
        role["provenance"]["roleIdentitySha256"] = COVERAGE["SDK"]["digest"](identity)

    mutations = [
        lambda r, op: op.update(index=1),
        lambda r, op: op.update(index=False),
        lambda r, op: op.update(index=0.0),
        lambda r, op: r.update(schemaVersion=True),
        lambda r, op: r["roles"][2].update(schemaVersion=True),
        lambda r, op: r["roles"][3].update(schemaVersion=1.0),
        lambda r, op: r["roles"][2].update(proposition="True"),
        lambda r, op: r["roles"][3].update(proofDeclaration=r["roles"][2]["proofDeclaration"]),
        change_observer,
        lambda r, op: r["roles"][2]["provenance"].update(
            roleIdentitySha256=r["roles"][3]["provenance"]["roleIdentitySha256"]),
        lambda r, op: r["roles"][2].update(provenance=r["roles"][3]["provenance"]),
        lambda r, op: r["roles"][2].update(provenance=r["roles"][0]["provenance"]),
        lambda r, op: op.update(kind="entrypoint" if op["kind"] == "constructor" else "constructor"),
        lambda r, op: op.update(source="proofs/SDKPairWitnessOperation.lean",
                                sourceSha256=COVERAGE["PAIR"]["source_snapshot"]()["proofs/SDKPairWitnessOperation.lean"]),
        lambda r, op: r["roles"].pop(),
        lambda r, op: r["roles"][1]["provenance"].update(artifactSha256={}),
        lambda r, op: r["roles"][-2]["provenance"].update(operation=SCALAR if op["operation"] == CALLER else CALLER),
        lambda r, op: r["roles"][-1]["provenance"].update(sourceSha256={}),
        lambda r, op: r["roles"][-1]["provenance"]["relatedEvidenceSha256"].update({"sdk-registry.json": "0" * 64}),
        lambda r, op: r["roles"][1].update(proofDeclaration="Wrong.privacy"),
    ]

    def reject(record, row):
        try:
            COVERAGE["join_proofs"](record, row)
        except ValueError:
            return
        raise AssertionError("accepted crossed SDK evidence")

    reports = {name: data["reports"][name]["evidence"] for name in REPORTS}
    for operation, report in reports.items():
        row = rows[operation]
        # Keep the report and its provenance unchanged. The displayed circuit
        # and artifact paths must still identify this exact operation.
        for field in ("index", "circuit", "binding", "plan", "zkir"):
            if operation == CONSTRUCTOR:
                reject(report, {**row, field: rows[INSPECT][field]})
            else:
                reject(report, {k: v for k, v in row.items() if k != field})
                for donor in rows.values():
                    if field in donor and donor[field] != row[field]:
                        reject(report, {**row, field: donor[field]})
        others = [name for name in REPORTS if name != operation]
        for other in others:
            reject(report, rows[other])
            reject(report, {**row, "operation": other})
            if row["declaration"] != rows[other]["declaration"]:
                reject(report, {**row, "declaration": rows[other]["declaration"]})
            reject(report, {**row, "artifactSha256": rows[other]["artifactSha256"]})
            for index, donor in enumerate(reports[other]["roles"]):
                changed = copy.deepcopy(report)
                changed["roles"][index] = donor
                reject(changed, row)
        for order in permutations(report["roles"]):
            if list(order) != report["roles"]:
                reject({**report, "roles": list(order)}, row)
        # Cross every operation and both export families, keeping role identities intact.
        for index, role in enumerate(report["roles"]):
            donors = [reports[name]["roles"][index] for name in others]
            donors.append(report["roles"][(index + 2) % 4])
            for donor in donors:
                for key in ("modelSha256", "proofExportSha256"):
                    changed = copy.deepcopy(report)
                    pin = donor["provenance"][key]
                    assert pin != role["provenance"][key]
                    changed["roles"][index]["provenance"][key] = pin
                    reject(changed, row)
        for mutate in mutations:
            record, op = copy.deepcopy((report, row))
            mutate(record, op)
            try:
                reject(record, op)
            except AssertionError as error:
                raise AssertionError((operation, mutate.__code__.co_firstlineno)) from error
    # The inspection plan embeds the initializer, and both rows use the same
    # source declaration. A proof for one operation never discharges the other.
    inspect, constructor = rows[INSPECT], rows[CONSTRUCTOR]
    assert inspect["declaration"] == constructor["declaration"] == "ConstructorPreflight"
    assert inspect["source"] == constructor["source"] == "tests/ConstructorPreflight.lean"
    assert constructor["artifactSha256"].items() < inspect["artifactSha256"].items()
    reject(reports[CONSTRUCTOR], {**constructor, "schemaSha256": "0" * 64})
    reject(reports[CONSTRUCTOR], {**constructor, "zkir": inspect["zkir"]})
    reject(reports[CONSTRUCTOR], inspect)
    reject(reports[INSPECT], constructor)
    reject(reports[INSPECT], {**inspect, "operation": CONSTRUCTOR})
    reject(reports[INSPECT], {**inspect, "artifactSha256": constructor["artifactSha256"]})
    for name in (SCALAR, PAIR, ARGUMENTS, CALLER):
        for operation, donor in ((name, INSPECT), (INSPECT, name)):
            reject(reports[operation], {**rows[operation], "source": rows[donor]["source"],
                                        "sourceSha256": rows[donor]["sourceSha256"]})
    report = reports[ARGUMENTS]
    other_assumptions = [a for a in report["assumptions"] if a["kind"] != "premise"]
    premise, = [a for a in report["assumptions"] if a["kind"] == "premise"]
    reject({**report, "assumptions": other_assumptions}, rows[ARGUMENTS])
    for change in ({"status": "checked"}, {"identity": "Noctium.SDKPairWitnessVerification.HeaderMatches"},
                   {"usedBy": ["Noctium.SDKPairArgumentsVerification.completeness"]}):
        reject({**report, "assumptions": [*other_assumptions, {**premise, **change}]}, rows[ARGUMENTS])
    caller = reports[CALLER]
    other = [a for a in caller["assumptions"] if a["kind"] != "premise"]
    required, = [a for a in caller["assumptions"] if a["kind"] == "premise"]
    reject({**caller, "assumptions": other}, rows[CALLER])
    for change in ({"status": "checked"}, {"identity": premise["identity"]},
                   {"usedBy": required["usedBy"][:1]}, {"usedBy": required["usedBy"][1:]}):
        reject({**caller, "assumptions": [*other, {**required, **change}]}, rows[CALLER])
    for name in (SCALAR, PAIR, INSPECT, CONSTRUCTOR):
        extra = {**premise, "usedBy": [reports[name]["roles"][2]["proofDeclaration"]]}
        reject({**reports[name], "assumptions": [*reports[name]["assumptions"], extra]}, rows[name])


def check_replay_binding(data):
    # Check the actual approved subject even when a caller keeps the old pin
    # after substituting one role's proof, operation or artifact in memory.
    registry = (DIRECTORY / "sdk-registry.json").read_bytes()
    report = data["reports"][SCALAR]["evidence"]
    subject = scalar_review.source_subject(report, REPLAY["REPORT_PIN"], REPLAY["OPERATION_SHA256"], registry)
    claim = next(row for row in data["operations"] if row["operation"] == SCALAR)
    assert type(subject["entrypointIndex"]) is int and subject["entrypointIndex"] == claim["index"]
    paths = ("noctium.json", SCALAR + ".zkir", SCALAR + ".witness.json", SCALAR + ".witness.control.json")
    stale = 0
    with synthetic_run.signed_parts({**synthetic_run.SOURCE_PART, **subject}):
        assert REPLAY["reviewed_policy"](report, registry) == scalar_review.PINS["source"]
        for index in range(len(report["roles"])):
            for key in ("proofExportSha256", "operation", *paths):
                changed = copy.deepcopy(report)
                provenance = changed["roles"][index]["provenance"]
                if key == "operation":
                    provenance[key] = "TypedWitness.PairWitness.claim"
                elif key == "proofExportSha256":
                    provenance[key] = "0" * 64
                else:
                    assert key in provenance["artifactSha256"]
                    provenance["artifactSha256"][key] = "0" * 64
                try:
                    REPLAY["reviewed_policy"](changed, registry)
                except ValueError as error:
                    assert "does not cover" in str(error), error
                    stale += 1
                else:
                    raise AssertionError(f"accepted stale {key} on {report['roles'][index]['role']}")
    return stale


def check_trace_rejections(data):
    rows = {row["operation"]: row for row in data["operations"]}
    def reject(verify, index, root, reason=None):
        try:
            verify(index, root)
        except ValueError as error:
            assert reason is None or reason in str(error), error
            return
        raise AssertionError(f"{verify.__name__} accepted mismatched trace")

    registry = json.loads((DIRECTORY / "sdk-registry.json").read_bytes())

    def deployments(index, root):
        return COVERAGE["retained_pair_identities"](index, data["target"], registry, root)

    retained = deployments(rows, ROOT)
    for op in (PAIR, ARGUMENTS, CALLER):
        expected, = (role for role in rows[op]["roles"] if role["role"] == "deployed-identity")
        assert retained[op] == expected["finality"]
        for path in rows[op]["artifactSha256"]:
            crossed = copy.deepcopy(rows)
            crossed[op]["artifactSha256"][path] = "0" * 64
            reject(deployments, crossed, ROOT)
    assert retained[CALLER]["deployment"]["state"]["route"] == (
        retained[ARGUMENTS]["deployment"]["receipt"]["contractAddress"])
    with tempfile.TemporaryDirectory(dir=ROOT / "build/experiments") as work:
        root = Path(work)
        path = Path("docs/development/sdk-pair-finality.json")
        (root / path).parent.mkdir(parents=True)
        recovery = Path(COVERAGE["RECOVERY_PATH"])
        interruption = Path(COVERAGE["INTERRUPT_PATH"])
        audit = Path(COVERAGE["PAIR_AUDIT_PATH"])
        for evidence in (path, recovery, interruption, audit, Path(COVERAGE["PAIR_FUNDED"]["RETAINED"])):
            shutil.copyfile(ROOT / evidence, root / evidence)
        assert deployments(rows, root) == retained
        audit_raw = (root / audit).read_bytes()
        (root / audit).write_bytes(audit_raw + b" ")
        reject(deployments, rows, root, "differs from reviewed evidence")
        (root / audit).unlink()
        reject(deployments, rows, root, "expected a regular file")
        wrong = json.loads(audit_raw)
        wrong["auditedPair"]["call"]["transactionId"] = "f" * 64
        encoded = json.dumps(wrong).encode()
        (root / audit).write_bytes(encoded)
        with patch.dict(COVERAGE["retained_pair_identities"].__globals__,
                        PAIR_AUDIT_PIN=COVERAGE["SDK"]["digest"](encoded)):
            reject(deployments, rows, root, "independent PairWitness audit differs")
        (root / audit).write_bytes(audit_raw)
        raw = (root / interruption).read_bytes()
        (root / interruption).write_bytes(raw + b" ")
        reject(deployments, rows, root, "differs from reviewed evidence")
        (root / interruption).unlink()
        reject(deployments, rows, root, "expected a regular file")
        baseline = json.loads(raw)
        previous = json.loads((root / recovery).read_bytes())

        def reject_repinned(evidence, pin, report, reason):
            encoded = json.dumps(report).encode()
            (root / evidence).write_bytes(encoded)
            coverage_globals = COVERAGE["retained_pair_identities"].__globals__
            with patch.dict(coverage_globals, {pin: COVERAGE["SDK"]["digest"](encoded)}):
                reject(deployments, rows, root, reason)
            shutil.copyfile(ROOT / evidence, root / evidence)

        def confirmed(report):
            included = {key: value for key, value in report.items() if key not in ("inclusionAudit", "recovery")}
            audit = COVERAGE["PAIR_FINALITY"]["inclusion_audit"](COVERAGE["SDK"]["encoded"](included))
            return {**report, "inclusionAudit": audit}

        reader = "the separate reader did not confirm this composed call"
        reject_repinned(interruption, "INTERRUPT_PIN", {**baseline, "recovery": previous["recovery"]},
                        "wrong pair recovery summary")
        mixed = copy.deepcopy(baseline)
        mixed["call"]["transactionId"] = previous["deployments"][0]["receipt"]["transactionId"]
        reject_repinned(interruption, "INTERRUPT_PIN", mixed, reader)
        reject_repinned(interruption, "INTERRUPT_PIN", confirmed(mixed), "reused pair recovery receipt identity")
        mixed = copy.deepcopy(baseline)
        mixed["deployments"][0]["receipt"]["intentId"] = previous["call"]["intentId"]
        reject_repinned(interruption, "INTERRUPT_PIN", confirmed(mixed), "reused pair recovery receipt identity")
        (root / recovery).write_bytes((ROOT / recovery).read_bytes() + b" ")
        reject(deployments, rows, root)
        (root / recovery).unlink()
        reject(deployments, rows, root)
        shutil.copyfile(ROOT / recovery, root / recovery)
        changed = copy.deepcopy(previous)
        changed["call"]["transactionId"] = "a" * 64
        reject_repinned(recovery, "RECOVERY_PIN", changed, reader)
        changed = {key: value for key, value in previous.items() if key != "inclusionAudit"}
        reject_repinned(recovery, "RECOVERY_PIN", changed, reader)
        changed = {**previous, "recovery": {**previous["recovery"], "privateCommits": 2}}
        reject_repinned(recovery, "RECOVERY_PIN", changed, "wrong pair recovery summary")
        assert deployments(rows, root) == retained
        report = json.loads((ROOT / path).read_bytes())
        report["deployments"][0]["receipt"]["transactionId"] = "a" * 64
        (root / path).write_text(json.dumps(report))
        reject(deployments, rows, root)
        (root / path).unlink()
        reject(deployments, rows, root)

    initializer = COVERAGE["initializer_trace"]
    for name in rows[CONSTRUCTOR]["artifactSha256"]:
        changed = copy.deepcopy(rows)
        changed[CONSTRUCTOR]["artifactSha256"][name] = "0" * 64
        reject(initializer, changed, ROOT)

    conformance = COVERAGE["constructor_conformance"]
    for op in (INSPECT, CONSTRUCTOR):
        for field in ("operation", "sourceSha256", "declaration"):
            reject(COVERAGE["constructor_source_trace"], {**rows, op: {**rows[op], field: "crossed"}}, ROOT)
            reject(conformance, {**rows, op: {**rows[op], field: "crossed"}}, ROOT)
        for path in rows[op]["artifactSha256"]:
            crossed = copy.deepcopy(rows)
            crossed[op]["artifactSha256"][path] = "0" * 64
            reject(conformance, crossed, ROOT)
    initializer_abi = COVERAGE["initializer_abi_trace"]
    initializer_elab = COVERAGE["initializer_elaboration_trace"]
    init = rows[CONSTRUCTOR]
    for field in ("sourceSha256", "operation", "schemaSha256"):
        reject(initializer_elab, {**rows, CONSTRUCTOR: {**init, field: "crossed"}}, ROOT)
        reject(initializer_abi, {**rows, CONSTRUCTOR: {**init, field: "crossed"}}, ROOT)
    changed = copy.deepcopy(rows)
    changed[CONSTRUCTOR]["artifactSha256"][COVERAGE["INITIALIZER_ABI_TRACE"]["PLAN"]] = "0" * 64
    reject(initializer_abi, changed, ROOT)
    reject(initializer_elab, changed, ROOT)

    from functools import partial
    verify_pairs = {}
    for op, other, tag in ((PAIR, ARGUMENTS, "witness"), (ARGUMENTS, PAIR, "arguments")):
        fn = partial(COVERAGE["pair_conformance"], tag=tag)
        fn.__name__ = "pair_" + tag
        verify_pairs[tag] = fn
        for field in ("sourceSha256", "operation", "binding", "circuit"):
            reject(fn, {**rows, op: {**rows[op], field: "crossed"}}, ROOT)
        reject(fn, {**rows, op: rows[other]}, ROOT)
        for path in rows[op]["artifactSha256"]:
            changed = copy.deepcopy(rows)
            changed[op]["artifactSha256"][path] = "0" * 64
            reject(fn, changed, ROOT)
    caller_abi = COVERAGE["caller_conformance"]
    for field in ("sourceSha256", "operation", "binding", "circuit"):
        reject(caller_abi, {**rows, CALLER: {**rows[CALLER], field: "crossed"}}, ROOT)
    for path in rows[CALLER]["artifactSha256"]:
        changed = copy.deepcopy(rows)
        changed[CALLER]["artifactSha256"][path] = "0" * 64
        reject(caller_abi, changed, ROOT)
    scalar_abi = COVERAGE["scalar_conformance"]
    for field in ("sourceSha256", "operation", "binding", "circuit"):
        reject(scalar_abi, {**rows, SCALAR: {**rows[SCALAR], field: "crossed"}}, ROOT)
    for path in rows[SCALAR]["artifactSha256"]:
        changed = copy.deepcopy(rows)
        changed[SCALAR]["artifactSha256"][path] = "0" * 64
        reject(scalar_abi, changed, ROOT)
    inspection = COVERAGE["inspection_conformance"]
    inspect_abi = COVERAGE["inspect_abi_trace"]
    for field in ("sourceSha256", "operation", "binding", "circuit"):
        reject(inspection, {**rows, INSPECT: {**rows[INSPECT], field: "crossed"}}, ROOT)
        reject(inspect_abi, {**rows, INSPECT: {**rows[INSPECT], field: "crossed"}}, ROOT)
    for path in rows[INSPECT]["artifactSha256"]:
        changed = copy.deepcopy(rows)
        changed[INSPECT]["artifactSha256"][path] = "0" * 64
        reject(inspect_abi, changed, ROOT)
        reject(inspection, changed, ROOT)

    pair_arguments = COVERAGE["pair_arguments_trace"]
    pair_abi = COVERAGE["pair_abi_trace"]
    pair_provider = COVERAGE["pair_provider_trace"]
    staged_refusal = COVERAGE["scalar_staged_refusal_trace"]
    pending_lookup = COVERAGE["scalar_pending_lookup_trace"]
    compiler_agreement = COVERAGE["scalar_compiler_agreement_trace"]
    pair, arguments = rows[PAIR], rows[ARGUMENTS]
    for verify in (pair_arguments, pair_abi, pair_provider):
        for field in ("operation", "binding", "plan", "zkir"):
            reject(verify, {**rows, PAIR: {**pair, field: arguments[field]}}, ROOT)
        for field in ("source", "sourceSha256"):
            reject(verify, {**rows, PAIR: {**pair, field: rows[INSPECT][field]}}, ROOT)
        changed = copy.deepcopy(rows)
        changed[PAIR]["artifactSha256"]["noctium.json"] = "0" * 64
        reject(verify, changed, ROOT)
        changed = {**rows, PAIR: {**pair, "circuit": rows[SCALAR]["circuit"]},
                   ARGUMENTS: {**arguments, "circuit": rows[SCALAR]["circuit"]}}
        reject(verify, changed, ROOT)

    scalar = rows[SCALAR]
    source = COVERAGE["scalar_source_trace"]
    body = COVERAGE["scalar_body_trace"]
    host_inputs = COVERAGE["scalar_host_inputs_trace"]
    for verify in (staged_refusal, pending_lookup, compiler_agreement, source, body, host_inputs):
        for field in ("operation", "declaration", "binding", "plan", "zkir", "circuit", "source", "sourceSha256"):
            reject(verify, {**rows, SCALAR: {**scalar, field: rows[INSPECT][field]}}, ROOT)
        for path in scalar["artifactSha256"]:
            changed = copy.deepcopy(rows)
            changed[SCALAR]["artifactSha256"][path] = "0" * 64
            reject(verify, changed, ROOT)

    linked_pair = COVERAGE["linked_pair_trace"]
    for operation, donor in ((CALLER, ARGUMENTS), (ARGUMENTS, CALLER)):
        for field in ("operation", "declaration", "binding", "plan", "zkir", "circuit"):
            changed = {**rows, operation: {**rows[operation], field: rows[donor][field]}}
            reject(linked_pair, changed, ROOT)
        for field in ("source", "sourceSha256"):
            changed = {**rows, operation: {**rows[operation], field: rows[INSPECT][field]}}
            reject(linked_pair, changed, ROOT)
    changed = copy.deepcopy(rows)
    changed[CALLER]["artifactSha256"]["noctium.json"] = "0" * 64
    reject(linked_pair, changed, ROOT)

    pair_checker = COVERAGE["PAIR_REGISTRATION"]
    for op in (PAIR, ARGUMENTS):
        for name in rows[op]["artifactSha256"]:
            changed = copy.deepcopy(rows)
            changed[op]["artifactSha256"][name] = "0" * 64
            reject(COVERAGE["pair_registration_trace"], changed, ROOT)

    checks = (
        (initializer, COVERAGE["TRACE"], ("SOURCE", "RETAINED")),
        (initializer_abi, COVERAGE["INITIALIZER_ABI_TRACE"], ("SOURCE", "FRAME", "RETAINED")),
        (initializer_elab, COVERAGE["INITIALIZER_ELAB_TRACE"], ("SOURCE", "FRAME", "RETAINED")),
        (inspect_abi, COVERAGE["INSPECT_ABI_TRACE"], ("SOURCE", "FRAME", "RETAINED")),
        (pair_arguments, COVERAGE["PAIR_TRACE"], ("SOURCE", "FRAME", "RETAINED")),
        (linked_pair, COVERAGE["LINKED_TRACE"], ("SOURCE", "FRAME", "RETAINED")),
        (pair_abi, COVERAGE["ABI_TRACE"], ("SOURCE", "FRAME", "RETAINED")),
        (pair_provider, COVERAGE["PROVIDER_TRACE"], ("SOURCE", "FRAME", "RETAINED")),
        (staged_refusal, COVERAGE["STAGED_TRACE"], ("SOURCE", "FRAME", "RETAINED")),
        (pending_lookup, COVERAGE["PENDING_LOOKUP_TRACE"], ("SOURCE", "FRAME", "RETAINED")),
        (compiler_agreement, COVERAGE["AGREEMENT_TRACE"], ("SOURCE", "FRAME", "RETAINED")),
        (source, COVERAGE["SOURCE_TRACE"], ("SOURCE", "FRAME", "RETAINED")),
        (body, COVERAGE["BODY_TRACE"], ("SOURCE", "FRAME", "RETAINED")),
        (host_inputs, COVERAGE["HOST_INPUTS_TRACE"], ("SOURCE", "FRAME", "RETAINED")),
        (conformance, COVERAGE["CONFORMANCE"], ("SOURCE", "FRAME", "RETAINED", "RUNTIME")),
        (inspection, COVERAGE["INSPECT_CONFORMANCE"], ("SOURCE", "FRAME", "RETAINED", "RUNTIME")),
        (COVERAGE["constructor_source_trace"], COVERAGE["CTOR_SOURCE"], ("SOURCE", "FRAME", "RETAINED")),
        (scalar_abi, COVERAGE["SCALAR_CONFORMANCE"], ("SOURCE", "FRAME", "RETAINED", "RUNTIME")),
        *((fn, COVERAGE["PAIR_PROFILES"][tag], ("SOURCE", "FRAME", "RETAINED", "RUNTIME"))
          for tag, fn in verify_pairs.items()),
        (caller_abi, COVERAGE["CALLER_ABI"], ("SOURCE", "FRAME", "RETAINED", "RUNTIME")),
        *((lambda rows, root, scope=scope: COVERAGE["source_agreement"](rows, root, scope),
           checker, ("SOURCE", "FRAME", "RETAINED"))
          for scope, checker in COVERAGE["SOURCE_PROFILES"].items()),
        (COVERAGE["pair_registration_trace"],
         pair_checker,
         ("SOURCE", "FRAME", "RETAINED", "REPLAY_RECEIPT")),
    )
    # The registration checker independently varies the last trace and its receipt.
    assert data["supportingTraces"][-1]["scope"] == "scalar-registration"
    for (verify, checker, files), trace in zip(checks, data["supportingTraces"][:-1], strict=True):
        with tempfile.TemporaryDirectory(dir=ROOT / "build/experiments") as work:
            root = Path(work)
            inputs = [checker[key] for key in files] + list(checker.get("SUPPORT", {}))
            if verify is conformance:
                inputs.append("docs/development/sdk-deployment-corpus.json")
            if verify in (staged_refusal, pending_lookup, compiler_agreement, source, body, host_inputs):
                inputs.append(COVERAGE["REGISTRATION"]["REPLAY_RECEIPT"])
            for path in inputs:
                (root / path).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / path, root / path)
            assert verify(rows, root) == trace
            for name in inputs:
                path = root / name
                raw = path.read_bytes()
                path.write_bytes(raw + b" ")
                reject(verify, rows, root)
                path.unlink()
                reject(verify, rows, root)
                path.write_bytes(raw)


def check_inventory(inventory):
    ordinary = run(DIRECTORY, 0)
    matched = run(DIRECTORY, 0, inventory=inventory)
    assert ordinary.stdout == matched.stdout and not matched.stderr
    with tempfile.TemporaryDirectory(dir=ROOT / "build/experiments") as work:
        candidate = Path(work)
        for name in ("first", "ctor"):
            shutil.copytree(inventory / name, candidate / name)
        shutil.copyfile(inventory / "lean-registry.json", candidate / "lean-registry.json")
        # A valid sidecar must not conceal later changes to the compiled files.
        shutil.copyfile(DIRECTORY / "sdk-registry.json", candidate / "sdk-registry.json")
        assert run(DIRECTORY, 0, inventory=candidate).stdout == ordinary.stdout
        for filename in (
            "ctor/ConstructorPreflight.inspect.impact.json",
            "ctor/bindings/typescript/ConstructorPreflight.inspect.ts",
            "first/TypedWitness.ScalarWitness.claim.zkir",
            "first/noctium.json",
            "lean-registry.json",
        ):
            path = candidate / filename
            original = path.read_bytes()
            path.write_bytes(b"{}" if filename == "lean-registry.json" else original + b" ")
            rejected = run(DIRECTORY, 2, inventory=candidate)
            assert not rejected.stdout and "Traceback" not in rejected.stderr
            path.write_bytes(original)
        (candidate / "ctor/ConstructorPreflight.inspect.impact.json").unlink()
        assert not run(DIRECTORY, 2, "sdk-strict-v1", inventory=candidate).stdout


if len(sys.argv) == 3:
    check_inventory(Path(sys.argv[2]))
# A missing development review must stop the actual coverage entrypoint.
with patch.dict(COVERAGE["review"].__globals__, POLICY_PIN="0" * 64):
    try:
        COVERAGE["review"](DIRECTORY)
    except ValueError as error:
        assert "sdk-policy-reviews.json differs from reviewed evidence" in str(error)
    else:
        raise AssertionError("SDK coverage skipped independent policy review")
data = check_reports()
check_trace_rejections(data)
check_join(data)
stale = check_replay_binding(data)
with tempfile.TemporaryDirectory(dir=ROOT / "build/experiments") as work:
    directory = Path(work)
    paths = ("proof-profile.json", "proof-profile.md")
    shutil.copyfile(DIRECTORY / "sdk-registry.json", directory / "sdk-registry.json")
    for prefix in REPORTS.values():
        (directory / prefix).mkdir(exist_ok=True)
        for name in paths:
            shutil.copyfile(DIRECTORY / prefix / name, directory / prefix / name)
    check_deployment_identity(data, directory)
    for change in (
        lambda r: r["sources"][0]["operations"].pop(),
        lambda r: r["sources"][0]["operations"].append(r["sources"][0]["operations"][1]),
        lambda r: r["sources"][0]["operations"][2].update(operation="TypedWitness.PairWitness.alias"),
        lambda r: r["sources"][0]["operations"][2].update(binding=r["sources"][0]["operations"][1]["binding"]),
        lambda r: r["sources"][1]["operations"].pop(0),
        lambda r: r["sources"][1]["operations"][0].update(kind="entrypoint"),
    ):
        check_pin(directory, "sdk-registry.json", change)
    for operation, prefix in REPORTS.items():
        filename = str(Path(prefix) / "proof-profile.json")
        for other in REPORTS:
            if other != operation:
                check_pin(directory, filename, lambda r: r.update(operation=other))
        check_pin(directory, filename, lambda r: r["roles"][1].update(proposition="True"))
        check_pin(directory, filename, lambda r: r["gates"].pop())
        check_pin(directory, filename, lambda r: r["roles"][3].update(schemaVersion=True))
        for name in paths:
            path = directory / prefix / name
            path.unlink()
            for policy in ("sdk-development-v1", "sdk-strict-v1"):
                missing = run(directory, 2, policy)
                assert not missing.stdout and str(path) in missing.stderr
            for other in REPORTS.values():
                if other != prefix:
                    shutil.copyfile(DIRECTORY / other / name, path)
                    crossed = run(directory, 2)
                    subject = str(Path(prefix) / name)
                    assert not crossed.stdout and crossed.stderr.endswith(
                        f": error: {subject} differs from reviewed evidence, repeat the source audit and review\n")
            shutil.copyfile(DIRECTORY / prefix / name, path)
print(f"SDK coverage checked six operations, 36 scoped proofs and 24 open gates. "
      f"Rejected crossed or missing reports and {stale} stale replay bindings.")
