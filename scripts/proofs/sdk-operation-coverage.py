#!/usr/bin/env python3
"""Review every operation in the pinned SDK fixture inventory offline."""
import argparse
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
TESTS = HERE.parents[1] / "sdk/typescript/test"
sys.path.insert(0, str(TESTS))
try:
    import replay_evidence
    import scalar_review
finally:
    sys.path.remove(str(TESTS))
PAIR = runpy.run_path(str(HERE / "check-sdk-pair.py"))
ARGUMENTS = runpy.run_path(str(HERE / "check-sdk-pair-arguments.py"))
INSPECT = runpy.run_path(str(HERE / "check-sdk-constructor-inspect.py"))
AGREEMENT_TRACE = runpy.run_path(str(HERE / "check-sdk-scalar-compiler-agreement.py"))
BODY_TRACE = runpy.run_path(str(HERE / "check-sdk-scalar-body.py"))
SOURCE_TRACE = BODY_TRACE["WRAPPER"]
HOST_INPUTS_TRACE = runpy.run_path(str(HERE / "check-sdk-scalar-host-inputs.py"))
STAGED_TRACE = runpy.run_path(str(HERE / "check-sdk-scalar-staged-refusal.py"))
REGISTRATION = runpy.run_path(str(HERE / "check-sdk-scalar-registration.py"))
PENDING_LOOKUP_TRACE = runpy.run_path(str(HERE / "check-sdk-scalar-pending-lookup.py"))
PROVIDER_TRACE = runpy.run_path(str(HERE / "check-sdk-pair-provider.py"))
ABI_TRACE = runpy.run_path(str(HERE / "check-sdk-pair-abi.py"))
LINKED_TRACE = runpy.run_path(str(HERE / "check-sdk-pair-linked.py"))
PAIR_TRACE = runpy.run_path(str(HERE / "check-sdk-pair-elaboration.py"))
TRACE = runpy.run_path(str(HERE / "check-sdk-initializer-inspection.py"))
INSPECT_ABI_TRACE = runpy.run_path(str(HERE / "check-sdk-inspect-abi.py"))
INITIALIZER_ELAB_TRACE = runpy.run_path(str(HERE / "check-sdk-initializer-elaboration.py"))
CONFORMANCE = runpy.run_path(str(HERE / "check-sdk-constructor-conformance.py"))
CTOR_SOURCE = runpy.run_path(str(HERE / "check-sdk-constructor-source.py"))
CTOR_SOURCE["FRAME"] = "tests/ConstructorPreflight.lean"
CTOR_SOURCE["SUPPORT"] = dict(CTOR_SOURCE["SUPPORT"])
CTOR_SOURCE["FRAME_SHA256"] = CTOR_SOURCE["SUPPORT"].pop(CTOR_SOURCE["FRAME"])
CALLER_ABI = runpy.run_path(str(HERE / "check-sdk-caller-readback.py"))
PAIR_ABI_REPLAY = runpy.run_path(str(HERE / "check-sdk-pair-readback.py"))
PAIR_PROFILES = PAIR_ABI_REPLAY["PROFILES"]
SCALAR_CONFORMANCE = runpy.run_path(str(HERE / "check-sdk-scalar-readback.py"))
INSPECT_CONFORMANCE = runpy.run_path(str(HERE / "check-sdk-inspect-readback.py"))
INITIALIZER_ABI_TRACE = runpy.run_path(str(HERE / "check-sdk-initializer-abi.py"))
DEDICATED = runpy.run_path(str(HERE / "check-sdk-dedicated.py"))
SCALAR = PAIR["SCALAR"]
SDK = SCALAR["SDK"]
VERIFY = runpy.run_path(str(HERE / "verify-proof-profile.py"))
GATES = runpy.run_path(str(HERE / "sdk-gate-records.py"))
FOUNDATION = runpy.run_path(str(HERE / "check-foundation-source-profile.py"))
require = SDK["require"]
OP = SCALAR["OP"]
PAIR_OP = PAIR["OP"]
ARGUMENT_OP = ARGUMENTS["OP"]
INSPECT_OP = INSPECT["OP"]
CALLER_OP, INIT_OP = DEDICATED["CALLER"], DEDICATED["INITIALIZER"]
INIT_SCHEMA = "9e6d0991b3f21e3b99a8a34d9740c73260e1b323e9ed84864f60cd798cc7c7ec"
# Independent of the generated registry. A shared circuit never selects a binding.
CIRCUITS = {
    OP: "TypedWitness.scalarRelation",
    PAIR_OP: "TypedWitness.pairRelation",
    ARGUMENT_OP: "TypedWitness.pairRelation",
    CALLER_OP: "TypedWitness.pairClaimInputs",
    INSPECT_OP: "constructorPreflightInputs",
}
CHECKERS = {**DEDICATED["CHECKERS"], INSPECT_OP: INSPECT, OP: SCALAR, PAIR_OP: PAIR, ARGUMENT_OP: ARGUMENTS}
REPORT_DIRS = {OP: "", PAIR_OP: "pair-witness", ARGUMENT_OP: "pair-arguments",
               INSPECT_OP: "constructor-inspect", CALLER_OP: "pair-caller", INIT_OP: "initializer"}
# The ScalarWitness checker measures its proof exports at replay time. Pin the
# two exports from the reviewed report here, separately from the model pins.
EXPORTS = {
    **{op: (spec["PROOFS"], spec["NATIVE_PROOFS"]) for op, spec in DEDICATED["CHECKERS"].items()},
    INSPECT_OP: (INSPECT["PROOFS"], INSPECT["NATIVE_PROOFS"]),
    OP: ("fb9c1c13c97115cf1f0b2d41896ec940064ecd132ddfc40d04f31de9deeafd3b",
         "673b02435660b4409d898fa4153ef3a7a0dd6bb16bbba605b5cd6a4f580d6e3e"),
    PAIR_OP: (PAIR["PROOFS"], PAIR["NATIVE_PROOFS"]),
    ARGUMENT_OP: (ARGUMENTS["PROOFS"], ARGUMENTS["NATIVE_PROOFS"]),
}

# Constructors have an embedded initialization schema, no standalone call circuit.
CONSTRUCTOR_REPAIRS = {
    "source-policy": "Register and replay an initialization policy for all admitted inputs.",
    "elaboration": "Prove preservation of constructor arguments, initial writes and refusals.",
    "native-soundness": "Relate accepted native initialization to the source initial state.",
    "native-completeness": "Show native initialization supports every admitted source initialization.",
    "privacy": "Define the initialization observer and prove its privacy obligation.",
    "abi-witness": "Prove constructor parameter and initial state encoding conformance.",
    "artifact-bytes": "Bind the embedded initializer to the exact deployment bytes.",
    "deployed-identity": "Authenticate the deployed initial state and finalized deployment receipt.",
}


def check_subject(operation, row):
    require(row["operation"] == operation, "crossed SDK operation")
    source = ("tests/ConstructorPreflight.lean" if operation in {INSPECT_OP, INIT_OP}
              else "tests/WitnessSource.lean")
    if operation == INIT_OP:
        require(row["kind"] == "constructor" and row["declaration"] == "ConstructorPreflight"
                and row.get("schemaSha256") == INIT_SCHEMA and "index" not in row
                and not {"circuit", "binding", "plan", "zkir"}.intersection(row),
                "wrong SDK initializer")
    else:
        suffix = {INSPECT_OP: ".inspect", CALLER_OP: ".forward"}.get(operation, ".claim")
        require(row["kind"] == "entrypoint" and operation == row["declaration"] + suffix
                and type(row.get("index")) is int and row["index"] == 0 and "schemaSha256" not in row,
                "wrong SDK entrypoint")
        paths = {"binding": f"bindings/typescript/{operation}.ts",
                 "plan": operation + ".impact.json", "zkir": operation + ".zkir"}
        require(row.get("circuit") == CIRCUITS[operation], f"{operation} wrong SDK circuit")
        for field, path in paths.items():
            require(row.get(field) == path and path in row["artifactSha256"],
                    f"{operation} wrong SDK {field} path")
    checker = CHECKERS[operation]
    sources = checker["source_snapshot"]()
    require(row["source"] == source and sources[row["source"]] == row["sourceSha256"],
            f"{operation} crossed SDK source")
    return sources


def join_proofs(record, row):
    """Never infer proof coverage from a circuit shared by two declarations."""
    operation = row["operation"]
    require(operation in CHECKERS and record["operation"] == operation, "wrong SDK proof subject")
    checker = CHECKERS[operation]
    sources = check_subject(operation, row)
    expected = []
    for prefix, proof_pin in zip(("", "NATIVE_"), EXPORTS[operation], strict=True):
        provenance = {"sourceSha256": sources, "modelSha256": checker[prefix + "MODEL"],
                      "proofExportSha256": proof_pin, "artifactSha256": row["artifactSha256"],
                      "relatedEvidenceSha256": {"sdk-registry.json": SDK["registry_pin"]}}
        expected.extend({**spec, "provenance": provenance} for spec in checker[prefix + "ROLES"])
    # Validate the role schema, identity digest and complete provenance before
    # crediting either direction of the decoded operation.
    VERIFY["RENDER"]["validate"](record, expected)
    require([r["role"] for r in record["roles"]] == [r["role"] for r in expected],
            f"{operation} unexpected proof order")
    # Only PairCallArguments soundness assumes a caller-supplied header.
    # Completeness constructs this alignment from the source invocation.
    premises = [(a["identity"], a["status"], a["usedBy"])
                for a in record["assumptions"] if a["kind"] == "premise"]
    prefix = checker["PREFIX"]
    required = {
        ARGUMENT_OP: [(prefix + "HeaderMatches", "assumed", [prefix + "soundness"])],
        CALLER_OP: [(prefix + "HashAgrees", "assumed", [prefix + "completeness", prefix + "soundness"])],
    }
    require(premises == required.get(operation, []), f"{operation} unexpected proof premises")
    return {("source-policy" if role["role"] == "functional" else role["role"]): role["proofDeclaration"]
            for role in record["roles"]}


def initializer_trace(index, root):
    """Associate retained evidence only with the matching embedded initializer and inspection."""
    init, inspect = index[INIT_OP], index[INSPECT_OP]
    shared = ("noctium.json", inspect["plan"], inspect["binding"])
    require(init["sourceSha256"] == inspect["sourceSha256"] and
            init["artifactSha256"] == {name: inspect["artifactSha256"][name] for name in shared},
            "initializer and inspection refer to different compiler outputs")
    VERIFY["checked"](root / TRACE["SOURCE"], TRACE["SOURCE_SHA256"])
    evidence = json.loads(VERIFY["checked"](root / TRACE["RETAINED"], TRACE["REPORT"]))
    return {"operations": [INIT_OP, INSPECT_OP], "scope": "decoded-operations",
            "source": TRACE["SOURCE"], "sourceSha256": TRACE["SOURCE_SHA256"],
            "reportSha256": TRACE["REPORT"], "modelSha256": TRACE["MODEL"],
            "proofExportSha256": TRACE["PROOFS"],
            "evidence": evidence["evidence"]}


def inspect_abi_trace(index, root):
    row = index[INSPECT_OP]
    check_subject(INSPECT_OP, row)
    checker = INSPECT_ABI_TRACE
    require(row["sourceSha256"] == checker["FRAME_SHA256"] and
            row["artifactSha256"] == checker["ARTIFACTS"], "wrong inspection ABI fixture")
    return supporting_trace(root, [INSPECT_OP], checker, "inspect-abi")


def initializer_elaboration_trace(index, root):
    row = index[INIT_OP]
    check_subject(INIT_OP, row)
    checker = INITIALIZER_ELAB_TRACE
    require(row["sourceSha256"] == checker["FRAME_SHA256"] and
            row["artifactSha256"].get(INITIALIZER_ABI_TRACE["PLAN"]) == INITIALIZER_ABI_TRACE["PLAN_SHA256"],
            "wrong constructor elaboration fixture")
    return supporting_trace(root, [INIT_OP], checker, "initializer-elaboration")


def initializer_abi_trace(index, root):
    row = index[INIT_OP]
    check_subject(INIT_OP, row)
    checker = INITIALIZER_ABI_TRACE
    require(row["sourceSha256"] == checker["FRAME_SHA256"] and
            row["artifactSha256"].get(checker["PLAN"]) == checker["PLAN_SHA256"],
            "wrong initializer ABI fixture")
    return supporting_trace(root, [INIT_OP], checker, "initializer-abi")


def pair_arguments_trace(index, root):
    return pair_trace(index, root, PAIR_OP, PAIR_TRACE, "elaborated-pair-inputs")


def linked_pair_trace(index, root):
    return pair_trace(index, root, CALLER_OP, LINKED_TRACE, "linked-pair-inputs")


def pair_abi_trace(index, root):
    return pair_trace(index, root, PAIR_OP, ABI_TRACE, "pair-abi")


def pair_provider_trace(index, root):
    return pair_trace(index, root, PAIR_OP, PROVIDER_TRACE, "pair-provider")


def pair_trace(index, root, first, checker, scope):
    """Keep distinct proof subjects and require a shared source build."""
    for operation in (first, ARGUMENT_OP):
        check_subject(operation, index[operation])
    pair, arguments = index[first], index[ARGUMENT_OP]
    require(pair["artifactSha256"]["noctium.json"] == arguments["artifactSha256"]["noctium.json"],
            "pair operations refer to different compiler outputs")
    return supporting_trace(root, [first, ARGUMENT_OP], checker, scope)


def scalar_staged_refusal_trace(index, root):
    return scalar_trace(index, root, STAGED_TRACE, "staged witness")


def scalar_pending_lookup_trace(index, root):
    return scalar_trace(index, root, PENDING_LOOKUP_TRACE, "scalar pending lookup")


def scalar_compiler_agreement_trace(index, root):
    return scalar_trace(index, root, AGREEMENT_TRACE, "scalar compiler agreement")


def scalar_source_trace(index, root):
    return scalar_trace(index, root, SOURCE_TRACE, "scalar source reconstruction")


def scalar_body_trace(index, root):
    return scalar_trace(index, root, BODY_TRACE, "scalar body")


def scalar_host_inputs_trace(index, root):
    return scalar_trace(index, root, HOST_INPUTS_TRACE, "scalar host inputs")


def scalar_trace(index, root, checker, subject):
    row = index[OP]
    check_subject(OP, row)
    require(row["sourceSha256"] == checker["FRAME_SHA256"] and
            row["operation"] == checker["OPERATION"], f"wrong {subject} operation")
    REGISTRATION["check_replay_receipt"](root, OP, row["index"], row["artifactSha256"])
    return supporting_trace(root, [OP], checker, checker["SCOPE"])


def supporting_trace(root, operations, checker, scope):
    for field in ("SOURCE", "FRAME"):
        VERIFY["checked"](root / checker[field], checker[field + "_SHA256"])
    for path, digest in checker["SUPPORT"].items():
        VERIFY["checked"](root / path, digest)
    evidence = json.loads(VERIFY["checked"](root / checker["RETAINED"], checker["REPORT"]))
    return {"operations": operations, "scope": scope,
            "source": checker["SOURCE"], "sourceSha256": checker["SOURCE_SHA256"],
            "supportSha256": checker["SUPPORT"],
            "frameSource": checker["FRAME"], "frameSourceSha256": checker["FRAME_SHA256"],
            "reportSha256": checker["REPORT"], "modelSha256": checker["MODEL"],
            "proofExportSha256": checker["PROOFS"], "evidence": evidence["evidence"]}


SOURCE_PROFILES = runpy.run_path(str(HERE / "check-sdk-source-agreement.py"))["PROFILES"]
SOURCE_OPERATIONS = {"constructor-agreement": [INIT_OP, INSPECT_OP],
                     "pair-source": [PAIR_OP, ARGUMENT_OP], "caller-source": [CALLER_OP]}


def source_agreement(index, root, scope):
    profile = SOURCE_PROFILES[scope]
    for op in SOURCE_OPERATIONS[scope]:
        check_subject(op, index[op])
        require(index[op]["sourceSha256"] == profile["FRAME_SHA256"], "wrong source agreement fixture")
    return supporting_trace(root, SOURCE_OPERATIONS[scope], profile, scope)


def check_fresh_receipts(directory):
    """Compare each registration receipt of a new replay with the current one."""
    for checker in (REGISTRATION, PAIR_REGISTRATION):
        current = SDK["ROOT"] / checker["REPLAY_RECEIPT"]
        fresh = directory / current.name
        if fresh.exists() or fresh.is_symlink():
            CONFORMANCE["NAMED"]["repeated"](fresh, current, SDK["ROOT"])


def scalar_registration_trace(index, root):
    """Join the conditional theorem with its executed compiler check."""
    checker = REGISTRATION
    row = index[OP]
    check_subject(OP, row)
    body = checker["BODY"]
    support = dict(checker["INPUTS"])
    for source in (body, checker["AGREEMENT"]):
        support.update(source["SUPPORT"])
        support[source["SOURCE"]] = source["SOURCE_SHA256"]
        support[source["RETAINED"]] = source["REPORT"]
        require(source["FRAME"] == row["source"] and source["FRAME_SHA256"] == row["sourceSha256"],
                "wrong registration fixture")
    proof = "proofs/SDKScalarRegistration.lean"
    proof_pin = support.pop(proof)
    support.pop(checker["RETAINED"])
    for path, digest in {**support, proof: proof_pin, body["FRAME"]: body["FRAME_SHA256"]}.items():
        VERIFY["checked"](root / path, digest)
    record = json.loads(VERIFY["checked"](root / checker["RETAINED"], checker["REPORT"]))
    role = record["roleRecord"]
    anchor = "Noctium.SDKScalarRegistration.Preservation"
    require(record["operation"] == OP and type(record["entrypointIndex"]) is int
            and record["entrypointIndex"] == row["index"] and record["trustedModelSha256"] == checker["MODEL"]
            and record["proofExportSha256"] == checker["PROOFS"] and role["role"] == "elaboration"
            and role["proofDeclaration"] == "Noctium.SDKScalarRegistration.preservation"
            and role["obligationDeclaration"] == role["policyDeclaration"] == role["proposition"] == anchor,
            "wrong registration theorem")
    checker["check_replay_receipt"](root, OP, row["index"], row["artifactSha256"])
    support[checker["REPLAY_RECEIPT"]] = checker["REPLAY_RECEIPT_SHA256"]
    return {"replaySha256": checker["REPLAY_RECEIPT_SHA256"], "scope": "scalar-registration", "operations": [OP], "source": proof, "sourceSha256": proof_pin,
            "supportSha256": support, "frameSource": body["FRAME"], "frameSourceSha256": body["FRAME_SHA256"],
            "reportSha256": checker["REPORT"], "modelSha256": checker["MODEL"], "proofExportSha256": checker["PROOFS"],
            "evidence": [{"declaration": role["proofDeclaration"], "axioms": role["axioms"],
                          "proposition": role["policyNormalizedProposition"]}]}


DEPLOYMENT_REPORT = runpy.run_path(str(Path(__file__).resolve().parents[1] / "record_pins.py"))["pins_of"]("sdk-deployment")["sdk-initializer-deployment"]
DEPLOYMENT_CORPUS = runpy.run_path(str(Path(__file__).resolve().parents[1] / "record_pins.py"))["pins_of"]("sdk-deployment")["sdk-deployment-corpus"]


def constructor_identity(index, target, directory):
    """Check fixed-entropy fixtures. Network identity is a separate role."""
    def retained(name, pin, compare):
        current = SDK["ROOT"] / "docs/development" / name
        raw = VERIFY["checked"](current, pin)
        supplied = directory / name
        if supplied.exists() or supplied.is_symlink():
            compare(supplied, current)
        return json.loads(raw)

    sample = retained("sdk-initializer-deployment.json", DEPLOYMENT_REPORT,
                      lambda supplied, _: VERIFY["checked"](supplied, DEPLOYMENT_REPORT))
    corpus = retained("sdk-deployment-corpus.json", DEPLOYMENT_CORPUS,
                      CONFORMANCE["NAMED"]["RUN"]["repeated"])
    ctor, inspect = index[INIT_OP], index[INSPECT_OP]
    require(sample["operation"] == corpus["operation"] == ctor["operation"] == INIT_OP
            and inspect["operation"] == INSPECT_OP
            and sample["releaseCredit"] is corpus["releaseCredit"] is False
            and sample["registrySha256"] == SDK["registry_pin"]
            and sample["targetProfile"] == {key: target[key] for key in ("name", "sha256")}
            and sample["constructorSchemaSha256"] == ctor["schemaSha256"]
            and sample["artifactSha256"] == inspect["artifactSha256"]
            and ctor["artifactSha256"] == {k: v for k, v in sample["artifactSha256"].items()
                                          if k != inspect["zkir"]},
            "wrong SDK constructor deployment artifacts")
    require(corpus["sampleReportSha256"] == DEPLOYMENT_REPORT
            and corpus["count"] == sample["typescriptFrames"]["rows"] == 65536
            and corpus["framesSha256"] == sample["typescriptFrames"]["sha256"],
            "wrong SDK constructor deployment corpus")
    return {"scope": "fixed-entropy-uint16", "count": corpus["count"],
            "sampleReportSha256": DEPLOYMENT_REPORT, "corpusReportSha256": DEPLOYMENT_CORPUS,
            "addressCorpusSha256": corpus["addressCorpusSha256"]}


def constructor_source_trace(index, root):
    for op in (INIT_OP, INSPECT_OP):
        check_subject(op, index[op])
        require(index[op]["sourceSha256"] == CTOR_SOURCE["FRAME_SHA256"],
                "wrong constructor source fixture")
    return supporting_trace(root, [INIT_OP, INSPECT_OP], CTOR_SOURCE, "constructor-source")


def constructor_conformance(index, root):
    checker = CONFORMANCE
    ctor, inspect = index[INIT_OP], index[INSPECT_OP]
    check_subject(INIT_OP, ctor)
    check_subject(INSPECT_OP, inspect)
    trace = supporting_trace(root, [INIT_OP], checker, "constructor-conformance")
    runtime = CONFORMANCE["NAMED"]["retained"](root / checker["RUNTIME"], checker, SDK["ROOT"])
    corpus = json.loads(VERIFY["checked"](root / "docs/development/sdk-deployment-corpus.json",
                                          DEPLOYMENT_CORPUS))
    require(runtime["operation"] == checker["OPERATION"] == INIT_OP
            and runtime["releaseCredit"] is False and runtime["rustTest"] == checker["CASE"]
            and runtime["proofReportSha256"] == trace["reportSha256"]
            and runtime["clientSha256"] == checker["CLIENT"]
            and runtime["count"] == corpus["count"] == 65536
            and runtime["framesSha256"] == corpus["framesSha256"]
            and ctor["sourceSha256"] == inspect["sourceSha256"] == checker["FRAME_SHA256"]
            and runtime["artifactSha256"] == inspect["artifactSha256"] == INSPECT_ABI_TRACE["ARTIFACTS"]
            and ctor["artifactSha256"] == {k: v for k, v in runtime["artifactSha256"].items()
                                          if k != inspect["zkir"]},
            "wrong SDK constructor conformance inputs")
    names = ("projected_iff", "native_iff", "readback_slots", "agreement", "malformed_refused", "extra_refused")
    require([entry["declaration"] for entry in trace["evidence"]] ==
            ["Noctium.SDKConstructorConformance." + name for name in names],
            "wrong SDK constructor ABI theorem inventory")
    return {**trace, "readbackSha256": checker["READBACK"], "readback": runtime}


def inspection_conformance(index, root):
    checker = INSPECT_CONFORMANCE
    row = index[INSPECT_OP]
    check_subject(INSPECT_OP, row)
    trace = supporting_trace(root, [INSPECT_OP], checker, "inspect-conformance")
    runtime = CONFORMANCE["NAMED"]["retained"](root / checker["RUNTIME"], checker, SDK["ROOT"])
    require(runtime["operation"] == checker["OPERATION"] == INSPECT_OP
            and runtime["releaseCredit"] is False and runtime["rustTest"] == checker["CASE"]
            and runtime["proofReportSha256"] == trace["reportSha256"]
            and runtime["clientSha256"] == CONFORMANCE["CLIENT"]
            and runtime["constructorReadbackSha256"] == CONFORMANCE["READBACK"]
            and runtime["count"] == 65536 and runtime["framesSha256"] == checker["INSPECTION_FRAMES"]
            and row["sourceSha256"] == checker["FRAME_SHA256"]
            and runtime["artifactSha256"] == row["artifactSha256"] == INSPECT_ABI_TRACE["ARTIFACTS"],
            "wrong SDK inspection conformance inputs")
    names = ("successor_readback", "no_private_witnesses", "native_readback", "agreement", "refused")
    require([entry["declaration"] for entry in trace["evidence"]] ==
            ["Noctium.SDKInspectConformance." + name for name in names],
            "wrong SDK inspection ABI theorem inventory")
    return {**trace, "readbackSha256": checker["READBACK"], "readback": runtime}


def scalar_conformance(index, root):
    checker = SCALAR_CONFORMANCE
    row = index[OP]
    check_subject(OP, row)
    trace = supporting_trace(root, [OP], checker, "scalar-conformance")
    runtime = CONFORMANCE["NAMED"]["retained"](root / checker["RUNTIME"], checker, SDK["ROOT"])
    require(runtime["operation"] == checker["OPERATION"] == OP
            and runtime["releaseCredit"] is False and runtime["rustTest"] == checker["CASE"]
            and runtime["refusalTest"] == checker["REFUSALS"]
            and runtime["proofReportSha256"] == trace["reportSha256"]
            and runtime["clientSha256"] == checker["CLIENT"]
            and runtime["framesSha256"] == checker["FRAMES"] and runtime["count"] == 65536
            and runtime["artifactSha256"] == row["artifactSha256"],
            "wrong SDK scalar conformance inputs")
    names = ("callback_frame", "successor_readback", "agreement", "refused")
    require([entry["declaration"] for entry in trace["evidence"]] ==
            ["Noctium.SDKScalarConformance." + name for name in names],
            "wrong SDK scalar ABI theorem inventory")
    return {**trace, "readbackSha256": checker["READBACK"], "readback": runtime}


def pair_conformance(index, root, tag):
    checker = PAIR_PROFILES[tag]
    operation = checker["OPERATION"]
    row = index[operation]
    check_subject(operation, row)
    trace = supporting_trace(root, [operation], checker, f"pair-{tag}-conformance")
    runtime = CONFORMANCE["NAMED"]["retained"](root / checker["RUNTIME"], checker, SDK["ROOT"])
    require(runtime["operation"] == operation and runtime["releaseCredit"] is False
            and runtime["proofReportSha256"] == trace["reportSha256"]
            and runtime["framesSha256"] == PAIR_ABI_REPLAY["FRAMES"]
            and runtime["rustTests"] == PAIR_ABI_REPLAY["CASES"]
            and runtime["clientSha256"] == PAIR_ABI_REPLAY["CLIENT"]
            and runtime["count"] == 131072 and runtime["artifactSha256"] == row["artifactSha256"],
            f"wrong {operation} conformance inputs")
    names = ("agreement",) if tag == "witness" else ("agreement", "refused", "tampered_header")
    require([entry["declaration"] for entry in trace["evidence"]] ==
            [f"Noctium.SDKPair{tag.title()}Conformance.{name}" for name in names],
            f"wrong {operation} theorem inventory")
    return {**trace, "readbackSha256": checker["READBACK"], "readback": runtime}


def caller_conformance(index, root):
    row = index[CALLER_OP]
    check_subject(CALLER_OP, row)
    trace = supporting_trace(root, [CALLER_OP], CALLER_ABI, "caller-conformance")
    runtime = CONFORMANCE["NAMED"]["retained"](root / CALLER_ABI["RUNTIME"],
                                                CALLER_ABI, SDK["ROOT"])
    require(runtime["operation"] == CALLER_ABI["OPERATION"] == CALLER_OP
            and runtime["releaseCredit"] is False and runtime["proofReportSha256"] == trace["reportSha256"]
            and runtime["framesSha256"] == CALLER_ABI["FRAMES"] and runtime["count"] == 131072
            and runtime["rustTest"] == CALLER_ABI["CASE"] and runtime["smokeTest"] == CALLER_ABI["SMOKE"]
            and runtime["clientSha256"] == CALLER_ABI["CLIENT"]
            and runtime["artifactSha256"] == row["artifactSha256"], "wrong caller conformance inputs")
    names = ("decode_iff", "refused", "agreement", "continuation")
    require([entry["declaration"] for entry in trace["evidence"]] ==
            ["Noctium.SDKPairCallerConformance." + name for name in names], "wrong caller ABI theorem inventory")
    return {**trace, "readbackSha256": CALLER_ABI["READBACK"], "readback": runtime}


READBACKS = (CONFORMANCE, INSPECT_CONFORMANCE, SCALAR_CONFORMANCE, CALLER_ABI, *PAIR_PROFILES.values())


def check_readbacks(directory, *, live=False):
    """Compare all six records with the current ones. Only an offline profile may have none."""
    if live or any(directory.glob("sdk-*-readback.json")):
        return CONFORMANCE["NAMED"]["check"](directory, READBACKS, SDK["ROOT"], live=live)
    return {}


def apply_abi_role(index, trace):
    operation, = trace["operations"]
    agreement, = (item for item in trace["evidence"] if item["declaration"].endswith(".agreement"))
    role, = (item for item in index[operation]["roles"] if item["role"] == "abi-witness")
    require(role["status"] == "missing", "duplicate ABI proof")
    role.pop("repairAction")
    role.update(status="development-proof", proofDeclaration=agreement["declaration"],
                scope=trace["scope"], reportSha256=trace["reportSha256"],
                readbackSha256=trace["readbackSha256"])


PAIR_REGISTRATION = runpy.run_path(str(HERE / "check-sdk-pair-registration.py"))


def pair_registration_trace(index, root):
    checker = PAIR_REGISTRATION
    trace = pair_trace(index, root, PAIR_OP, checker, "pair-registration")
    artifacts = {op: index[op]["artifactSha256"] for op in trace["operations"]}
    checker["check_replay_receipt"](root, artifacts)
    trace["replaySha256"] = checker["REPLAY_RECEIPT_SHA256"]
    trace["supportSha256"] = {**trace["supportSha256"], checker["REPLAY_RECEIPT"]: trace["replaySha256"]}
    return trace


ELABORATION_ROOTS = {
    PAIR_OP: ("pair-registration", "Noctium.SDKPairRegistration.witness_preservation"),
    ARGUMENT_OP: ("pair-registration", "Noctium.SDKPairRegistration.arguments_preservation"),
    CALLER_OP: ("caller-source", "Noctium.SDKCallerSource.route_preserved"),
    OP: ("scalar-registration", "Noctium.SDKScalarRegistration.preservation"),
    INIT_OP: ("constructor-agreement", "Noctium.SDKConstructorElaborationAgreement.initializer_agreement"),
    INSPECT_OP: ("constructor-agreement", "Noctium.SDKConstructorElaborationAgreement.inspect_agreement"),
}


def apply_elaboration(index, trace, operation):
    scope, declaration = ELABORATION_ROOTS[operation]
    require(trace["scope"] == scope, "wrong elaboration scope")
    require(operation in trace["operations"] and
            [item["declaration"] for item in trace["evidence"]].count(declaration) == 1,
            "wrong elaboration subject or theorem")
    role, = (item for item in index[operation]["roles"] if item["role"] == "elaboration")
    require(role["status"] == "missing", "duplicate elaboration proof")
    role.pop("repairAction")
    role.update(status="development-proof", proofDeclaration=declaration,
                scope=trace["scope"], reportSha256=trace["reportSha256"])
    if operation in (OP, PAIR_OP, ARGUMENT_OP):
        role["replaySha256"] = trace["replaySha256"]


FINALIZED = runpy.run_path(str(HERE / "check-sdk-finalized-identity.py"))
SCALAR_FINALIZED = runpy.run_path(str(HERE / "check-sdk-scalar-deployed-identity.py"))


PAIR_FINALITY = runpy.run_path(str(HERE / "replay-sdk-pair-finality.py"))
PAIR_AUDIT = runpy.run_path(str(HERE / "audit-sdk-pair-witness.py"))
PAIR_FUNDED = PAIR_AUDIT["REPLAY"]
PAIR_PINS = runpy.run_path(str(HERE.parent / "record_pins.py"))["pins_of"]("pairs")
PAIR_AUDIT_PATH = "docs/development/sdk-pair-witness-audit.json"
PAIR_AUDIT_PIN = PAIR_PINS["sdk-pair-witness-audit"]
RECOVERY_PATH = "docs/development/sdk-pair-callee-recovery.json"
RECOVERY_PIN = PAIR_PINS["sdk-pair-callee-recovery"]
INTERRUPT_PATH = "docs/development/sdk-pair-callee-interruption.json"
INTERRUPT_PIN = PAIR_PINS["sdk-pair-callee-interruption"]
PAIR_FINALITY_PIN = PAIR_PINS["sdk-pair-finality"]


def retained_pair_identities(index, target, registry, root):
    """Validate each retained run and bind its evidence to the matching operation."""
    checker = PAIR_FINALITY
    raw = VERIFY["checked"](root / "docs/development/sdk-pair-finality.json", PAIR_FINALITY_PIN)
    report = json.loads(raw)
    source = SDK["inventory"](registry["sources"], "source", "SDK source")["WitnessSource"]
    checker["validate"](report, source)
    recovered = json.loads(VERIFY["checked"](root / RECOVERY_PATH, RECOVERY_PIN))
    recovered_receipts = checker["validate_recovered"](recovered, source)
    interrupted = json.loads(VERIFY["checked"](root / INTERRUPT_PATH, INTERRUPT_PIN))
    interrupted_receipts = checker["validate_recovered"](interrupted, source, interrupted=True)
    identity_fields = ("contractAddress", "intentId", "transactionId", "extrinsicHash", "blockHash", "finalizedHash")
    require({row[key] for row in recovered_receipts for key in identity_fields}.isdisjoint(
        row[key] for row in interrupted_receipts for key in identity_fields), "reused pair recovery receipt identity")
    funded = PAIR_FUNDED["check_retained"](source, root=root)
    audited = SDK["ART"]["strict_json"](VERIFY["checked"](root / PAIR_AUDIT_PATH, PAIR_AUDIT_PIN), PAIR_AUDIT_PATH)
    baseline = VERIFY["checked"](root / PAIR_FUNDED["RETAINED"], PAIR_FUNDED["REPORT_PIN"])
    public_pair = PAIR_AUDIT["validate_audit_report"](audited, retained=json.loads(baseline))
    roles = {}
    for entry in report["deployments"]:
        op = entry["operation"]
        row = index[op]
        check_subject(op, row)
        require(row["sourceSha256"] == entry["sourceSha256"]
                and row["artifactSha256"] == SDK["artifacts"](source, row)
                and entry["compilerManifestSha256"] == row["artifactSha256"]["noctium.json"]
                and entry["planSha256"] == row["artifactSha256"][row["plan"]]
                and entry["circuitSha256"] == row["artifactSha256"][row["zkir"]]
                and report["profile"] == target["name"] and registry["targetSha256"] == target["sha256"],
                "wrong deployed pair artifacts")
        roles[op] = {
            "scope": "retained-pair-deployment", "operation": op, "releaseCredit": False,
            "targetProfile": {k: target[k] for k in ("name", "sha256")},
            "registrySha256": report["registrySha256"], "genesis": report["genesis"],
            "artifactSha256": row["artifactSha256"], "reportSha256": PAIR_FINALITY_PIN,
            "verifierKeySha256": entry["installedVerifierSha256"], "deployment": entry,
        }
    call_fields = ("deployments", "call", "callee", "result", "inclusionAudit")
    roles[CALLER_OP]["composedCall"] = {
        "reportSha256": RECOVERY_PIN, **{key: recovered[key] for key in call_fields},
    }
    for name, evidence, pin in (("calleeRecovery", recovered, RECOVERY_PIN),
                                ("calleeInterruption", interrupted, INTERRUPT_PIN)):
        roles[ARGUMENT_OP][name] = {
            "reportSha256": pin,
            **{key: evidence[key] for key in (*call_fields, "recovery")},
        }
    roles[PAIR_OP]["independentAudit"] = {
        "reportSha256": PAIR_AUDIT_PIN, "scope": audited["auditScope"],
        "releaseCredit": False, **public_pair,
    }
    roles[PAIR_OP]["fundedCall"] = {
        "reportSha256": PAIR_FUNDED["REPORT_PIN"],
        "deployment": funded["deployment"], "receipt": funded["receipt"],
        "privateCommits": funded["privateCommits"], "recovery": funded["recovery"],
    }
    return roles


def apply_finality(index, target, operation, record):
    """Credit a retained disposable-node deployment only on its exact registry row."""
    row = index[operation]
    require(record["operation"] == row["operation"] == operation
            and record["artifactSha256"] == row["artifactSha256"]
            and record["targetProfile"] == {key: target[key] for key in ("name", "sha256")}
            and record["registrySha256"] == SDK["registry_pin"]
            and record["genesis"] == FINALIZED["FINALITY"]["AUDIT"]["GENESIS"]
            and record["releaseCredit"] is False, "crossed retained deployment identity")
    role, = (item for item in row["roles"] if item["role"] == "deployed-identity")
    require(role["status"] == "missing", "duplicate deployment evidence")
    role.pop("repairAction")
    role.update(status="fixture-identity", scope=record["scope"], finality=record)


POLICY_REVIEWS = "docs/development/sdk-policy-reviews.json"
POLICY_PIN = "a8fc36677ddfa00a8acf4d4b7267e03cac088511cbc1d797f701cfe6d3139bb7"


def check_policy_reviews(root, reports):
    """Bind development review to each verified report without modifying its release gates."""
    record = json.loads(VERIFY["checked"](root / POLICY_REVIEWS, POLICY_PIN))
    entries = record["operations"]
    require(record["releaseApproved"] is False and record["registrySha256"] == SDK["registry_pin"]
            and entries.keys() == reports.keys() == REPORT_DIRS.keys(), "wrong SDK policy review scope")
    for op, entry in entries.items():
        report = reports[op]
        require(report["operation"] == op
                and SDK["digest"](VERIFY["RENDER"]["render_json"](report).encode()) == entry["profileSha256"]
                and [role["policyDeclaration"] for role in report["roles"][:2]] == entry["policies"],
                f"{op} differs from the reviewed SDK policy")
        for path, pin in entry["support"].items():
            VERIFY["checked"](root / path, pin)


def scalar_reviews(report, registry):
    """State both parts of the ScalarWitness review. A signature for another program is an error."""
    parts = {part: scalar_review.part_state(part) for part in scalar_review.FILES}
    if parts["source"] == "signed":
        scalar_review.verify_source_review(report, VERIFY["PINS"][OP][0], replay_evidence.OPERATION_SHA256, registry)
    return {"operation": OP, "parts": parts, "runs": scalar_review.run_states()}


def apply_scalar_finality(index, target, reviews):
    """Credit the ScalarWitness deployment only when the review signs its host and native runs."""
    if any(reviews["runs"][run] != "signed" for run in ("hosts", "native")):
        role, = (item for item in index[OP]["roles"] if item["role"] == "deployed-identity")
        role["repairAction"] = "Cross-host deployment credit is paused. Review the Node and Chrome runs separately."
        return
    apply_finality(index, target, OP, SCALAR_FINALIZED["check"](index, target, SDK["registry_pin"]))


SETTLED_CALLS = ("composedCall", "calleeRecovery", "calleeInterruption", "fundedCall", "independentAudit")


def settled_reports(finality):
    """Select the validated reports that include a receipt for the operation itself."""
    calls = {finality[name]["reportSha256"] for name in SETTLED_CALLS if name in finality}
    # The pair deployment report alone settles no call, so never fall back to its digest.
    return (calls or set(finality.get("finalityReportSha256", {}).values())
            or {finality["reportSha256"]} - {PAIR_FINALITY_PIN})


def gate_subjects(index, reports):
    """Current identities and open gates that a gate record must match exactly.

    An operation without a credited deployment has no subject, so no record can close its gates.
    """
    subjects = {}
    for op, report in reports.items():
        row = index[op]
        finality = next((role["finality"] for role in row["roles"] if "finality" in role), None)
        if finality is None:
            continue
        subjects[op] = {
            "gates": {gate["name"]: gate["repairAction"] for gate in report["gates"] if gate["status"] == "missing"},
            "identity": {
                "sourceSha256": row["sourceSha256"], "registrySha256": SDK["registry_pin"],
                "targetProfile": report["profile"], "proofProfileSha256": VERIFY["PINS"][op][0],
                "verifierKeySha256": finality.get("verifierKeySha256") or finality["inspectVerifierSha256"],
                "genesis": finality["genesis"],
            },
            "receipts": settled_reports(finality),
        }
    return subjects


def review(directory, inventory=None, *, live=False, source_only=False, records_only=False):
    raw = VERIFY["checked"](directory / "sdk-registry.json", SDK["registry_pin"])
    if records_only:
        require(inventory is not None and not live and not source_only, "record review needs fresh compiler output")
    if source_only:
        require(inventory is not None and not live, "source review needs fresh compiler output")
        runpy.run_path(str(HERE / "write-sdk-readbacks.py"))["check_records"](
            {path.name: path for path in directory.glob("sdk-*.json")
             if path.name.endswith(("-readback.json", "-registration-replay.json"))})
    else:
        check_readbacks(directory, live=live)
    if inventory is not None:
        # Re-read both manifests and their files. Never accept a second copy of
        # sdk-registry.json as evidence for the bytes still on disk.
        actual = SDK["report"](inventory / "lean-registry.json", inventory / "first", inventory / "ctor")
        require(actual == raw, "compiler output differs from the reviewed SDK registry")
    registry = json.loads(raw)
    require(CHECKERS.keys() <= VERIFY["PINS"].keys(), "missing reviewed SDK proof pins")
    require(CHECKERS.keys() == REPORT_DIRS.keys() == EXPORTS.keys(), "incomplete SDK report paths")
    require(CIRCUITS.keys() == CHECKERS.keys() - {INIT_OP}, "incomplete SDK circuit inventory")
    reports = {op: VERIFY["verify"](op, directory / path, report_dir=path) for op, path in REPORT_DIRS.items()}
    check_policy_reviews(SDK["ROOT"], reports)
    # Reuse only the reviewed role vocabulary and repairs. The Foundation
    # operation set, observer and discharges do not apply to SDK fixtures.
    vocabulary, _, target = FOUNDATION["profile_data"]()
    require(all(report["profile"] == {k: target[k] for k in ("name", "sha256")}
                for report in reports.values()) and
            target["sha256"] == registry["targetSha256"] == SDK["target_pin"],
            "SDK target mismatch")
    rows = []
    for source in registry["sources"]:
        path = f"tests/{source['source']}.lean"
        VERIFY["checked"](SDK["ROOT"] / path, source["sourceSha256"])
        for op in source["operations"]:
            row = {**op, "source": path, "sourceSha256": source["sourceSha256"],
                   "artifactSha256": SDK["artifacts"](source, op), "roles": []}
            report = reports.get(op["operation"])
            proofs = join_proofs(report, row) if report is not None else {}
            for spec in vocabulary["assuranceRoles"]:
                name = spec["name"]
                role = {"role": name}
                if name in proofs:
                    role.update(status="development-proof", proofDeclaration=proofs[name])
                elif name == "artifact-bytes" and op["kind"] == "entrypoint":
                    role.update(status="fixture-identity")
                else:
                    repair = CONSTRUCTOR_REPAIRS[name] if op["kind"] == "constructor" else spec["repairAction"]
                    role.update(status="missing", repairAction=repair)
                row["roles"].append(role)
            rows.append(row)
    index = SDK["inventory"](rows, "operation", "SDK coverage")
    require(reports.keys() <= index.keys(), "missing reviewed SDK operation")
    if source_only:
        return {"sourceReviewOnly": True, "releaseApproved": False, "operations": sorted(reports)}
    identity = constructor_identity(index, target, directory)
    conformance = constructor_conformance(index, SDK["ROOT"])
    inspection = inspection_conformance(index, SDK["ROOT"])
    apply_abi_role(index, conformance)
    apply_abi_role(index, inspection)
    scalar = scalar_conformance(index, SDK["ROOT"])
    apply_abi_role(index, scalar)
    caller = caller_conformance(index, SDK["ROOT"])
    apply_abi_role(index, caller)
    pairs = [pair_conformance(index, SDK["ROOT"], tag) for tag in PAIR_PROFILES]
    for trace in pairs:
        apply_abi_role(index, trace)
    for role in index[INIT_OP]["roles"]:
        if role["role"] == "artifact-bytes":
            role.pop("repairAction")
            role.update(status="fixture-identity", evidence=identity)
    sources = {scope: source_agreement(index, SDK["ROOT"], scope) for scope in SOURCE_OPERATIONS}
    registration = scalar_registration_trace(index, SDK["ROOT"])
    pair_registration = pair_registration_trace(index, SDK["ROOT"])
    check_fresh_receipts(directory)
    apply_elaboration(index, registration, OP)
    for op in (PAIR_OP, ARGUMENT_OP):
        apply_elaboration(index, pair_registration, op)
    apply_elaboration(index, sources["caller-source"], CALLER_OP)
    for op in (INIT_OP, INSPECT_OP):
        apply_elaboration(index, sources["constructor-agreement"], op)
    if records_only:
        return {"recordReviewOnly": True, "releaseApproved": False, "operations": sorted(reports)}
    deployed = FINALIZED["check"](index, target, SDK["registry_pin"])
    shared = {k: v for k, v in deployed.items() if k not in ("operations", "finalityReportSha256")}
    for op in (INIT_OP, INSPECT_OP):
        apply_finality(index, target, op, {**shared, "operation": op, **deployed["operations"][op]})
    reviews = scalar_reviews(reports[OP], raw)
    apply_scalar_finality(index, target, reviews)
    pair_identities = retained_pair_identities(index, target, registry, SDK["ROOT"])
    for op in (PAIR_OP, ARGUMENT_OP, CALLER_OP):
        apply_finality(index, target, op, pair_identities[op])
    result = {"schema": "noctium-sdk-coverage", "schemaVersion": 2, "releaseApproved": False,
            "target": target, "registrySha256": SDK["registry_pin"],
            "roleVocabularySha256": FOUNDATION["PROFILE_SHA256"], "reviews": reviews,
            "reports": {op: {"sha256": VERIFY["PINS"][op][0], "evidence": report}
                        for op, report in reports.items()},
            "supportingTraces": [initializer_trace(index, SDK["ROOT"]),
                                 initializer_abi_trace(index, SDK["ROOT"]),
                                 initializer_elaboration_trace(index, SDK["ROOT"]),
                                 inspect_abi_trace(index, SDK["ROOT"]),
                                 pair_arguments_trace(index, SDK["ROOT"]),
                                 linked_pair_trace(index, SDK["ROOT"]),
                                 pair_abi_trace(index, SDK["ROOT"]),
                                 pair_provider_trace(index, SDK["ROOT"]),
                                 scalar_staged_refusal_trace(index, SDK["ROOT"]),
                                 scalar_pending_lookup_trace(index, SDK["ROOT"]),
                                 scalar_compiler_agreement_trace(index, SDK["ROOT"]),
                                 scalar_source_trace(index, SDK["ROOT"]),
                                 scalar_body_trace(index, SDK["ROOT"]),
                                 scalar_host_inputs_trace(index, SDK["ROOT"]), conformance, inspection,
                                 constructor_source_trace(index, SDK["ROOT"]), scalar, *pairs, caller,
                                 *sources.values(), pair_registration, registration],
            "operations": rows}
    records = GATES["check"](SDK["ROOT"], gate_subjects(index, reports))
    if records:
        result["gateRecords"] = records
    return result


def gaps(result):
    closed = {(record["operation"], record["gate"]) for record in result.get("gateRecords", ())}
    for row in result["operations"]:
        for item in row["roles"]:
            if item["status"] == "missing":
                yield row["operation"], item["role"], item["repairAction"]
    reviews = result["reviews"]
    if reviews["parts"]["source"] != "signed":
        yield reviews["operation"], "review/source", "Review the program and its proofs, then sign the source part."
    for run, state in reviews["runs"].items():
        if state not in {"signed", "paused"}:
            yield reviews["operation"], f"review/run/{run}", f"{state}: {scalar_review.RUNS[run]}"
    for op in REPORT_DIRS:
        report = result["reports"][op]["evidence"]
        for gate in report["gates"]:
            if gate["status"] == "missing" and (op, gate["name"]) not in closed:
                yield report["operation"], "gate/" + gate["name"], gate["repairAction"]


TRACE_TITLES = {
    "pair-witness-conformance": "Pair witness conformance",
    "pair-arguments-conformance": "Pair arguments conformance",
    "caller-conformance": "Caller conformance",
    "scalar-conformance": "Scalar conformance",
    "constructor-source": "Constructor source reconstruction",
    "inspect-conformance": "Inspection conformance",
    "constructor-conformance": "Constructor conformance",
    "constructor-agreement": "Constructor and inspection translation",
    "pair-source": "Pair wrapper translation",
    "caller-source": "Caller wrapper translation",
    "pair-registration": "Pair registration",
    "scalar-registration": "Scalar registration",
    "decoded-operations": "Constructor and inspection proof",
    "initializer-abi": "Constructor ABI",
    "initializer-elaboration": "Constructor argument elaboration",
    "inspect-abi": "Inspection ABI",
    "elaborated-pair-inputs": "Pair argument elaboration",
    "linked-pair-inputs": "Linked pair inputs",
    "pair-abi": "Pair ABI",
    "pair-provider": "Pair provider",
    "scalar-staged-refusal": "Scalar staged refusal",
    "scalar-pending-lookup": "Scalar pending lookup",
    "scalar-compiler-agreement": "Scalar compiler agreement",
    "scalar-source-reconstruction": "Scalar source reconstruction",
    "scalar-body": "Scalar body",
    "scalar-host-inputs": "Scalar host inputs",
}

TRACE_SCOPES = {
    "pair-witness-conformance": "Projected records, supplied reply and checked native relation. "
                                "The provider and persistence are external.",
    "pair-arguments-conformance": "Projected records, supplied reply and checked native relation. "
                                  "The caller must authenticate the ordered header.",
    "caller-conformance": "Source inspection assumes HashAgrees. The continuation requires a checked linked tape. "
                          "The runtime uses opening 101 and route bytes 0 through 31. No foreign dispatch.",
    "scalar-conformance": "Five supplied replies, checked native relation and one prior UInt8 cell. "
                          "The caller authenticates provider responses and prior state.",
    "constructor-source": "Fixed reviewed tokens and reconstructed declarations only. Syntax parsing is trusted.",
    "inspect-conformance": "Parsed inspection input, native observation and successor readback under "
                           "checked plans. The generated transport replays native successes and simulates "
                           "refusal routing. Prior state authentication and settlement are separate.",
    "constructor-conformance": "Projected SDK records, exact parsed argument maps and initial state readback "
                               "under the checked plan. The constructor has no witness. Parsing and host "
                               "implementation are trusted and exercised separately.",
    "constructor-agreement": "Reviewed constructor writes and typed inspection outcomes. "
                             "The syntax scanner and source locations are trusted.",
    "pair-source": "Reviewed pair wrappers and typed circuit only. Helper compilation is outside this proof.",
    "caller-source": "Reviewed private circuit and commitment wrapper. Inspection assumes a valid route. "
                     "Dispatch is rejected.",
    "pair-registration": "Both compiled wrappers, projected provider schedule and emitted control plans. "
                         "Syntax decoding is trusted. No durable private commit or header authentication.",
    "scalar-registration": "Conditional theorem and compiler replay receipt for this fixture only. The source decoders are trusted. "
                           "The separate replay runs the compiler gate and compares the emitted host plan.",
    "decoded-operations": "Retained evidence for decoded operations only.",
    "inspect-abi": "Parsed JSON records and the checked inspection model. The SDK replay separately "
                   "compares generated codecs. Authentication of the ledger state remains external.",
    "initializer-elaboration": "First-match source lookup, scalar writes and canonical singleton host projection only.",
    "initializer-abi": "Canonical decimal decoding of the projected seedValue from parsed JSON and initialization of the modeled ConstructorPreflight slots.",
    "elaborated-pair-inputs": "Quoted entries and decoded scalar inputs only. Caller authentication remains external.",
    "linked-pair-inputs": "Decoded caller and callee inputs only. Offer authentication remains external.",
    "scalar-staged-refusal": "First lookup failure and modeled handoff only. Host and durable effects require replay.",
    "scalar-pending-lookup": "Synchronous erased replay of a projected interrupted snapshot after two "
                             "acknowledged cache replies and before the first lookup reply. The replay rejects "
                             "premature completion and supplies no circuit inputs. Host cancellation and concrete "
                             "cleanup require runtime replay.",
    "scalar-compiler-agreement": "The admitted scalar circuit matches the quoted circuit apart from its name. "
                                 "Lean evaluation uses the quoted ledger effects. "
                                 "Replay equivalence assumes static checks, control agreement and pure typed replies. "
                                 "Artifact execution, host behavior and durable effects require replay.",
    "scalar-source-reconstruction": "The selected contract and export match the typed fixture. "
                                    "The source parser and decoder are trusted.",
    "scalar-body": "The reconstructed helper bodies match the typed program. "
                   "The result covers this fixed program under the selected field and byte bounds.",
    "scalar-host-inputs": "Projection assumes stable own fields, supplied replies and authenticated routing. "
                          "Runtime equivalence requires separate evidence.",
    "pair-provider": "Provider arguments and invocation journal only. Durable commits remain external.",
    "pair-abi": "Projected codec fields only. Provider argument equality is checked separately.",
}


def markdown(result):
    lines = ["# SDK fixture coverage v2", "",
             "Development evidence only. Fixture hashes establish identity. See the proof scope and open gates below.",
             "", f"Target `{result['target']['name']}` SHA-256 `{result['target']['sha256']}`.",
             f"Registry SHA-256 `{result['registrySha256']}`.",
             f"Role vocabulary SHA-256 `{result['roleVocabularySha256']}`.", ""]
    for row in result["operations"]:
        lines.extend([f"## {row['operation']}", "",
                      f"`{row['source']}` SHA-256 `{row['sourceSha256']}`.",
                      f"Lean declaration `{row['declaration']}`."])
        if row["kind"] == "constructor":
            lines.append(f"Embedded constructor schema SHA-256 `{row['schemaSha256']}`.")
        else:
            lines.append(f"Entrypoint {row['index']} uses `{row['circuit']}`.")
        lines.append("")
        for path, digest in row["artifactSha256"].items():
            lines.append(f"- `{path}` SHA-256 `{digest}`")
        lines.append("")
        for trace in result["supportingTraces"]:
            if row["operation"] in trace["operations"]:
                title = TRACE_TITLES[trace["scope"]]
                lines.extend([f"[{title}](#{title.lower().replace(' ', '-')})", ""])
        for role in row["roles"]:
            detail = role.get("proofDeclaration") or role.get("repairAction", "")
            if "finality" in role:
                record = role["finality"]
                key = record.get("verifierKeySha256") or record["inspectVerifierSha256"]
                pins = ([record["reportSha256"]] if "reportSha256" in record
                        else list(record["finalityReportSha256"].values()))
                for name in SETTLED_CALLS:
                    if name in record:
                        pins.append(record[name]["reportSha256"])
                detail = (f"Retained disposable evidence on {record['targetProfile']['name']}. Genesis `{record['genesis']}`. "
                          f"Verifier `{key}`. Finality SHA-256 " + ", ".join(f"`{pin}`" for pin in pins) +
                          ". The original node supplied finality. No release credit.")
            if "evidence" in role:
                item = role["evidence"]
                detail = (f"Fixed test entropy, {item['count']} UInt16 deployments. "
                          f"Sample report `{item['sampleReportSha256']}`, corpus report "
                          f"`{item['corpusReportSha256']}`, ordered addresses `{item['addressCorpusSha256']}`.")
            lines.append(f"- `{role['role']}` {role['status']}. {detail}".rstrip())
        lines.append("")
    reviews = result["reviews"]
    lines.extend(["## ScalarWitness review", "", f"`{reviews['operation']}`", ""])
    lines.extend(f"- {part} part {state}" for part, state in reviews["parts"].items())
    lines.extend([*(f"- run `{scalar_review.RUNS[run]}` {state}" for run, state in reviews["runs"].items()), ""])
    if "gateRecords" in result:
        lines.extend(["## Scoped gate records", "",
                      "Each record closes one gate within its scope. The pinned proof records below keep "
                      "their original gate lists. No public network or release claim follows.", ""])
        for record in result["gateRecords"]:
            lines.append(f"- `{record['operation']}` `{record['gate']}` {GATES['describe'](record)}")
            lines.extend(f"  Evidence `{path}` SHA-256 `{digest}`" for path, digest in record["evidence"].items())
        lines.append("")
    for op in REPORT_DIRS:
        report = result["reports"][op]
        lines.extend([f"Proof record SHA-256 `{report['sha256']}`.", "",
                      VERIFY["RENDER"]["render_markdown"](report["evidence"])])
    for trace in result["supportingTraces"]:
        scope = TRACE_SCOPES[trace["scope"]]
        frame = []
        if "frameSource" in trace:
            frame = [f"`{trace['frameSource']}` SHA-256 `{trace['frameSourceSha256']}`."]
            frame.extend(f"`{path}` SHA-256 `{digest}`." for path, digest in trace["supportSha256"].items())
        if "readback" in trace:
            runtime = trace["readback"]
            label, key = (("initial states", "cellsSha256") if trace["scope"] == "constructor-conformance"
                          else ("results and successors", "resultsSha256"))
            frame.extend([f"Native readback report SHA-256 `{trace['readbackSha256']}`.",
                          f"{runtime['count']} {label}, rows SHA-256 `{runtime[key]}`."])
        lines.extend(["## " + TRACE_TITLES[trace["scope"]], "",
                      " → ".join(trace["operations"]), "",
                      scope + " No release role is discharged.", *frame,
                      f"`{trace['source']}` SHA-256 `{trace['sourceSha256']}`.",
                      f"Report SHA-256 `{trace['reportSha256']}`.",
                      f"Model SHA-256 `{trace['modelSha256']}`.",
                      f"Proof export SHA-256 `{trace['proofExportSha256']}`.", ""])
        for item in trace["evidence"]:
            lines.extend([f"### `{item['declaration']}`", "", "Axioms used include " +
                          ", ".join(item["axioms"]) + ".", "", "```lean", item["proposition"], "```", ""])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("directory", type=Path, help="SDK registry and reports at the root, pair-witness/ and pair-arguments/")
    parser.add_argument("--inventory", type=Path,
                        help="recheck lean-registry.json and compiler outputs first/ and ctor/ against the report")
    parser.add_argument("--policy", required=True, choices=("sdk-development-v1", "sdk-strict-v1"))
    parser.add_argument("--scalar-registration", action="store_true",
                        help=argparse.SUPPRESS)
    parser.add_argument("--format", choices=("json", "markdown"), default="json")
    phase = parser.add_mutually_exclusive_group()
    phase.add_argument("--source-only", action="store_true")
    phase.add_argument("--records-only", action="store_true")
    args = parser.parse_args()
    if (args.source_only or args.records_only) and (args.policy != "sdk-development-v1" or args.format != "json"):
        parser.error("source review requires the development policy and JSON")
    try:
        result = review(args.directory, args.inventory, source_only=args.source_only, records_only=args.records_only)
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.error(str(error))
    render = markdown if args.format == "markdown" else VERIFY["RENDER"]["render_json"]
    sys.stdout.write(render(result))
    if args.policy == "sdk-strict-v1":
        missing = list(gaps(result))
        for operation, name, repair in missing:
            print(f"{args.policy} {result['target']['name']} {operation} {name}: {repair}", file=sys.stderr)
        for record in result.get("gateRecords", ()):
            print(f"scoped gate record {record['operation']} gate/{record['gate']} {GATES['describe'](record)}",
                  file=sys.stderr)
        return int(bool(missing))
    return 0


if __name__ == "__main__":
    sys.exit(main())
