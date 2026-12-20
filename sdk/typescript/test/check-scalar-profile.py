"""Compare both reviewed four-run projections to the fresh kernel replay report."""
import hashlib
import json
from pathlib import Path
import re
import runpy
import sys

from scalar_review import REVIEW, verify_review
from replay_corpus import (
    CALL_HOST_APPLICATION, CALL_HOST_NAME, CALL_HOST_RECOVERY, CRASH_APPLICATION, CRASH_NAME, CRASH_RECOVERY,
    MAP_CRASH_NAME, PROCESSOR_CRASH_NAME, NAMED_CRASH_NAME,
    FOLLOWUP_APPLICATION, FOLLOWUP_NAME, FOLLOWUP_RECOVERY,
    INTERRUPTED_APPLICATION, INTERRUPTED_NAME, INTERRUPTED_RECOVERY, PROCESS_NAME,
    HISTORICAL_RECOVERY_PIN, RETAINED_SCENARIO_NAMES, RETAINED_TARGET_APPLICATION, RETAINED_TARGET_NAME,
    STAGED_REFUSAL_APPLICATION, STAGED_REFUSAL_NAME, TRANSACTION_HOST_APPLICATION,
    TARGET_REUSE_APPLICATION, TARGET_REUSE_NAME, TARGET_REUSE_RECOVERY,
    TRANSACTION_HOST_NAME, TRANSACTION_HOST_RECOVERY, retained_build_scenario, retained_receipt_fields,
)
from replay_evidence import OPERATION_SHA256, PROFILE, STATE, height, valid_heads

ROOT = Path(__file__).resolve().parents[3]
SCALAR = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-scalar.py"))
RECORD = ROOT / "docs/development/sdk-scalar-localnet-2026-12-17.json"
REPLAY_PIN = "4a5d65e4ff215597e214799d7febb32ee684f77e6fa90dfd56cd61ab2842a257"
RECOVERY = ROOT / "docs/development/sdk-scalar-recovery-2026-12-17.json"
RECOVERY_PIN = "be3132a2257176d84efafe8ca923814a1c74268f0e87ecdaac1f020b9c29f9ef"
QUALIFICATION = ROOT / "docs/development/sdk-scalar-qualification-2026-12-18.json"
QUALIFICATION_PIN = "0ac423bae2026c4c7b8ba1db98671edbcdab429dd442bd849808be8b18e6e208"
HISTORICAL_APPLICATION_PIN = "9ecc8ccc4fd6be66614f1467a92c675fbc604d9db98faba1196aa760eb3cbccd"
HEAD_REPORTS = {
    NAMED_CRASH_NAME: "2f82ee5adafe75a23ecba1b60d1a6134f957d7c7d42c2f5e2dae9a75da7eac19",
    PROCESSOR_CRASH_NAME: "a77c06f13b9dd1a3489af0614f89889cc3bebeb45d2e564f0436fa22a2d758c3",
    MAP_CRASH_NAME: "ed58286e9e6ff19224e15d593cba4927516ce0b3f6ce7db500cb84f179080656",
    CRASH_NAME: "a60de6ec0f707d1c0e88e4e9a9fd2b52eec3a271a3ff3cb4232116377b8455c0",
    PROCESS_NAME: "bf506e341d09d51b78334a436436af8367148654d9bdb312e23654b88030edb1",
    INTERRUPTED_NAME: "bbac14b8786c8186ef034cb35036aea230ee67b6d8a26b892f8d646fdbc98bae",
    CALL_HOST_NAME: "5e192acd96b831e81877e4cfe2fe0c1ceb418151adf9e6f5e79917cd6f300fc8",
    FOLLOWUP_NAME: "af288b6ac3f15038f5975b1c0c00a6ee2efcdf4035c958f3fef0d69d3b85b1d0",
    TARGET_REUSE_NAME: "1b8ecbab1cdd13c6b7cfb2d92ec6538bb5fe045112d2adf76044eed0ce1e6634",
    TRANSACTION_HOST_NAME: "3a9c3d17478e7659b164065aa1d99d885216802824ff71d570eeb5d9428a3ef4",
    RETAINED_TARGET_NAME: "523e5efe0c9395c8aa4550a49370725eaa5f35a097a872ff6257f816c95fc562",
    STAGED_REFUSAL_NAME: "a17a4d9706d76a0ec015ed10e2822e5031ffcbebefa4b3e7c8970e87d9cdf56a",
    "recovery-repeat": "4b83c0baf82eaebafbd8b53f3a44277e0a98cfd4db13ba5a6678d1e98aad4050",
    "recovery-dispatch": "9a08c47972fe934fff1c03c13348cafdeca20d4a4487769e40b9a4ba9b40e469",
    "wallet-cancel": "ae316d9212dc0459335c36815f9540ea27405f3dc9360b3acafc956af047e0cb",
    "cell-reply": "41c622723e4aec37af27e46ed077412c12d136509beeb376710e656187e8869d",
    "unique-config": "828f5b39a759336854ce936c67bea50728bc6495a5fec68ad7c54eab6135747c",
    "terminal-node-crossed": "b1033e27c46d79833a71a4512ea073aad85080348af8595c11ceb2ce92aa105f",
    "read-guard": "c2ebaf906f038ddad932e42817fef2b757a2f1343d6f0711dbc75aa85931ef87",
    "bootstrap": "71a4160bd62d17fe49f831c72a23d817099bc09a396caf9288d22a1a9215ec55",
    "progress": "50f113fc45828f544efe023e5b51d67a77ebc982404a3311fac2f8ff54b1137b",
    "delayed": "6ee886bd030b44d23b91311ab01d82009b68a70696cddde1b821730db298ed9d",
    "audit": "a7952cb72f4daeed117576c5859886a3c09381e23cb1c16f4c961f969c862e53",
    "approval": "3d94c38681bca0afa455ffc9445cf0779bfeaad6552e95ae5dda41c44cbfb332",
    "terminal": "52cdd2c5b7bc9817197478752be23789b6c646fed216c660283a318ce317da36",
    "terminal-loss": "8ed759ad394a945731c6dd2bb6a9f8791b28ed40fb390effc7d7ef316996d0df",
    "commit": "31b6a20e6317d73bec1881d028d07b99bdc6bc061872aeaec4a40da8fbad1409",
    "digest": "df1a0766bab87e73fce5af05b20291409f54d5a66fcca2e74ffd75a744891525",
    "cancel": "f194957cac31f03175eab4a7507340def4cb01eabfe62d3d43b87b6ba879bbed",
    "retry": "a015b98ff782319b83c331bbc25b7aba5c1720450a36ab1ccec1bbc50d7bf835",
    "durable": "4dfb263286580b95bfa40e284b96bf5f426b92086daa340c93865eaee50087c1",
    "inclusion": "eb4b056ff4884994e19e4b4ea3f9f425063ec70162b52328b170e3749dc716d8",
    "journal-rejection": "af2484cfd708f430e91fe432436e6e9f191e831132ed8736c78bf4887b7c2e99",
    "terminal-crossed": "0e9b45815124967b8f626b5b2b96a72fd748ca9956102b48e6056229d529a309",
}
VERIFY = runpy.run_path(str(ROOT / "scripts/proofs/verify-proof-profile.py"))
REPORT_PIN = VERIFY["PINS"][SCALAR["OP"]][0]
require = SCALAR["require"]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def reviewed_policy(report):
    return verify_review(REVIEW.read_bytes(), report, REPORT_PIN, OPERATION_SHA256,
                         [REPLAY_PIN, RECOVERY_PIN])


def check(report_bytes, record_bytes, recovery_bytes):
    require(sha(record_bytes) == REPLAY_PIN, "unreviewed localnet projection")
    require(sha(recovery_bytes) == RECOVERY_PIN, "unreviewed recovery projection")
    require(sha(report_bytes) == REPORT_PIN, "unreviewed proof profile")
    report = json.loads(report_bytes)
    compare(report, json.loads(record_bytes))
    compare(report, json.loads(recovery_bytes), normal_height="9")
    return {"scope": "development-replay", "operation": SCALAR["OP"],
            "developmentReviewSha256": reviewed_policy(report),
            "proofProfileSha256": REPORT_PIN, "localnetProjectionSha256": REPLAY_PIN,
            "recoveryProjectionSha256": RECOVERY_PIN,
            "registrySha256": SCALAR["SDK"]["registry_pin"], "releaseApproved": False}


def check_live(directory, records):
    report = VERIFY["verify"](SCALAR["OP"], directory)
    compare(report, records, normal_height=None)
    return {"scope": "development-replay", "operation": SCALAR["OP"],
            "developmentReviewSha256": reviewed_policy(report),
            "proofProfileSha256": REPORT_PIN, "releaseApproved": False,
            "localnetProjectionSha256": sha((json.dumps(records, indent=2) + "\n").encode())}


def check_publication(directory, summary, records, *, terminated=False):
    """Reconstruct the permitted public summary from the audited receipt heights."""
    from replay_corpus import live_fields, verify_replay_node_adapter, verify_terminal_workers, REPLAY_BROWSER_ADAPTER
    from replay_graph import verify_live_graph

    fields = live_fields(summary)
    rows = replay_rows(summary["finalizedHeads"])
    require(json.dumps(rows) == json.dumps(records), "scenario differs from audited receipts")
    expected = check_live(directory, rows)
    if terminated:
        expected["nodeTerminatedAfterAcceptance"] = True
    build = summary["buildSha256"]
    verify_terminal_workers(build)
    verify_replay_node_adapter(build)
    check_qualification_inputs(build, rows[0]["operationProfile"]["bindingSha256"])
    verify_live_graph(build)
    require(build["browserAdapter"] == REPLAY_BROWSER_ADAPTER, "unexpected browser adapter")
    supplement = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-supplement.py"))["REPORT"]
    require(sha((directory / "sdk-supplement.json").read_bytes()) == supplement,
            "changed SDK supplement")
    expected.update(fields, finalizedHeads=summary["finalizedHeads"], buildSha256=build,
                    sdkSupplementSha256=supplement)
    for control in ("crossedApprovalsRefused", "preparedCancellationDurable",
                    "preparedProgressInterrupted", "committedProgressInterrupted",
                    "lostInitialPersistAcknowledgementRecovered", "lostPrivateCommitAcknowledgementRecovered",
                    "lostTerminalPersistAcknowledgementRecovered", "staleJournalRevisionRejected",
                    "stalePrivateRevisionRejected", "stagedWitnessRefused", "stagedWitnessCancelled",
                    "recoveredTargetReused", "followupCommitted"):
        expected[control + "OnBothHosts"] = True
    require(json.dumps(summary, sort_keys=True) == json.dumps(expected, sort_keys=True),
            "unexpected live SDK summary")


def replay_rows(heads):
    # Reconstruct only the variable fields of the pinned public projection.
    rows = json.loads(RECORD.read_bytes())
    require(set(heads) == {"normal", "dropped"}, "missing replay scenario")
    for row, scenario in zip(rows, ("normal", "dropped"), strict=True):
        hosts = heads[scenario]
        require(set(hosts) == {"node", "browser"}, "missing replay host")
        for host, values in hosts.items():
            require(type(values) is list and len(values) == 3 and
                    valid_heads(*values, scenario == "dropped"), "wrong receipt heights")
            row[host + "FinalizedHeight"] = values[0]
    return rows


def head_report(name):
    if name in {CALL_HOST_NAME, INTERRUPTED_NAME, PROCESS_NAME, CRASH_NAME, MAP_CRASH_NAME, PROCESSOR_CRASH_NAME, NAMED_CRASH_NAME}:
        return (QUALIFICATION.parent / f"sdk-scalar-{name}-2026-12-20.json").read_bytes()
    december_19_reports = {
        STAGED_REFUSAL_NAME, RETAINED_TARGET_NAME, TRANSACTION_HOST_NAME, TARGET_REUSE_NAME, FOLLOWUP_NAME,
    }
    date = "2026-12-19" if name in december_19_reports else "2026-12-18"
    return (QUALIFICATION.parent / f"sdk-scalar-{name}-{date}.json").read_bytes()


def check_qualification_inputs(build, binding_sha256, historical=False, *, name=None):
    if not historical:
        application_sha256 = sha((ROOT / "sdk/typescript/test/proof/app.ts").read_bytes())
        recovery_sha256 = sha((ROOT / "sdk/typescript/test/proof/recover.ts").read_bytes())
    elif name in {CRASH_NAME, MAP_CRASH_NAME, PROCESSOR_CRASH_NAME, NAMED_CRASH_NAME}:
        application_sha256 = CRASH_APPLICATION
        recovery_sha256 = CRASH_RECOVERY
    elif name in {INTERRUPTED_NAME, PROCESS_NAME}:
        application_sha256 = INTERRUPTED_APPLICATION
        recovery_sha256 = INTERRUPTED_RECOVERY
    elif name == CALL_HOST_NAME:
        application_sha256 = CALL_HOST_APPLICATION
        recovery_sha256 = CALL_HOST_RECOVERY
    elif name == FOLLOWUP_NAME:
        application_sha256 = FOLLOWUP_APPLICATION
        recovery_sha256 = FOLLOWUP_RECOVERY
    elif name == TARGET_REUSE_NAME:
        application_sha256 = TARGET_REUSE_APPLICATION
        recovery_sha256 = TARGET_REUSE_RECOVERY
    elif name == TRANSACTION_HOST_NAME:
        application_sha256 = TRANSACTION_HOST_APPLICATION
        recovery_sha256 = TRANSACTION_HOST_RECOVERY
    else:
        recovery_sha256 = HISTORICAL_RECOVERY_PIN
        application_sha256 = {
            RETAINED_TARGET_NAME: RETAINED_TARGET_APPLICATION,
            STAGED_REFUSAL_NAME: STAGED_REFUSAL_APPLICATION,
        }.get(name, HISTORICAL_APPLICATION_PIN)
    require(build["binding"] == binding_sha256 and
            build["application"] == application_sha256 and
            build["recovery"] == recovery_sha256,
            "changed qualification inputs")


K7_COMPARISON = ROOT / "docs/development/sdk-k7-rust-comparison-2026-12-18.json"
K7_COMPARISON_PIN = "73c9d94e919d0846c30f024ab96b097b1dcc923f9483984bd9a6cc3004fa433a"
K7_REPORTS = {
    NAMED_CRASH_NAME: (ROOT / "docs/development/sdk-k7-named-crash-2026-12-20.json",
                       "c86ba6372fd8baf8c7448753d7a996bee3040a0863a4f8c1f0ee807fb46ca0cf"),
    PROCESSOR_CRASH_NAME: (ROOT / "docs/development/sdk-k7-processor-crash-2026-12-20.json",
                           "83191cb878e06edfc2f8dc5272eb5ee9b49c663719e30edd9e0569d700a61b75"),
    MAP_CRASH_NAME: (ROOT / "docs/development/sdk-k7-map-crash-2026-12-20.json",
                     "9b71817f315e28e05f0611df80b5faeb494ec44495c53dab33379310dc54c160"),
    CRASH_NAME: (ROOT / "docs/development/sdk-k7-crash-2026-12-20.json",
                 "5230987a3e880d02857568f333f5f229b20cd2cad712755375498ef9c256321c"),
    PROCESS_NAME: (ROOT / "docs/development/sdk-k7-process-2026-12-20.json",
                   "c5b2b9764e878a3c8677d3d382c8c3287efa6a8d8d785351cf14ab3162223002"),
    INTERRUPTED_NAME: (ROOT / "docs/development/sdk-k7-interrupted-2026-12-20.json",
                       "1998a8b1ab3ba9de4054b1e0e279b49257097831c2c1368b61a3a5f6b32d2aba"),
    CALL_HOST_NAME: (ROOT / "docs/development/sdk-k7-call-host-2026-12-20.json",
                     "4cb361f6e03bf89e4b000bacf02f6c888c228d25084f532fd4f6bef64fe2cc64"),
    FOLLOWUP_NAME: (ROOT / "docs/development/sdk-k7-followup-2026-12-19.json",
                    "58589461180208a034dbe557f90131df81c015df6c168b3e9de30b96245c130c"),
    TARGET_REUSE_NAME: (ROOT / "docs/development/sdk-k7-target-reuse-2026-12-19.json",
                        "ec8c2629bdfe51e9b15f46603d45fb28abb9346b697b99676365da2f708149d2"),
    TRANSACTION_HOST_NAME: (ROOT / "docs/development/sdk-k7-transaction-host-2026-12-19.json",
                            "538827801cf2e5e365a0717c2cd6b57a315f13d0f04d4eb3c26270bfde3971cc"),
    RETAINED_TARGET_NAME: (ROOT / "docs/development/sdk-k7-retained-target-2026-12-19.json",
                           "478355db1babc2c53232aed357eb8f18cb208bf74aa03c9d1e75c65ccc0e3f4b"),
    STAGED_REFUSAL_NAME: (ROOT / "docs/development/sdk-k7-staged-refusal-2026-12-19.json",
                          "561a4bb6fbec0bba202ec80b5a318f31db5c2662e74f3ae8bb2f10b030e9a040"),
    "recovery-dispatch": (ROOT / "docs/development/sdk-k7-recovery-dispatch-2026-12-18.json",
                          "5ff13b83f168c0a279cac1514a45a154db527a3db5563d3e2f4e374c14f6e526"),
    "wallet-cancel": (ROOT / "docs/development/sdk-k7-wallet-cancel-2026-12-18.json",
                      "dd3663619583237a03828c620180f491c6cb66e0393ef08e99f2f1efee34137d"),
    "unique-config": (K7_COMPARISON, K7_COMPARISON_PIN),
    "cell-reply": (ROOT / "docs/development/sdk-k7-cell-reply-2026-12-18.json",
                   "ea22515d44c72104a40117e57d192d37c76bed7f05d9e38ddbf86f77683dc717"),
}
K7_SHARED_INPUTS = {
    "archiveSha256": "archive", "applicationSha256": "application", "bindingSha256": "binding",
    "fixtureSha256": "fixture", "nativeRuntimeSha256": "nativeRuntime", "addonSha256": "nodeAddon",
    "wasmSha256": "wasm", "parametersSha256": "proofParameters",
}


def check_k7_outcomes(comparison):
    """Keep the qualification criteria independent of each retained file digest."""
    expected = {
        "callbacksPerHost": 5, "matchingTranscriptFields": 20, "publicStatementFields": 22,
        "duplicateVerdictKeysRejected": 2, "individuallyCrossedHeadersRejected": 2,
        "intentEnvelopeChangesRejectedPerHost": 4, "crossedStatementRejected": True,
        "pendingCancellation": True, "staleReplyRejected": True,
    }
    require(type(comparison) is dict and comparison.keys() == {
        *expected, *K7_SHARED_INPUTS, "manifestSha256", "publicIntents", "rustIntentSha256",
    }, "unexpected K7 comparison fields")
    require(comparison["manifestSha256"] == json.loads(RECORD.read_bytes())[0]["operationProfile"]["manifestSha256"],
            "unexpected K7 manifest")
    for field, value in expected.items():
        actual = comparison.get(field)
        require(type(actual) is type(value) and actual == value, "unexpected K7 outcome: " + field)
    hosts = comparison.get("publicIntents")
    require(isinstance(hosts, dict) and set(hosts) == {"node", "chrome"}, "unexpected K7 hosts")
    intents = [*hosts.values(), comparison.get("rustIntentSha256")]
    require(all(isinstance(v, str) and re.fullmatch("[0-9a-f]{64}", v) for v in intents)
            and len(set(intents)) == 3, "expected distinct K7 proof intents")


def check_k7_comparison(build, raw, name="unique-config"):
    """Join only build inputs. The three offline intents are independent of ledger receipts."""
    require(sha(raw) == K7_REPORTS[name][1], "unreviewed K7 proof comparison")
    comparison = json.loads(raw)
    check_k7_outcomes(comparison)
    for field, key in K7_SHARED_INPUTS.items():
        require(comparison[field] == build.get(key), "different K7 comparison input: " + key)
    # Separate ledger runs may share every K7 input. Bind the selected build
    # to its own reviewed ledger record, independently of offline proof inputs.
    if name in RETAINED_SCENARIO_NAMES:
        require(retained_build_scenario(build)[0] == name, "different K7 comparison input: ledger build")


def check_qualification(directory, raw, name=None):
    pin = QUALIFICATION_PIN if name is None else HEAD_REPORTS.get(name)
    require(sha(raw) == pin, "unreviewed SDK qualification")
    summary = json.loads(raw)
    if name == "recovery-repeat":
        # Separate ledger run, same reviewed build and offline proof comparison.
        # Authenticate the run-specific bytes before selecting the shared policy.
        name = "recovery-dispatch"
    build = summary["buildSha256"]
    if name in K7_REPORTS:
        check_k7_comparison(build, K7_REPORTS[name][0].read_bytes(), name)
    rows = json.loads(RECORD.read_bytes()) if name is None else replay_rows(summary["finalizedHeads"])
    expected = check_live(directory, rows)
    if name is not None:
        expected["finalizedHeads"] = summary["finalizedHeads"]
    if name in {"retry", "cancel", "digest"}:
        expected["lostInitialPersistAcknowledgementRecoveredOnBothHosts"] = True
        # Archived recovery drivers from fd045ecf predate loss of the CAS response.
        require(build["nodeWorker"] == "ccd6cdfc6af5904dd25f40507ba94b35557d7bb208999eca1439ffa19f17649f" and
                build["browserWorker"] == "72b2f5f73172f13cde923d226e21d48849c4774c5b0a5ff581d2b0854cf14399" and
                build["fixture"] == sha((ROOT / "sdk/typescript/test/proof/k7.mjs").read_bytes()),
                "changed historical retry driver")
    if name in {"commit", "terminal"}:
        expected["lostInitialPersistAcknowledgementRecoveredOnBothHosts"] = True
        expected["lostPrivateCommitAcknowledgementRecoveredOnBothHosts"] = True
        if name == "commit":
            # d92fac04 checked private writes, before the terminal journal assertions.
            require(build["nodeWorker"] == "81e9ce07813febe344e488447b1fdf56e535986ce3512a11d2a1610087d07d5f",
                    "changed private commit driver")
        else:
            require(build["nodeWorker"] == "b177ba79c84360fd31fac6a5f46a2723e2d82ecb263a6ab2b02b46faab724916" and
                    build["browserAdapter"] == "1e97ebb5c9a3030f9f8cd86a971d1e5a2dad154815d141bcb60d87700de59840",
                    "changed terminal replay inputs")
        require(build["browserWorker"] == "34a1da574a6353e1478573f0afdc027fbdd34ffd6bdbc2d3ef4bf382c257b28a" and
                build["fixture"] == sha((ROOT / "sdk/typescript/test/proof/k7.mjs").read_bytes()),
                "changed historical private commit driver")
    if name == "approval" or name in RETAINED_SCENARIO_NAMES - {
        TRANSACTION_HOST_NAME, TARGET_REUSE_NAME, FOLLOWUP_NAME, CALL_HOST_NAME,
        INTERRUPTED_NAME, PROCESS_NAME, CRASH_NAME, MAP_CRASH_NAME, PROCESSOR_CRASH_NAME, NAMED_CRASH_NAME,
    }:
        expected.update(crossedApprovalsRefusedOnBothHosts=True, preparedCancellationDurableOnBothHosts=True,
                        lostInitialPersistAcknowledgementRecoveredOnBothHosts=True,
                        lostPrivateCommitAcknowledgementRecoveredOnBothHosts=True)
    if name in RETAINED_SCENARIO_NAMES:
        expected.update(retained_receipt_fields(summary, expected=name))
    if name == "approval":
        require(build["archive"] == "ebcf0635a38d20bfc2ceda70bdca3cbd58b5d66c486169c40aded234ec7f5225" and
                build["nodeWorker"] == "87e122ed8eef8d9cad24b9bc41ae5b57691ecaf3afdd0ed502ce6522e1d9b3f8" and
                build["browserWorker"] == "d08a651d93d7074d97d54ca17ea04d99603df70dcf6609aa66688874929c2ad9" and
                build["nodeAdapter"] == "e966473fd65620494b41a13022a24caf71e625decd5a6337ea0ed6e07fb47ac4" and
                build["transactionCore"] == "54ef28a356db5d22bb9800a33e0c900ffec04fcff2f3255bee679ca5e5dceeb4" and
                build["browserAdapter"] == "24f8169b2a610f2945678f3c7a0610a7054ad0933b653d077fa40faf90e6cd62" and
                build["fixture"] == sha((ROOT / "sdk/typescript/test/proof/k7.mjs").read_bytes()),
                "changed approval replay inputs")
    check_qualification_inputs(build, rows[0]["operationProfile"]["bindingSha256"], historical=True, name=name)
    expected["buildSha256"] = build
    if name not in {
        TRANSACTION_HOST_NAME, TARGET_REUSE_NAME, FOLLOWUP_NAME, CALL_HOST_NAME,
        INTERRUPTED_NAME, PROCESS_NAME, CRASH_NAME, MAP_CRASH_NAME, PROCESSOR_CRASH_NAME, NAMED_CRASH_NAME,
    }:
        expected["stalePrivateRevisionRejectedOnBothHosts"] = True
    require(json.dumps(summary, sort_keys=True) == json.dumps(expected, sort_keys=True),
            "wrong SDK qualification")
    return pin


def check_operation(report, op):
    require(report["operation"] == op["operation"] == SCALAR["OP"] and
            report["profile"]["sha256"] == op["targetSha256"], "wrong operation or target")
    roles = SCALAR["ROLES"] + SCALAR["NATIVE_ROLES"]
    require([r["role"] for r in report["roles"]] == [r["role"] for r in roles], "missing role")
    for row in report["roles"]:
        pins = row["provenance"]
        artifacts = pins["artifactSha256"]
        require(pins["relatedEvidenceSha256"]["sdk-registry.json"] == op["registrySha256"] and
                pins["sourceSha256"]["tests/WitnessSource.lean"] == op["sourceSha256"] and
                artifacts["noctium.json"] == op["metadataSha256"] and
                artifacts["bindings/typescript/" + SCALAR["OP"] + ".ts"] == op["bindingSha256"] and
                artifacts[SCALAR["OP"] + ".impact.json"] == op["planSha256"], "crossed SDK identity")


def compare(report, records, normal_height="8"):
    require(len(records) == 2, "expected normal and dropped acknowledgement scenarios")
    for record, drop in zip(records, (False, True)):
        require(set(record) == {"operationProfile", "profile", "manifestSha256", "recovered",
                                "droppedAcknowledgement", "privateCommitsPerCall",
                                "nodeFinalizedHeight", "browserFinalizedHeight", "contractStateSha256"},
                "unexpected public field")
        op = record["operationProfile"]
        native, browser = height(record["nodeFinalizedHeight"]), height(record["browserFinalizedHeight"])
        # Independent ledgers need not finalize at the same height. Historical
        # projections must still match their reviewed block numbers exactly.
        if normal_height is not None:
            require(native == browser == ("8" if drop else normal_height), "wrong localnet outcome")
        require(sha(json.dumps(op, separators=(",", ":")).encode()) == OPERATION_SHA256,
                "unexpected K7 operation")
        require(record["profile"] == PROFILE == report["profile"]["name"] and
                record["manifestSha256"] == op["manifestSha256"] and record["recovered"] is True and
                record["droppedAcknowledgement"] is drop and type(record["privateCommitsPerCall"]) is int and
                record["privateCommitsPerCall"] == 1 and
                record["contractStateSha256"] == STATE, "wrong localnet outcome")
        check_operation(report, op)


if __name__ == "__main__":
    directory = Path(sys.argv[1])
    qualification = check_qualification(directory, QUALIFICATION.read_bytes())
    reports = {name: check_qualification(directory, head_report(name), name) for name in HEAD_REPORTS}
    result = check((directory / "proof-profile.json").read_bytes(), RECORD.read_bytes(), RECOVERY.read_bytes())
    print(json.dumps(dict(result, qualificationSha256=qualification, headReports=reports), sort_keys=True))
