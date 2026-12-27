#!/usr/bin/env python3
"""Compare fixed operation sequences across policy, Lean source and native checker.

Each edit is compiled again and run from the pinned initial state. A failing
sequence is reduced, then compared with the retained copy.
"""

import argparse
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EDITS = runpy.run_path(str(ROOT / "tests/operation-policy/edits.py"))
CORPUS = EDITS["CORPUS"]
ARTIFACTS = runpy.run_path(str(ROOT / "scripts/proofs/check-source-operation-artifacts.py"))
require, sha, replace = EDITS["require"], EDITS["sha"], EDITS["replace"]
SEQUENCES = HERE / "sequences.json"
FAILURES = HERE / "reduced-failures.json"
TRACES = HERE / "impact-traces.json"
# These rows are the policy side of the comparison. Review a change before updating the digest.
SEQUENCES_SHA256 = "ec2cf5954caaaae256f6aa2ad8c697813aed615f03f40f0024ea41d5910f9b3d"
PROFILE = EDITS["PROFILE"]
ESCROW = "examples/EligibilityEscrowComposition.lean"
LOG = ROOT / "build/experiments/operation-sequences-failure.log"
PRIVATE = "<private>"

MATCH = "match"
EQUIVALENT = "equivalent-variant"
POLICY = "policy-change"
IMPLEMENTATION = "implementation-change"
INFRASTRUCTURE = "infrastructure-error"


class Infrastructure(Exception):
    """A tool, fixture or output failed, so no behaviour was compared."""


# Policy side. These models follow the policy records and never read the contracts.


def claim_policy(initial, steps, digest):
    spent = set()
    for step in steps:
        campaign, secret = step["campaign"], step["secret"]
        node = digest("1", secret, campaign)
        for level in "01":
            pair = (node, step[f"sibling{level}"])
            node = digest("2", *(reversed(pair) if step[f"direction{level}"] else pair))
        nullifier = step["suppliedNullifier"]
        accepted = (
            node == step["root"] == initial["acceptedRoot"]
            and campaign == initial["campaignId"]
            and nullifier == digest("3", secret, campaign)
            and nullifier not in spent
        )
        if accepted:
            spent.add(nullifier)
        yield {
            "accepted": accepted,
            "nullifierSpent": nullifier in spent,
            "spentCount": str(len(spent)),
        }


def mint_policy(_initial, steps, _digest):
    supply = epoch = memos = 0
    for step in steps:
        value = int(step["value"])
        accepted = int(step["epoch"]) == epoch + 1 and supply + value < 2**128
        if accepted:
            supply, epoch, memos = supply + value, epoch + 1, memos + 1
        yield {
            "accepted": accepted,
            "supply": str(supply),
            "creditEpoch": str(epoch),
            "memos": str(memos),
        }


def escrow_policy(initial, steps, digest):
    used, locked, credited, payee = False, int(initial["locked"]), 0, "0"
    for step in steps:
        beneficiary, tag = step["beneficiary"], step["tag"]
        accepted = (
            digest("17", step["credential"], beneficiary) == tag == initial["eligibilityTag"]
            and beneficiary == initial["eligibleBeneficiary"]
            and digest(step["childOpening"], beneficiary, tag)
            == digest(step["opening"], beneficiary, tag)
            and not used
            and locked > 0
            and credited == 0
        )
        if accepted:
            used, locked, credited, payee = True, 0, locked, beneficiary
        yield {
            "accepted": accepted,
            "used": used,
            "locked": str(locked),
            "credited": str(credited),
            "payee": payee,
        }


MINT_ENTRY = EDITS["MINT_ENTRY"]


def drop_single_use_checks(text):
    for line in (
        '    assert eq(spent, false), "claim already spent"\n',
        '    assert eq(eq(funded, 0), false), "escrow has no funds"\n',
        '    assert eq(previousCredit, 0), "beneficiary already credited"\n',
    ):
        text = replace(line, "")(text)
    return text


def policy_edit(operation, name):
    """Reuse a source edit which the policy records already check."""
    row = next(row for row in EDITS["OPERATIONS"][operation]["edits"] if row["id"] == name)
    return row["files"][EDITS["OPERATIONS"][operation]["source"]]


# "traced" names the accepted and the refused step whose ledger instructions are pinned.
# "impossible" keeps the contract well formed but leaves no call which can succeed.
OPERATIONS = {
    "claim": {
        "source": EDITS["CLAIM"],
        "emit": ["ledger"],
        "policy": claim_policy,
        "entrypoints": [("PrivateClaim", "claim")],
        "traced": {"PrivateClaim.claim": (2, 5)},
        "edits": {
            "rename-ledger-local": (EQUIVALENT, policy_edit("claim", "rename-ledger-local")),
            "allow-second-claim": (IMPLEMENTATION, policy_edit("claim", "allow-second-claim")),
            "impossible": (
                IMPLEMENTATION,
                replace("eq(storedCampaign, campaign)", "eq(storedCampaign, add(campaign, 1))"),
            ),
        },
    },
    "mint": {
        "source": EDITS["TOKEN"],
        "emit": ["ledger", "witness"],
        "policy": mint_policy,
        "entrypoints": [("OpenZeppelinPort.ConfidentialToken", "mint")],
        "traced": {"OpenZeppelinPort.ConfidentialToken.mint": (1, 2)},
        "edits": {
            "rename-circuit-local": (EQUIVALENT, policy_edit("mint", "rename-circuit-local")),
            "forget-old-supply": (
                IMPLEMENTATION,
                replace("cast(UInt 128, add(oldSupply, value))", "value", *MINT_ENTRY),
            ),
            "impossible": (
                IMPLEMENTATION,
                replace("eq(isInitialized, true)", "eq(isInitialized, false)", *MINT_ENTRY),
            ),
        },
    },
    "escrow": {
        "source": ESCROW,
        "emit": ["ledger", "witness"],
        "policy": escrow_policy,
        "entrypoints": [("EligibilityRegistry", "authorize"), ("EscrowVault", "release")],
        "traced": {"EligibilityRegistry.authorize": (4, 2), "EscrowVault.release": (4, 5)},
        "edits": {
            "rename-ledger-local": (EQUIVALENT, EDITS["rename"]("previousCredit", "priorCredit")),
            "drop-single-use-checks": (IMPLEMENTATION, drop_single_use_checks),
            "impossible": (IMPLEMENTATION, replace("eq(spent, false)", "eq(spent, true)")),
        },
    },
}


TOKEN = "OpenZeppelinPort.ConfidentialToken"
# These calls have no policy record, so their rows are only compared between Lean and Rust. The
# fixed calls are in scripts/proofs/native/token_traces.rs. A step without a refused partner
# belongs to an entrypoint whose source has no condition.
TRACED = OPERATIONS | {
    "token": {
        "source": EDITS["TOKEN"],
        "emit": ["ledger", "witness"],
        "traced": {
            f"{TOKEN}.{entry}": steps
            for entry, steps in {
                "registerWithKey": (1, 2),
                "sweep": (5, 6),
                "transfer": (7, 8),
                "_move": (9, 10),
                "burn": (11, 12),
                "approve": (13, 14),
                "transferFrom": (15, 16),
                "burnFrom": (17, 18),
                "clearMemos": (19, 20),
                "totalSupply": (21, None),
                "isRegistered": (22, None),
                "balanceOf": (25, 26),
                "pendingOf": (28, 29),
                "allowance": (31, None),
                "computeAccountId": (33, None),
            }.items()
        },
    },
}
TRACED["token"]["entrypoints"] = [
    (TOKEN, call.rpartition(".")[2]) for call in TRACED["token"]["traced"]
]


def load(raw, pin):
    require(sha(raw) == pin, f"sequences_changed: {sha(raw)}")
    fixture = CORPUS["strict_json"](raw, "sequences")
    require(fixture["status"] == "unapproved candidate", "sequences_claim_approval")
    require(set(fixture["operations"]) == set(OPERATIONS), "sequence_operations")
    for name, row in fixture["operations"].items():
        rows = [step["expected"] for step in row["steps"]]
        require(rows == expect(fixture, name, inputs(row)), f"policy_model_differs: {name}")
        require(has_progress(rows), f"no_accepted_call: {name}")
        require(not all(item["accepted"] for item in rows), f"no_refusal: {name}")
    return fixture


def inputs(row):
    return [step["inputs"] for step in row["steps"]]


def digests(fixture):
    table = {tuple(row["words"]): row["digest"] for row in fixture["hashes"]}
    require(len(table) == len(fixture["hashes"]), "duplicate_hash_row")

    def digest(*words):
        require(words in table, f"hash_outside_fixture: {words}")
        return table[words]

    return digest


def expect(fixture, name, steps):
    initial = fixture["operations"][name]["initial"]
    return list(OPERATIONS[name]["policy"](initial, steps, digests(fixture)))


def has_progress(rows):
    """An impossible guard satisfies every statement about accepted calls."""
    return any(row["accepted"] for row in rows)


def check_coverage(contracts, inventory):
    """Every entrypoint must be listed as covered or named as not covered."""
    for contract, listed in contracts.items():
        require(contract in inventory, f"unknown_contract: {contract}")
        names = listed["covered"] + listed["notCovered"]
        require(len(names) == len(set(names)), f"duplicate_entrypoint: {contract}")
        omitted = sorted(set(inventory[contract]) - set(names))
        require(not omitted, f"omitted_entrypoint: {contract}: {', '.join(omitted)}")
        unknown = sorted(set(names) - set(inventory[contract]))
        require(not unknown, f"unknown_entrypoint: {contract}: {', '.join(unknown)}")


def check_trace(policy, trace, boundary):
    """Reject malformed output before treating a difference as behaviour."""
    valid = isinstance(trace, list) and len(trace) == len(policy)
    for expected, row in zip(policy, trace if valid else [], strict=False):
        valid = valid and isinstance(row, dict) and row.keys() == expected.keys()
        valid = valid and all(type(row[key]) is type(expected[key]) for key in expected)
    if not valid:
        raise Infrastructure(f"{boundary}: malformed trace")


def divergence(policy, observed):
    """Return the first step and field where any observed trace leaves the policy."""
    for boundary, trace in observed.items():
        check_trace(policy, trace, boundary)
    for index, expected in enumerate(policy):
        for field, value in expected.items():
            found = {boundary: trace[index][field] for boundary, trace in observed.items()}
            if any(item != value for item in found.values()):
                return {"step": index + 1, "field": field, "policy": value, **found}
    return None


def classify(reviewed, policy, observed, identity_changed):
    """Say which side moved. The reviewed rows are the pinned expectation."""
    require(len(reviewed) == len(policy), "policy_step_count")
    labels = [POLICY] if policy != reviewed else []
    if divergence(reviewed, observed):
        labels.append(IMPLEMENTATION)
    return labels or [EQUIVALENT if identity_changed else MATCH]


def reduce_sequence(steps, first, run):
    """Drop calls while the same field still leaves the policy.

    `run` takes several candidates at once and returns each one's divergence.
    """
    keep = list(range(first["step"]))
    while len(keep) > 1:
        shorter = [keep[:i] + keep[i + 1 :] for i in range(len(keep))]
        results = run([[steps[i] for i in candidate] for candidate in shorter])
        failing = [
            candidate[: found["step"]]
            for candidate, found in zip(shorter, results, strict=True)
            if found and found["field"] == first["field"]
        ]
        if not failing:
            break
        keep = failing[0]
    return keep


def trace_divergence(plan, native):
    """Return the first call and field where the Lean plan and the Rust checker differ."""
    require(len(plan) == len(native), "trace_step_count")
    for step, (left, right) in enumerate(zip(plan, native, strict=True), start=1):
        require([row["call"] for row in left] == [row["call"] for row in right], "trace_calls")
        for ours, theirs in zip(left, right, strict=True):
            for field in ("groups", "refusedBy", "at", "accepted"):
                if ours[field] != theirs[field]:
                    return {"step": step, "call": ours["call"], "field": field}
    return None


def pinned_traces(name, rows):
    """Select one accepted call of each entrypoint, and one refused call if there can be one."""
    pinned = []
    for call, steps in TRACED[name]["traced"].items():
        for step, accepted in zip(steps, (True, False), strict=True):
            if step is None:
                continue
            row = next(row for row in rows[step - 1] if row["call"] == call)
            require(row["accepted"] == accepted, f"traced_verdict: {call}: {step}")
            # Only this read publishes nothing to the ledger.
            silent = call == f"{TOKEN}.computeAccountId"
            require(
                row["groups"] == [] if silent else row["groups"], f"traced_groups: {call}: {step}"
            )
            pinned.append({"fixtureStep": step, **row})
    return pinned


def redact(step, private):
    return {key: PRIVATE if key in private else value for key, value in step.items()}


def tool(boundary, args, env, **options):
    """Run a tool. Its output may hold inputs, so keep it out of the report."""
    try:
        result = subprocess.run(
            args, env=env, capture_output=True, text=True, timeout=1800, **options
        )
    except (OSError, subprocess.SubprocessError, UnicodeError) as error:
        raise Infrastructure(f"{boundary}: did not run") from error
    if result.returncode:
        LOG.write_text(result.stdout + result.stderr)
        raise Infrastructure(f"{boundary}: exit {result.returncode}")
    return result.stdout


def parse(boundary, text, keys):
    try:
        value = json.loads(text)
    except ValueError as error:
        raise Infrastructure(f"{boundary}: invalid JSON") from error
    if not isinstance(value, dict) or value.keys() != keys:
        raise Infrastructure(f"{boundary}: unexpected report")
    return value


class Runner:
    def __init__(self, scratch, fixture):
        self.scratch, self.fixture = scratch, fixture
        self.count = 0
        script = "source scripts/noctium-dev-env.sh; env -0"
        raw = tool("environment", ["bash", "-c", script], os.environ, cwd=ROOT)
        env = dict(item.split("=", 1) for item in raw.split("\0") if item)
        env.pop("LEAN_SRC_PATH", None)
        env.pop("LEAN_PATH", None)
        self.env = env
        modules = ["Cli", "Compiler", "Frontend", "Semantics"]
        modules += ["Verification.GenericStateOps", "Verification.GenericStateEncoding"]
        tool("lake", ["lake", "build", *(f"Noctium.{name}" for name in modules)], env, cwd=ROOT)
        for name in ("LEAN_PATH", "PATH"):
            env[name] = tool("lake", ["lake", "env", "printenv", name], env, cwd=ROOT).strip()
        self.oleans = scratch / "oleans"
        for operation in OPERATIONS.values():
            self.compile(self.oleans, operation["source"], None)

    def compile(self, oleans, source, text):
        target = (oleans / source).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        text = text or (ROOT / source).read_text()
        result = CORPUS["compile_edited"](
            oleans, source, text, CORPUS["with_path"](oleans, self.env)
        )
        if result.returncode:
            LOG.write_text(result.stdout + result.stderr)
            raise Infrastructure(f"{source}: does not compile")

    def variant(self, name, edit):
        """Compile the contract, with one edit applied, and bind what it emits."""
        operation = TRACED[name]
        source = operation["source"]
        work = self.scratch / f"{name}-{edit or 'baseline'}"
        text = (ROOT / source).read_text()
        oleans = self.oleans
        if edit:
            text = operation["edits"][edit][1](text)
            CORPUS["overlay"](self.oleans, work / "oleans", self.env)
            oleans = work / "oleans"
            self.compile(oleans, source, text)
        tree = work / "tree"
        (tree / source).parent.mkdir(parents=True)
        (tree / source).write_text(text)
        emits = [word for kind in operation["emit"] for word in ("--emit", kind)]
        command = ["lean", "--run", str(ROOT / "NoctiumMain.lean"), "compile", source]
        command += ["--target", str(ROOT / PROFILE), *emits, "--output", "emitted"]
        env = CORPUS["with_path"](oleans, self.env)
        tool(f"{name} emission", command, env, cwd=tree)
        directory = tree / "emitted"
        return {
            "operation": name,
            "env": env,
            "artifacts": directory,
            "sourceSha256": sha(text.encode()),
            "artifactSha256": self.bind(name, directory),
        }

    def bind(self, name, directory):
        """Check each operation's files with the artifact verifier and return their digests."""
        profile = ROOT / PROFILE
        files = {}
        for contract, entrypoint in TRACED[name]["entrypoints"]:
            bound = ARTIFACTS["bind_operation"](
                directory, profile, sha(profile.read_bytes()), contract, entrypoint
            )
            for row in [bound["manifest"], *bound["artifacts"]]:
                files[row["file"]] = row["sha256"]
        return files

    def write_request(self, **request):
        self.count += 1
        path = self.scratch / f"request-{self.count}.json"
        path.write_text(json.dumps({"hashes": self.fixture["hashes"], **request}))
        return path

    def request(self, jobs, impact=False):
        rows = []
        for variant, steps in jobs:
            initial = self.fixture["operations"].get(variant["operation"], {}).get("initial")
            rows.append(
                {
                    "operation": variant["operation"],
                    "initial": initial,
                    "steps": steps,
                    "artifacts": str(variant["artifacts"]),
                    "impact": impact,
                }
            )
        return self.write_request(jobs=rows)

    def source(self, variant, sequences):
        """Run the Lean source entrypoints. Return their inventory and traces."""
        path = self.request([(variant, steps) for steps in sequences])
        command = ["lean", "--run", str(HERE / "Sequences.lean"), str(path)]
        output = tool("source", command, variant["env"], cwd=ROOT)
        report = parse("source", output, {"entrypoints", "traces"})
        return report["entrypoints"], report["traces"]

    def plan(self, variant, native, calls):
        """Evaluate the compiled plan in Lean for the calls that the native run made."""
        name = variant["operation"]
        job = {
            "operation": name,
            "initial": self.fixture["operations"].get(name, {}).get("initial"),
            "registration": native["registration"],
            "steps": calls,
        }
        path = self.write_request(jobs=[job], generator=native["generator"])
        command = ["lean", "--run", str(HERE / "Sequences.lean"), str(path)]
        output = tool("plan", command, variant["env"], cwd=ROOT)
        report = parse("plan", output, {"impact", "unconditional"})
        return report["impact"][0], report["unconditional"]

    def native(self, jobs):
        """Run the emitted files in the pinned Rust checker."""
        traces = self.native_report(self.request(jobs))["traces"]
        for row in (row for trace in traces for row in trace):
            require(row.pop("impact") == [], "unrequested_trace")
        return traces

    def native_report(self, request):
        harness = self.scratch / "harness"
        arguments = ["operation_sequences_native_trace", "--", "--ignored", "--exact"]
        if not harness.exists():
            harness.mkdir()
            os.environ.update({key: self.env[key] for key in ("PATH", "CARGO_TARGET_DIR")})
            os.environ.update({"CARGO_NET_OFFLINE": "true", **self.toolchain()})
            assurance = runpy.run_path(str(ROOT / "scripts/proofs/run-native-assurance.py"))
            if assurance["run"](harness, "confidential_token", False, ["--no-run", "--quiet"]):
                raise Infrastructure("native: harness does not build")
        command = ["cargo", "+1.100.0", "test", "--quiet", "--locked", "--offline"]
        command += ["--manifest-path", str(harness / "runtime/Cargo.toml")]
        command += ["--test", "confidential_token", *arguments]
        env = dict(self.env, NOCTIUM_SEQUENCE_REQUEST=str(request))
        output = tool("native", [*command, "--nocapture"], env, cwd=ROOT)
        lines = [line for line in output.splitlines() if line.startswith('{"')]
        if len(lines) != 1:
            raise Infrastructure("native: expected one report")
        return parse("native", lines[0], {"traces", "registration", "generator"})

    def toolchain(self):
        return {key: self.env[key] for key in ("CARGO_HOME", "RUSTUP_HOME") if key in self.env}

    def check_baseline(self, name, variant, inventory):
        """The unedited files must be the ones the candidate policy record names."""
        row = self.fixture["operations"][name]
        record = CORPUS["strict_json"]((ROOT / row["record"]).read_bytes(), "record")
        source = OPERATIONS[name]["source"]
        require(variant["sourceSha256"] == record["sourceSha256"][source], f"source_pin: {name}")
        for file, digest in variant["artifactSha256"].items():
            require(record["artifactSha256"][file] == digest, f"artifact_pin: {name}: {file}")
        check_coverage(row["contracts"], inventory)
        manifest = json.loads((variant["artifacts"] / "noctium.json").read_text())
        emitted = {
            contract["name"]: [entry["name"] for entry in contract["entrypoints"]]
            for contract in manifest["contracts"]
        }
        for contract in row["contracts"]:
            require(emitted[contract] == inventory[contract], f"emitted_inventory: {contract}")

    def reduce(self, variant, first, evaluate):
        name = variant["operation"]
        steps = inputs(self.fixture["operations"][name])

        def run(candidates):
            traces = evaluate(candidates)
            pairs = zip(candidates, traces, strict=True)
            return [divergence(expect(self.fixture, name, c), {"run": t}) for c, t in pairs]

        return reduce_sequence(steps, first, run)


def describe(fixture, baseline, variant, edit, first, keep, traces):
    """Build the public record of one reduced failure."""
    name = variant["operation"]
    row = fixture["operations"][name]
    steps = [inputs(row)[index] for index in keep]
    policy = expect(fixture, name, steps)
    changed = {
        file: digest
        for file, digest in variant["artifactSha256"].items()
        if baseline["artifactSha256"][file] != digest
    }
    return {
        "operation": row["operation"],
        "edit": edit,
        "source": OPERATIONS[name]["source"],
        "sourceSha256": {"reviewed": baseline["sourceSha256"], "edited": variant["sourceSha256"]},
        "editedArtifactSha256": changed,
        "sequencesSha256": SEQUENCES_SHA256,
        "initial": row["initial"],
        "fullSequence": {"steps": len(row["steps"]), "firstDivergence": first},
        "reducedSequence": [
            {
                "fixtureStep": index + 1,
                "inputs": redact(step, row["private"]),
                "policy": expected,
                "source": source,
                "native": native,
            }
            for index, step, expected, source, native in zip(
                keep, steps, policy, traces["source"], traces["native"], strict=True
            )
        ],
        "firstDivergence": divergence(policy, traces),
    }


def report_line(name, edit, labels, first):
    row = {"operation": name, "variant": edit, "classification": labels, "firstDivergence": first}
    print(json.dumps(row), flush=True)


def check_policy_control(fixture, name, traces):
    """Accept one refused call in the policy alone. The implementation has not moved."""
    reviewed = [step["expected"] for step in fixture["operations"][name]["steps"]]
    refused = max(i for i, row in enumerate(reviewed) if not row["accepted"])
    altered = [row | {"accepted": True} if i == refused else row for i, row in enumerate(reviewed)]
    labels = classify(reviewed, altered, traces, False)
    require(labels == [POLICY], f"policy_control: {name}: {labels}")
    report_line(name, "policy accepts a refused call", labels, divergence(altered, traces))


def check_traces(runner, variant):
    """Compare the ledger instructions of every call, then return the ones to pin."""
    name, row = variant["operation"], runner.fixture["operations"][variant["operation"]]
    steps, policy = inputs(row), [step["expected"] for step in row["steps"]]
    native = runner.native_report(runner.request([(variant, steps)], impact=True))
    trace = native["traces"][0]
    made = [row.pop("impact") for row in trace]
    require(not divergence(policy, {"native": trace}), f"traced_calls_differ: {name}")
    calls = [
        {"accepted": expected["accepted"], "initialized": True, "calls": asked_calls(rows)}
        for expected, rows in zip(policy, made, strict=True)
    ]
    for step, made_calls in zip(steps, calls, strict=True):
        for call in made_calls["calls"]:
            shared = call["inputs"].keys() & step.keys()
            require(all(call["inputs"][key] == step[key] for key in shared), f"trace_input: {name}")
    return compare_plan(runner, variant, native, calls, made)[0]


def check_token_traces(runner):
    """Compare every call of the fixed token run. It has no policy, so nothing else is judged."""
    name = "token"
    variant = runner.variant(name, None)
    present = {f"{TOKEN}.{entry}" for entry in runner.source(variant, [])[0][TOKEN]}
    pinned = {call for operation in TRACED.values() for call in operation["traced"]}
    require(present <= pinned, f"untraced_entrypoint: {sorted(present - pinned)}")
    native = runner.native_report(runner.request([(variant, [])], impact=True))
    calls = native["traces"][0]
    made = [row.pop("impact") for row in calls]
    for call, rows in zip(calls, made, strict=True):
        require(len(rows) == 1 and rows[0]["accepted"] == call["accepted"], "token_trace_verdict")
        call["calls"] = asked_calls(rows)
    pinned, unconditional = compare_plan(runner, variant, native, calls, made)
    traced = TRACED[name]["traced"]
    unrefused = {call for call, (_, refused) in traced.items() if refused is None}
    require(unrefused == {f"{TOKEN}.{entry}" for entry in unconditional}, "token_never_refused")
    return pinned


def asked_calls(rows):
    """Move the arguments of each call out of its row."""
    calls = [{key: row.pop(key) for key in ("contract", "entrypoint", "inputs")} for row in rows]
    for call, row in zip(calls, rows, strict=True):
        row["call"] = f"{call['contract']}.{call['entrypoint']}"
    return calls


def compare_plan(runner, variant, native, calls, made):
    """Evaluate the plan in Lean for each native call. Return the rows to pin, and the token
    entrypoints whose source has no condition."""
    name = variant["operation"]
    plan, unconditional = runner.plan(variant, native, calls)
    first = trace_divergence(plan, made)
    require(not first, f"trace_differs: {name}: {first}")
    summary = {"operation": name, "tracedCalls": sum(map(len, made)), "firstDivergence": first}
    print(json.dumps(summary), flush=True)
    pinned = {"artifactSha256": variant["artifactSha256"], "calls": pinned_traces(name, plan)}
    return pinned, unconditional


def check_operation(runner, name):
    """Return the reduced failures and the pinned traces for one operation."""
    fixture = runner.fixture
    operation, row = OPERATIONS[name], fixture["operations"][name]
    steps, policy = inputs(row), [step["expected"] for step in row["steps"]]
    names = [None, *operation["edits"]]
    variants = {edit: runner.variant(name, edit) for edit in names}
    source = {}
    for edit, variant in variants.items():
        inventory, traces = runner.source(variant, [steps])
        source[edit] = traces[0]
        if edit is None:
            runner.check_baseline(name, variant, inventory)
    traces = runner.native([(variants[edit], steps) for edit in names])
    native = dict(zip(names, traces, strict=True))

    failures = {}
    for edit, variant in variants.items():
        traces = {"source": source[edit], "native": native[edit]}
        first = divergence(policy, traces)
        changed = variant["sourceSha256"] != variants[None]["sourceSha256"]
        labels = classify(policy, policy, traces, changed)
        report_line(name, edit or "reviewed source", labels, first)
        expected = operation["edits"][edit][0] if edit else MATCH
        require(labels == [expected], f"unexpected_classification: {name}: {edit}: {labels}")
        accepting = [side for side, trace in traces.items() if has_progress(trace)]
        # An impossible guard refuses every call, so both sides must fail progress.
        progress = [] if edit == "impossible" else list(traces)
        require(accepting == progress, f"unexpected_progress: {name}: {edit}: {accepting}")
        if first and edit != "impossible":
            failures[name] = check_failure(runner, variants[None], variant, edit, first)
        if edit is None:
            check_policy_control(fixture, name, traces)
    check_infrastructure_controls(runner, variants[None])
    return failures, check_traces(runner, variants[None])


def check_failure(runner, baseline, variant, edit, first):
    """Reduce one failure, then confirm it natively along with every shorter sequence."""
    fixture, name = runner.fixture, variant["operation"]
    in_source = first["source"] != first["policy"]

    def evaluate(sequences):
        if in_source:
            return runner.source(variant, sequences)[1]
        return runner.native([(variant, steps) for steps in sequences])

    keep = runner.reduce(variant, first, evaluate)
    steps = inputs(fixture["operations"][name])
    shorter = [keep[:i] + keep[i + 1 :] for i in range(len(keep)) if len(keep) > 1]
    sequences = [[steps[i] for i in candidate] for candidate in [keep, *shorter]]
    source = runner.source(variant, sequences)[1]
    native = runner.native([(variant, sequence) for sequence in sequences])
    for sequence, lean_trace, native_trace in zip(
        sequences[1:], source[1:], native[1:], strict=True
    ):
        found = divergence(
            expect(fixture, name, sequence), {"source": lean_trace, "native": native_trace}
        )
        require(not found or found["field"] != first["field"], f"not_minimal: {name}: {found}")
    traces = {"source": source[0], "native": native[0]}
    return describe(fixture, baseline, variant, edit, first, keep, traces)


def check_infrastructure_controls(runner, variant):
    """A bad hash table must stop each side instead of looking like a refusal."""
    name, reviewed = variant["operation"], runner.fixture
    steps, hashes = inputs(reviewed["operations"][name]), reviewed["hashes"]
    wrong = [hashes[0] | {"digest": hashes[1]["digest"]}, *hashes[1:]]
    controls = {
        "wrong hash": (
            wrong,
            lambda: runner.native([(variant, steps)]),
            "fixture hash differs from the native hash",
        ),
    }
    # The Lean mint run uses stand-in arithmetic and reads no table.
    if name != "mint":
        controls["missing hashes"] = (
            [],
            lambda: runner.source(variant, [steps]),
            "hash request outside the fixture",
        )
    for label, (table, run, reason) in controls.items():
        runner.fixture = reviewed | {"hashes": table}
        try:
            run()
        except Infrastructure as error:
            require(reason in LOG.read_text(), f"infrastructure_control: {name}: {label}")
            LOG.unlink()
            report_line(name, label, [INFRASTRUCTURE], str(error))
        else:
            raise ValueError(f"infrastructure_accepted: {name}: {label}")
        finally:
            runner.fixture = reviewed


def retain(path, found, write, label):
    """Compare each operation with its retained copy, or replace that copy."""
    retained = json.loads(path.read_bytes()) if path.exists() else {}
    if write:
        path.write_text(json.dumps(retained | found, indent=2) + "\n")
        return
    for name, row in found.items():
        require(row == retained.get(name), f"{label}: {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", nargs="*", choices=[[], *TRACED], help="default: all")
    parser.add_argument("--traces", action="store_true", help="check only the ledger instructions")
    parser.add_argument("--write", action="store_true", help="replace the retained files")
    args = parser.parse_args()
    names = args.operation or list(TRACED)
    fixture = load(SEQUENCES.read_bytes(), SEQUENCES_SHA256)
    for name in names:
        if name in OPERATIONS:
            source = OPERATIONS[name]["source"]
            record = ROOT / fixture["operations"][name]["record"]
            pins = CORPUS["strict_json"](record.read_bytes(), "record")["sourceSha256"]
            require(sha((ROOT / source).read_bytes()) == pins.get(source), f"source_pin: {name}")
    base = ROOT / "build/experiments"
    base.mkdir(parents=True, exist_ok=True)
    failures, traces = {}, {}
    with tempfile.TemporaryDirectory(prefix="operation-sequences.", dir=base) as directory:
        runner = Runner(Path(directory), fixture)
        for name in names:
            if name == "token":
                traces[name] = check_token_traces(runner)
            elif args.traces:
                variant = runner.variant(name, None)
                runner.check_baseline(name, variant, runner.source(variant, [])[0])
                traces[name] = check_traces(runner, variant)
            else:
                found, traces[name] = check_operation(runner, name)
                failures |= found
    retain(TRACES, traces, args.write, "retained_trace_changed")
    if not args.traces:
        retain(FAILURES, failures, args.write, "retained_failure_changed")
    print("operation sequences: " + ", ".join(names) + " checked. No approval is recorded.")


if __name__ == "__main__":
    try:
        main()
    except Infrastructure as error:
        print(json.dumps({"classification": [INFRASTRUCTURE], "boundary": str(error)}))
        sys.exit(2)
    except (ValueError, KeyError, OSError) as error:
        sys.exit(f"operation sequences: {error}")
