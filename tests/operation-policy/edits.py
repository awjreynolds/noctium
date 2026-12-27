#!/usr/bin/env python3
"""Replay a candidate policy record, then replay it after source edits.

A behaviour-preserving edit must keep every behavioural field of the record.
A behaviour change must break a cited proof and change the public call trace.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import copy
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CORPUS = runpy.run_path(str(ROOT / "tests/proof-corpus/corpus.py"))
require, sha, lean = CORPUS["require"], CORPUS["sha"], CORPUS["lean"]
PROFILE = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
CLAIM = "examples/PrivateClaim.lean"
TOKEN = "examples/openzeppelin/ConfidentialToken.lean"
STAGES = ("sources", "artifacts", "models")


def section(text, start, end):
    first = text.index(start)
    last = text.index(end, first)
    return text[:first], text[first:last], text[last:]


def rename(old, new, start=None, end=None):
    def apply(text):
        before, body, after = section(text, start, end) if start else ("", text, "")
        require(re.search(rf"\b{new}\b", body) is None, f"edit_name_in_use: {new}")
        body, count = re.subn(rf"\b{old}\b", new, body)
        require(count > 1, f"edit_site_changed: {old}")
        return before + body + after

    return apply


def rename_quoted(old, new):
    def apply(text):
        text, count = re.subn(rf'"(%input_)?{old}"', lambda match: f'"{match[1] or ""}{new}"', text)
        require(count > 0, f"edit_site_changed: {old}")
        return text

    return apply


def replace(old, new, start=None, end=None):
    def apply(text):
        before, body, after = section(text, start, end) if start else ("", text, "")
        require(body.count(old) == 1, f"edit_site_changed: {old.strip()}")
        return before + body.replace(old, new) + after

    return apply


MINT_CIRCUIT = ("noctium_witness_circuit creditPending", "noctium_witness_circuit sweepPending")
MINT_ENTRY = ("  entry mint uses", "  entry sweep uses")
# "artifacts" and "models" give the exact digests a preserving edit changes, besides its sources.
# "breaks" names the first theorem which must reject a behaviour change.
OPERATIONS = {
    "claim": {
        "record": "docs/development/private-claim-policy-candidate.json",
        "source": CLAIM,
        "emit": ["ledger"],
        "prefix": "PrivateClaim.claim",
        "trace": [
            "scripts/proofs/PrivateClaimReplay.lean",
            "tests/fixtures/private-claim-replay.json",
        ],
        "expectedTrace": [{"accepted": True, "spent": True}, {"accepted": False, "spent": True}],
        "edits": [
            {
                "id": "rename-circuit-local",
                "files": {CLAIM: rename("leaf", "claimLeaf")},
                "artifacts": [],
                "models": 0,
            },
            # The proof files quote this name and its native wire. The policy file does not change.
            {
                "id": "rename-ledger-local",
                "files": {CLAIM: rename("storedRoot", "ledgerRoot")}
                | {
                    f"proofs/PrivateClaim{part}.lean": rename_quoted("storedRoot", "ledgerRoot")
                    for part in ("", "NativeState")
                },
                "artifacts": [
                    "PrivateClaim.claim.impact.json",
                    "PrivateClaim.claim.zkir",
                    "noctium.json",
                ],
                "models": 6,
            },
            {
                "id": "allow-second-claim",
                "files": {CLAIM: replace('    assert missing(spent[nullifier]), "nullifier already spent"\n', "")},
                "breaks": "effects_reject_recorded",
            },
        ],
    },
    "mint": {
        "record": "docs/development/confidential-token-mint-policy-candidate.json",
        "source": TOKEN,
        "emit": ["ledger", "witness"],
        "prefix": "OpenZeppelinPort.ConfidentialToken.mint",
        "trace": ["tests/operation-policy/MintTrace.lean"],
        "expectedTrace": [
            ["accepted", "14", ["3", "9", "17", "26"], "1"],
            ["accepted", "20", ["5", "13", "33", "52"], "2"],
            ["state transition guard failed", "14", ["3", "9", "17", "26"], "1"],
            ["state transition guard failed", "14", ["3", "9", "17", "26"], "1"],
            [
                "scalar conversion exceeds unsigned bound",
                str(2**128 - 1),
                ["1", "5", "3", "4"],
                "0",
            ],
        ],
        "edits": [
            {
                "id": "rename-circuit-local",
                "files": {TOKEN: rename("valuePoint", "amountPoint", *MINT_CIRCUIT)},
                "artifacts": ["OpenZeppelinPort.ConfidentialToken.mint.witness.control.json"],
                "models": 0,
            },
            # Keep the line count: the mint proofs also pin the source line of the supply write.
            {
                "id": "skip-epoch-check",
                "files": {
                    TOKEN: replace(
                        'assert eq(actualEpoch, epoch), "epoch changed"', 'assert eq(epoch, epoch), "epoch changed"', *MINT_ENTRY
                    )
                },
                "breaks": "mint_run_stale_epoch",
            },
        ],
    },
}


def roots(record):
    return [row["declaration"] for row in record["evidence"]["roots"]]


def validate(record, operation):
    """Check the fields which need no Lean run."""
    require(
        record["schemaVersion"] == 1 and record["status"] == "unapproved candidate", "record_status"
    )
    require(
        record["independentPolicyReviewVerified"] is False and record["releaseApproved"] is False,
        "record_claims_approval",
    )
    text = json.dumps(record).lower()
    for claim in ("reviewedby", "reviewer", "signoff", "sign-off", "approvedby"):
        require(claim not in text, f"record_claims_review: {claim}")
    require(
        record["operation"] == record["scope"]["operation"]["name"] == operation["prefix"],
        "record_operation",
    )
    for key in (
        "intendedBehaviour",
        "admittedInputs",
        "enabledWhen",
        "allowedTransitions",
        "refusedTransitions",
        "observers",
        "exclusions",
    ):
        require(record["scope"][key], f"record_missing: {key}")
    require(
        record["assumptions"] and record["openQuestions"],
        "record_missing: assumptions or questions",
    )
    names = roots(record)
    require(names and len(names) == len(set(names)), "record_roots")
    require(
        {row["kind"] for row in record["evidence"]["roots"]} == {"universal", "example"},
        "record_root_kinds",
    )
    require(
        all(set(row["axioms"]) <= set(CORPUS["AXIOMS"]) for row in record["evidence"]["roots"]),
        "record_axioms",
    )
    require(operation["source"] in record["sourceSha256"], "record_source_missing")
    for name, pin in record["sourceSha256"].items():
        require(sha((ROOT / name).read_bytes()) == pin, f"record_source_changed: {name}")
    require(
        sha((ROOT / PROFILE).read_bytes()) == record["targetProfileSha256"], "record_target_changed"
    )


def flatten(value, path=()):
    if isinstance(value, dict):
        return {
            key: item
            for name, child in value.items()
            for key, item in flatten(child, (*path, name)).items()
        }
    return {path: value}


def indexed(record):
    record = copy.deepcopy(record)
    record["evidence"]["roots"] = {
        row["declaration"]: row | {"position": place}
        for place, row in enumerate(record["evidence"]["roots"])
    }
    return flatten(record)


def changed_fields(before, after):
    """Group identity changes. Any other difference is a behavioural change."""
    old, new = indexed(before), indexed(after)
    groups = {stage: [] for stage in STAGES}
    for path in sorted(old.keys() | new.keys()):
        if path in old and path in new and json.dumps(old[path]) == json.dumps(new[path]):
            continue
        same_key = path in old and path in new
        if same_key and path[0] == "sourceSha256":
            groups["sources"].append(path[1])
        elif same_key and path[0] == "artifactSha256":
            groups["artifacts"].append(path[1])
        elif same_key and path[:2] == ("evidence", "roots") and path[-1] == "modelSha256":
            groups["models"].append(path[2])
        else:
            raise ValueError("behavioural_statement_changed: " + ".".join(path))
    return groups


class BrokenProof(ValueError):
    def __init__(self, module, declarations):
        super().__init__(f"{module}: {', '.join(sorted(declarations))}")
        self.declarations = declarations


def broken_declarations(module, text, log):
    pattern = re.compile(r"^(?:private )?(?:theorem|def) (\S+)", re.MULTILINE)
    starts = [
        (text.count("\n", 0, match.start()) + 1, match[1]) for match in pattern.finditer(text)
    ]
    errors = [
        int(line)
        for line in re.findall(rf"^{re.escape(module)}:(\d+):\d+: error", log, re.MULTILINE)
    ]
    # An error above the first declaration is an import failure, not a broken proof.
    return {
        max(start for start in starts if start[0] <= line)[1]
        for line in errors
        if starts and line >= starts[0][0]
    }


def compile_module(work, module, text, env):
    result = CORPUS["compile_edited"](work / "oleans", module, text, env)
    if result.returncode:
        declarations = broken_declarations(module, text, result.stdout + result.stderr)
        require(
            declarations,
            f"edited module failed to load: {module}: {(result.stdout + result.stderr)[-2000:]}",
        )
        raise BrokenProof(module, declarations)


def compile_proofs(work, dependencies, files, env):
    """Compile the edited modules and everything which imports them."""
    jobs = int(os.environ.get("NOCTIUM_PROOF_JOBS", "1"))
    futures = {}

    def build(module):
        for name in dependencies[module]:
            if name in futures:
                futures[name].result()
        compile_module(work, module, files.get(module) or (ROOT / module).read_text(), env)

    with ThreadPoolExecutor(jobs) as pool:
        for module, imports in dependencies.items():
            if module in files or any(name in futures for name in imports):
                futures[module] = pool.submit(build, module)
    for future in futures.values():
        future.result()


class Replay:
    def __init__(self, name, scratch):
        self.operation = OPERATIONS[name]
        self.record = CORPUS["strict_json"](
            (ROOT / self.operation["record"]).read_bytes(), "record"
        )
        self.modules = self.record["evidence"]["modules"]
        self.scratch = scratch
        self.env = CORPUS["prepare"](scratch, self.modules)
        self.dependencies, self.digests = json.loads((scratch / "local-inputs.json").read_text())

    def emit(self, work, files, env):
        tree, source = work / "tree", self.operation["source"]
        (tree / source).parent.mkdir(parents=True)
        (tree / source).write_text(files.get(source) or (ROOT / source).read_text())
        emits = [word for kind in self.operation["emit"] for word in ("--emit", kind)]
        result = subprocess.run(
            [
                "lean",
                "--run",
                str(ROOT / "NoctiumMain.lean"),
                "compile",
                source,
                "--target",
                str(ROOT / PROFILE),
                *emits,
                "--output",
                "emitted",
            ],
            cwd=tree,
            env=env,
            capture_output=True,
            text=True,
            timeout=900,
        )
        require(
            result.returncode == 0, f"edited contract does not compile: {result.stderr[-2000:]}"
        )
        return {
            path.name: sha(path.read_bytes())
            for path in sorted((tree / "emitted").iterdir())
            if path.name == "noctium.json" or path.name.startswith(self.operation["prefix"] + ".")
        }

    def trace(self, env):
        return json.loads(lean(["lean", "--run", *self.operation["trace"]], env))

    def regenerate(self, name, files):
        """Rebuild every identity in the record from the edited files."""
        work = self.scratch / name
        work.mkdir()
        env = CORPUS["overlay"](self.scratch / "oleans", work / "oleans", self.env)
        if self.operation["source"] in files:
            compile_module(work, self.operation["source"], files[self.operation["source"]], env)
        trace = self.trace(env)
        try:
            compile_proofs(work, self.dependencies, files, env)
        except BrokenProof as broken:
            return trace, broken
        observed = CORPUS["freeze"](work, self.modules, roots(self.record), env)
        result = copy.deepcopy(self.record)
        result["sourceSha256"] = {
            path: sha(files[path].encode()) if path in files else digest
            for path, digest in self.digests.items()
            if path in self.dependencies
        }
        result["artifactSha256"] = self.emit(work, files, env)
        for row in result["evidence"]["roots"]:
            row.update(observed[row["declaration"]])
        return trace, result

    def check_edit(self, edit):
        files = {path: apply((ROOT / path).read_text()) for path, apply in edit["files"].items()}
        trace, result = self.regenerate(edit["id"], files)
        expected = self.operation["expectedTrace"]
        if "breaks" in edit:
            require(isinstance(result, BrokenProof), f"behaviour_change_accepted: {edit['id']}")
            require(
                edit["breaks"] in result.declarations,
                f"unexpected_broken_proof: {edit['id']}: {result}",
            )
            require(
                len(trace) == len(expected) and trace != expected,
                f"behaviour_unchanged: {edit['id']}",
            )
            step = next(
                i for i, pair in enumerate(zip(expected, trace, strict=True)) if pair[0] != pair[1]
            )
            print(
                f"{edit['id']}: rejected in {result}. Call {step + 1} "
                f"expected {json.dumps(expected[step])}, observed {json.dumps(trace[step])}"
            )
            return
        require(
            not isinstance(result, BrokenProof), f"preserving_edit_rejected: {edit['id']}: {result}"
        )
        require(trace == expected, f"behaviour_changed: {edit['id']}")
        groups = changed_fields(self.record, result)
        require(
            groups["artifacts"] == edit["artifacts"] and len(groups["models"]) == edit["models"],
            f"unexpected_identity_change: {edit['id']}: {groups}",
        )
        require(
            groups["sources"] == sorted(files),
            f"unexpected_source_change: {edit['id']}: {groups['sources']}",
        )
        print(
            f"{edit['id']}: behaviour kept. Changed "
            + ", ".join(f"{stage} {len(groups[stage])}" for stage in STAGES)
            + ". Every other field is unchanged."
        )

    def check_record(self):
        """Rebuild every identity from the current sources and compare it with the record."""
        validate(self.record, self.operation)
        trace, result = self.regenerate("baseline", {})
        if isinstance(result, BrokenProof):
            raise result
        require(
            trace == self.operation["expectedTrace"], f"baseline_trace_changed: {json.dumps(trace)}"
        )
        groups = changed_fields(self.record, result)
        require(not any(groups.values()), f"record_out_of_date: {json.dumps(groups)}")
        print(
            f"record matches: {len(roots(self.record))} theorems, "
            f"{len(self.record['sourceSha256'])} sources, "
            f"{len(self.record['artifactSha256'])} artifacts"
        )

    def check(self, selected):
        edits = [edit for edit in self.operation["edits"] if selected in (None, edit["id"])]
        require(edits, f"unknown_edit: {selected}")
        self.check_record()
        for edit in edits:
            self.check_edit(edit)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=OPERATIONS)
    parser.add_argument("edit", nargs="?", help="default: every edit")
    args = parser.parse_args()
    base = ROOT / "build/experiments"
    base.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="operation-policy.", dir=base) as directory:
        Replay(args.operation, Path(directory)).check(args.edit)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as error:
        sys.exit(f"operation policy: {error}")
