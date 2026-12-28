"""Check retained Foundation reports, SDK reports or both without rebuilding."""
import argparse
import copy
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / "scripts/proofs/verify-proof-profile.py"
VERIFY = runpy.run_path(str(CLI))


def check(operation, directory, status, *options):
    result = subprocess.run([sys.executable, "-B", str(CLI), "--operation", operation,
                             "--report-dir", str(directory), *options],
                            capture_output=True, text=True)
    if result.returncode != status:
        raise AssertionError((operation, options, result.returncode, result.stderr))
    return result


def exercise(operation, directory, other, scratch):
    report = VERIFY["verify"](operation, directory)
    check(operation, directory, 0, "--check-record")
    check(operation, directory, 0, "--require-gate", "source-functional",
          "--require-gate", "source-privacy")
    result = check(operation, directory, 1, "--require-all")
    gaps = [g for g in report["gates"] if g["status"] == "missing"]
    if not gaps or json.loads(result.stdout)["unmet"] != [g["name"] for g in gaps]:
        raise AssertionError("incorrect missing gates")
    for gate in gaps:
        failure = check(operation, directory, 1, "--require-gate", gate["name"])
        for field in (operation, report["profile"]["name"], gate["name"],
                      gate["repairAction"], gate["evidence"]):
            if field not in failure.stderr:
                raise AssertionError(field)
    check(operation, directory, 2)
    check(operation, directory, 2, "--require-gate", "unknown")
    check(operation, directory, 2, "--require-gate", "source-privacy",
          "--require-gate", "source-privacy")
    check(operation, other, 2, "--check-record")
    pair = scratch / operation
    pair.mkdir()
    for suffix in ("json", "md"):
        path = directory / ("proof-profile." + suffix)
        shutil.copyfile(path, pair / path.name)
        if suffix == "json":
            check(operation, pair, 2, "--check-record")
    markdown = pair / "proof-profile.md"
    markdown.write_bytes(markdown.read_bytes() + b" ")
    check(operation, pair, 2, "--check-record")
    gaps[0].update(status="checked", repairAction=None)
    for suffix, renderer in (("json", "render_json"), ("md", "render_markdown")):
        (pair / ("proof-profile." + suffix)).write_text(VERIFY["RENDER"][renderer](report))
    check(operation, pair, 2, "--require-gate", gaps[0]["name"])
    profile = "profiles/" + report["profile"]["name"] + "-target.json"
    sources = report["roles"][0]["provenance"]["sourceSha256"]
    for name in [profile, *sources]:
        (pair / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, pair / name)
    changed = pair / next(iter(sources))
    changed.write_bytes(changed.read_bytes() + b" ")
    try:
        VERIFY["verify"](operation, directory, pair)
    except ValueError as error:
        if str(error) != f"{changed.relative_to(pair)} differs from reviewed evidence, repeat the source audit and review":
            raise
    else:
        raise AssertionError("accepted changed source")
    print(f"{operation} passed, including {len(gaps)} missing gate diagnostics")


def foundation(private, bounded, fresh_strict_stderr, completeness_record=None):
    def run(policy, status, *records, output="json", include_completeness=True):
        command = [sys.executable, "-B", str(CLI.with_name("review-foundation-records.py")),
                   "--policy", policy, "--format", output]
        ledger = runpy.run_path(str(ROOT / "tests/check-private-claim-current.py"))
        command.extend(["--private-claim-ledger-record", str(ledger["LEDGER"]),
                        "--private-claim-ledger-sha256", ledger["LEDGER_PIN"]])
        for record in records:
            command.extend(["--record", record])
        if include_completeness and completeness_record is not None:
            digest = hashlib.sha256(completeness_record.read_bytes()).hexdigest()
            command.extend(["--bounded-completeness-record", str(completeness_record),
                            "--bounded-completeness-sha256", digest])
        result = subprocess.run(command, capture_output=True, text=True)
        if result.returncode != status:
            raise AssertionError((records, result.returncode, result.stderr))
        return result

    claim = f"PrivateClaim.claim={private}"
    apply = f"BoundedScalars.apply={bounded}"
    source = run("source-v1", 0, claim, apply)
    # A registered but unrelated report must neither be required nor accepted.
    mint = f"OpenZeppelinPort.ConfidentialToken.mint={private}"
    run("source-v1", 2, claim, apply, mint)
    review_cli = runpy.run_path(str(CLI.with_name("review-foundation-records.py")))
    bridge_roots = {"PrivateClaim.claim": "Noctium.FoundationSourceBridge.claim",
                    "BoundedScalars.apply": "Noctium.FoundationSourceBridge.bounded"}
    bridge_raw = (ROOT / "docs/development/foundation-source-bridge.json").read_bytes()
    bridge = json.loads(bridge_raw)
    bridge_pin = hashlib.sha256(bridge_raw).hexdigest()
    claim_root, bounded_root = bridge_roots.values()
    crossed = {claim_root: bridge[bounded_root], bounded_root: bridge[claim_root]}
    rewritten = dict(bridge, **{claim_root: dict(bridge[claim_root], proposition="True")})
    changed_axioms = dict(bridge, **{bounded_root: dict(bridge[bounded_root], axioms=[])})
    execution_raw = (ROOT / "docs/development/foundation-source-execution.json").read_bytes()
    execution = json.loads(execution_raw)
    execution_pin = hashlib.sha256(execution_raw).hexdigest()
    prefix = "Noctium.FoundationSourceExecution."
    first, second = prefix + "claim_execution", prefix + "bounded_execution"
    raw_supplement = (ROOT / "docs/development/foundation-supplement.json").read_bytes()
    supplement = json.loads(raw_supplement)["evidence"]
    channels = {
        "PrivateClaim.claim": {"foundation.private-claim-impact-lowering": 6,
                               "foundation.private-claim-history": 4,
                               "foundation.private-claim-native-history": 9},
        "BoundedScalars.apply": {"foundation.bounded-scalars-abi": 7,
                                 "foundation.bounded-scalars-raw-abi": 6},
    }
    read_bridge = review_cli["read_source_bridge"]
    with tempfile.TemporaryDirectory(prefix="foundation-source-bridge.", dir=ROOT / "build/experiments") as scratch:
        candidate = Path(scratch) / "bridge.json"
        read_supplement = review_cli["read_supplement"]
        with patch.dict(read_supplement.__globals__, SUPPLEMENT_RECORD=candidate):
            for change in ({"channel": supplement[-1]["channel"]}, {"proposition": "True"}, {"axioms": []}):
                changed = json.loads(raw_supplement)
                changed["evidence"][0].update(change)
                candidate.write_text(json.dumps(changed))
                try:
                    review_cli["review"]([claim, apply], "source-v1")
                except ValueError as error:
                    if str(error) != "Foundation supplement differs from reviewed evidence, repeat the source audit and review":
                        raise
                else:
                    raise AssertionError("accepted changed Foundation supplement")
            # A new digest alone must not move a theorem to another operation.
            for defect in ("wrong channel", "duplicate", "missing group"):
                changed = json.loads(raw_supplement)
                rows = changed["evidence"]
                if defect == "wrong channel":
                    rows[0]["channel"] = rows[-1]["channel"]
                elif defect == "duplicate":
                    rows.append(rows[0])
                else:
                    changed["evidence"] = [r for r in rows if r["channel"] != rows[0]["channel"]]
                raw = json.dumps(changed).encode()
                candidate.write_bytes(raw)
                with patch.dict(review_cli["SUPPLEMENT"], REPORT=hashlib.sha256(raw).hexdigest()):
                    try:
                        read_supplement()
                    except ValueError as error:
                        if "supplement" not in str(error):
                            raise
                    else:
                        raise AssertionError("accepted supplement with " + defect)
        with patch.dict(read_bridge.__globals__, SOURCE_BRIDGE_RECORD=candidate):
            for data in (crossed, rewritten, changed_axioms):
                candidate.write_text(json.dumps(data))
                try:
                    review_cli["review"]([claim, apply], "source-v1")
                except ValueError as error:
                    if str(error) != "Foundation source bridge differs from reviewed evidence, repeat the source audit and review":
                        raise
                else:
                    raise AssertionError("accepted a substituted source bridge report")
        read_execution = review_cli["read_execution"]
        with patch.dict(read_execution.__globals__, EXECUTION_RECORD=candidate):
            for data in (
                {**execution, first: execution[second], second: execution[first]},
                {**execution, first: {**execution[first], "proposition": "True"}},
                {**execution, second: {**execution[second], "axioms": []}},
                {k: v for k, v in execution.items() if k != prefix + "crossed_entrypoints"},
            ):
                candidate.write_text(json.dumps(data))
                try:
                    review_cli["review"]([claim, apply], "source-v1")
                except ValueError as error:
                    if str(error) != "Foundation source execution differs from reviewed evidence, repeat the source audit and review":
                        raise
                else:
                    raise AssertionError("accepted a substituted source execution report")
    del review_cli["RECORD"]["PINS"]["PrivateClaim.claim"]
    try:
        review_cli["review"]([claim, apply], "source-v1")
    except ValueError as error:
        if "missing reviewed report pins" not in str(error) or "PrivateClaim.claim" not in str(error):
            raise
    else:
        raise AssertionError("accepted an unpinned required operation")
    for policy, code in [("source-v1", 0), ("strict-v1", 1)]:
        json_review = run(policy, code, claim, apply)
        result = json.loads(json_review.stdout)
        markdown_review = run(policy, code, claim, apply, output="markdown")
        text = markdown_review.stdout
        if json_review.stderr != markdown_review.stderr:
            raise AssertionError("strict diagnostics depend on rendering")
        if policy == "source-v1" and (result["findings"] or json_review.stderr):
            raise AssertionError("source policy reported a strict failure")
        if run(policy, code, apply, claim, output="markdown").stdout != text:
            raise AssertionError("Markdown depends on submission order")
        for entry in result["records"]:
            operation = entry["operation"]
            groups = entry["supportingChannels"]
            if [g["channel"] for g in groups] != list(channels[operation]):
                raise AssertionError("wrong supplement channels for " + operation)
            if result["supplement"]["recordSha256"] != hashlib.sha256(raw_supplement).hexdigest():
                raise AssertionError("unbound Foundation supplement")
            if any(pin not in text for pin in result["supplement"].values()):
                raise AssertionError("missing supplement provenance")
            for group in groups:
                channel = group["channel"]
                expected = [r for r in supplement if r["channel"] == channel]
                if group["evidence"] != expected or len(expected) != channels[operation][channel]:
                    raise AssertionError("crossed or incomplete supplement for " + operation)
                if group["scope"] not in text or channel not in text:
                    raise AssertionError("missing supplementary scope")
                for theorem in expected:
                    if (theorem["declaration"] not in text or theorem["proposition"] not in text
                            or ", ".join(theorem["axioms"]) not in text):
                        raise AssertionError("missing supplementary theorem")
            directory = {"PrivateClaim.claim": private, "BoundedScalars.apply": bounded}[operation]
            if entry["evidence"] != VERIFY["verify"](operation, directory):
                raise AssertionError("review changed the operation evidence")
            for role in entry["evidence"]["roles"]:
                if role["proofDeclaration"] not in text or role["proposition"] not in text:
                    raise AssertionError("missing checked proposition")
            row = next(role for role in entry["assuranceRoles"] if role["role"] == "elaboration")
            spec = review_cli["FOUNDATION"]["ELABORATION"][operation]
            retained = json.loads(spec["report"].read_bytes())
            *typed, syntax, evaluated, decision, selection = row["supplementaryEvidence"]
            subject = {"PrivateClaim.claim": "claim", "BoundedScalars.apply": "bounded"}[operation]
            for item, suffix in ((evaluated, subject + "_execution"), (decision, subject + "_decision"),
                                 (selection, "crossed_entrypoints")):
                root = prefix + suffix
                theorem = execution[root]
                if (item["kind"] != "retained-source-execution" or item["proofDeclaration"] != root
                        or item["recordSha256"] != execution_pin or item["operation"] != operation
                        or item["profileSha256"] != result["profileSha256"]
                        or item["kernelAxioms"] != theorem["axioms"] or item["proposition"] != theorem["proposition"]
                        or root not in text or theorem["proposition"] not in text
                        or f"Source execution review SHA-256 `{execution_pin}`" not in text):
                    raise AssertionError(f"missing or crossed source execution theorem {root}")
            if (row["status"] != "open" or row["dischargeEvidence"] is not None
                    or [item["proofDeclaration"] for item in typed] != retained["proofDeclarations"]):
                raise AssertionError("elaboration evidence changed role status or lost roots")
            root = bridge_roots[operation]
            if (syntax["kind"] != "retained-source-syntax" or syntax["proofDeclaration"] != root
                    or syntax["recordSha256"] != bridge_pin or syntax["profileSha256"] != result["profileSha256"]
                    or f"Source syntax review SHA-256 `{bridge_pin}`" not in text
                    or f"Axioms {', '.join(bridge[root]['axioms'])}." not in text):
                raise AssertionError("source bridge evidence changed scope, pin or proof")
            for item in (*typed, syntax):
                name = item["proofDeclaration"]
                theorem = bridge[name] if item is syntax else retained["theorems"][name]
                if (item["operation"] != operation or item["proposition"] != theorem["proposition"]
                        or item["kernelAxioms"] != theorem["axioms"]
                        or name not in text or theorem["proposition"] not in text):
                    raise AssertionError(f"missing or crossed elaboration theorem {name}")
            if any(gap not in text for gap in entry["unmet"]):
                raise AssertionError("Markdown omitted a required gap")
    if run("source-v1", 0, apply, claim).stdout != source.stdout:
        raise AssertionError("review depends on argument order")
    for records in [(claim,), (apply,), (claim, claim, apply), (claim, apply, f"alias={private}"),
                    (claim, f"BoundedScalars.apply={private}")]:
        run("source-v1", 2, *records)
    strict = run("strict-v1", 1, claim, apply)
    result = json.loads(strict.stdout)
    if [r["operation"] for r in result["records"]] != ["PrivateClaim.claim", "BoundedScalars.apply"]:
        raise AssertionError("incomplete registry")
    profile = json.loads((ROOT / "profiles/foundation-source-v1.json").read_bytes())
    roles = [spec["name"] for spec in profile["assuranceRoles"]]
    diagnostics = []
    for record in result["records"]:
        discharges = {"source-policy", "privacy", "artifact-bytes"}
        if completeness_record is not None and record["operation"] == "BoundedScalars.apply":
            role = next(row for row in record["assuranceRoles"] if row["role"] == "native-completeness")
            expected = json.loads(completeness_record.read_bytes())
            if (role["status"] != "open" or role["dischargeEvidence"] is not None
                    or role.get("supplementaryEvidence") != [expected]):
                raise AssertionError("supporting evidence must stay attached to the open completeness role")
        required = [(spec["name"], spec["repairAction"]) for spec in profile["assuranceRoles"]
                    if spec["name"] not in discharges]
        required.extend(("foundation/" + spec["name"], spec["requiredEvidence"])
                        for spec in profile["openRequirements"])
        if [row["role"] for row in record["assuranceRoles"]] != roles:
            raise AssertionError("wrong Foundation role order")
        if {row["role"] for row in record["assuranceRoles"] if row["dischargeEvidence"]} != discharges:
            raise AssertionError("unexpected offline discharge")
        if record["unmetGates"] != [g["name"] for g in record["gates"] if g["status"] == "missing"]:
            raise AssertionError("lost operation-specific gate")
        if record["unmet"] != [name for name, _ in required]:
            raise AssertionError("retained review omitted a Foundation requirement")
        diagnostics.extend(f"strict-v1 {profile['name']} {profile['targetProfile']['name']} "
                           f"{record['operation']} {name}: {repair}" for name, repair in required)
    if (len(diagnostics) != 18 or strict.stderr.splitlines() != diagnostics
            or [item["diagnostic"] for item in result["findings"]] != diagnostics):
        raise AssertionError("retained strict diagnostics differ from the pinned policy")
    if completeness_record is not None:
        baseline = run("strict-v1", 1, claim, apply, include_completeness=False)
        without_supplement = copy.deepcopy(result)
        bounded_record = without_supplement["records"][1]
        row = next(row for row in bounded_record["assuranceRoles"] if row["role"] == "native-completeness")
        del row["supplementaryEvidence"]
        if without_supplement != json.loads(baseline.stdout) or strict.stderr != baseline.stderr:
            raise AssertionError("supplementary completeness changed the strict verdict")
    strict_findings = review_cli["FOUNDATION"]["strict_findings"]
    checked = {"profileSha256": result["profileSha256"], "operations": result["records"]}
    for field in ("operation", "profile", "profileSha256"):
        mutated = copy.deepcopy(checked)
        mutated["operations"][0]["assuranceRoles"][0][field] = "crossed"
        try:
            strict_findings(mutated)
        except ValueError as error:
            if "crossed source-policy assurance identity" not in str(error):
                raise
        else:
            raise AssertionError(f"retained Foundation accepted crossed {field}")
    if fresh_strict_stderr is not None:
        fresh = [line for line in fresh_strict_stderr.read_text().splitlines()
                 if line.startswith("strict-v1 ")]
        if fresh != diagnostics:
            raise AssertionError("fresh and retained strict diagnostics differ")
    if completeness_record is not None:
        completeness = runpy.run_path(str(CLI.with_name("foundation-bounded-completeness.py")))
        raw = completeness_record.read_bytes()
        pin = hashlib.sha256(raw).hexdigest()
        record = json.loads(raw)
        identity = record["identity"]
        with tempfile.TemporaryDirectory(prefix="bounded-completeness-test-") as directory:
            for label, mutation in (
                ("crossed source", lambda row: row["identity"].update(sourcePolicy="PrivateClaim.claim")),
                ("substituted proof", lambda row: row.update(proofDeclaration=row["statementDeclaration"])),
                ("weakened proposition", lambda row: row.update(proposition="True")),
                ("forbidden axiom", lambda row: row["kernelAxioms"].append("sorryAx")),
                ("alternate artifact", lambda row: row["identity"]["artifactSha256"].update(
                    {"BoundedScalars.apply.zkir": "0" * 64})),
            ):
                changed = copy.deepcopy(record)
                mutation(changed)
                path = Path(directory) / "changed-completeness.json"
                raw_changed = completeness["encode"](changed)
                path.write_bytes(raw_changed)
                for candidate_pin in (pin, hashlib.sha256(raw_changed).hexdigest()):
                    try:
                        completeness["retained"](VERIFY["checked"](path, candidate_pin), identity)
                    except ValueError:
                        continue
                    raise AssertionError(f"retained completeness accepted {label}")
    print("Foundation passed source-v1 and rejected incomplete coverage under strict-v1")


def sdk_statements(scratch):
    view = runpy.run_path(str(CLI.with_name("sdk-propositions.py")))
    inventory = view["inventory"]
    reports = scratch / "sdk-statements"
    reports.mkdir()
    for group in view["GROUPS"]:
        shutil.copyfile(view["REPORTS"] / f"sdk-{group}.json", reports / f"sdk-{group}.json")
    rows = inventory(reports)
    for path in reports.iterdir():
        original = path.read_bytes()
        for field in ("declaration", "proposition", "channel", "axioms"):
            data = json.loads(original)
            first = data["evidence"][0]
            first[field] = [] if field == "axioms" else data["evidence"][-1][field]
            path.write_text(json.dumps(data, separators=(",", ":"), ensure_ascii=False) + "\n")
            try:
                inventory(reports)
            except ValueError as exc:
                if "kernel replay pin" not in str(exc):
                    raise
            else:
                raise ValueError(f"accepted altered {field} in {path.name}")
        path.write_bytes(original)
    if inventory(reports) != rows:
        raise ValueError("unstable SDK proposition view")
    print(f"Checked {len(rows)} pinned development statements and refused eight report changes")


def sdk_profile_negatives(operation, directory, scratch):
    report = VERIFY["verify"](operation, directory)
    candidate = scratch / operation / "sdk-profile-negatives"
    candidate.mkdir()
    # A required operation with no report must fail even in check-record mode.
    check(operation, candidate, 2, "--check-record")
    for mutation in ("role-order", "observer", "native-identity"):
        altered = copy.deepcopy(report)
        roles = altered["roles"]
        if mutation == "role-order":
            roles[2], roles[3] = roles[3], roles[2]
        elif mutation == "observer":
            roles[1]["policyDeclaration"] = "Wrong.observer"
        else:
            roles[2]["provenance"]["roleIdentitySha256"] = roles[3]["provenance"]["roleIdentitySha256"]
        for suffix, renderer in (("json", "render_json"), ("md", "render_markdown")):
            (candidate / ("proof-profile." + suffix)).write_text(VERIFY["RENDER"][renderer](altered))
        result = check(operation, candidate, 2, "--check-record")
        if result.stdout or "proof-profile.json differs from reviewed evidence" not in result.stderr:
            raise AssertionError((operation, mutation, result.stderr))


def sdk(directory, scratch):
    sdk_statements(scratch)
    reports = {
        "TypedWitness.ScalarWitness.claim": directory,
        "TypedWitness.PairWitness.claim": directory / "pair-witness",
        "TypedWitness.PairCallArguments.claim": directory / "pair-arguments",
        "TypedWitness.PairCaller.forward": directory / "pair-caller",
        "ConstructorPreflight.constructor": directory / "initializer",
        "ConstructorPreflight.inspect": directory / "constructor-inspect",
    }
    for operation, path in reports.items():
        others = [other for other in reports.values() if other != path]
        exercise(operation, path, others[0], scratch)
        sdk_profile_negatives(operation, path, scratch)
        for other in others[1:]:
            check(operation, other, 2, "--check-record")
        check(operation, path, 0, "--require-gate", "decoded-operation", "--require-gate", "fixture-identity")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--private", type=Path)
    parser.add_argument("--bounded", type=Path)
    parser.add_argument("--scalar", type=Path, help="SDK replay directory containing all six operation reports")
    parser.add_argument("--sdk-only", action="store_true", help="check SDK profiles without Foundation reports")
    parser.add_argument("--fresh-strict-stderr", type=Path,
                        help="compare all diagnostics to a fresh Foundation strict replay log")
    parser.add_argument("--bounded-completeness-record", type=Path,
                        help="exercise the optional retained completeness evidence in both policies")
    args = parser.parse_args()
    if args.sdk_only:
        if (not args.scalar or args.private or args.bounded or args.fresh_strict_stderr
                or args.bounded_completeness_record):
            parser.error("--sdk-only requires --scalar and excludes Foundation arguments")
    elif not args.private or not args.bounded:
        parser.error("provide --private and --bounded, or use --sdk-only with --scalar")
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as tmp:
        if not args.sdk_only:
            foundation(args.private, args.bounded, args.fresh_strict_stderr, args.bounded_completeness_record)
            exercise("PrivateClaim.claim", args.private, args.bounded, Path(tmp))
            exercise("BoundedScalars.apply", args.bounded, args.private, Path(tmp))
        if args.scalar:
            sdk(args.scalar, Path(tmp))
            if args.private:
                check("TypedWitness.ScalarWitness.claim", args.private, 2, "--check-record")
