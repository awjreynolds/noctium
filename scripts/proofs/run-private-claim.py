#!/usr/bin/env python3
"""Run the PrivateClaim deployment and two restored audits on disposable local ledgers."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve()
MATERIAL = """callCircuitSha256 certificateSha256 externalAuthoritySha256 independentRustKeyRegenerationMatched
initialContractStateSha256 ledgerParametersSha256 ledgerRevision manifestSha256 nativeSourceRevision planSha256
proverKeySha256 srsSha256 verifierKeySha256""".split()


def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path):
    return json.loads(path.read_bytes())


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(encode(value))


def constructor_record(program, plan, config):
    request = {"plan": plan, "arguments": config["state"],
               "root": config["inputs"]["root"], "campaign": config["inputs"]["campaign"]}
    result = subprocess.run([str(program)], input=encode(request), stdout=subprocess.PIPE, check=True)
    return {"constructorArguments": request["arguments"], "initialization": json.loads(result.stdout)}


def check_initialization(record, initialization):
    expected = record["initialization"]
    mismatch = "deployment initialization differs from evaluated constructor"
    if not isinstance(initialization, dict) or initialization.keys() != expected.keys():
        raise ValueError(f"{mismatch}: field names")
    for name, value in expected.items():
        if encode(initialization[name]) != encode(value):
            raise ValueError(f"{mismatch}: {name}")


def git(checkout, *arguments):
    return subprocess.run(["git", *arguments], cwd=checkout, capture_output=True, text=True,
                          check=True).stdout.strip()


class Run:
    def __init__(self, options):
        self.options, self.checkout, self.root = options, options.checkout, options.run
        self.public, self.srs = self.root / "public", self.root / "params/bls_midnight_2p9"
        self.toolchain = self.public / "native-toolchain.json"
        self.specification = self.public / "specification.json"
        self.helper = self.root / "helper/audit_claim_deployment"
        self.initializer = self.root / "helper/claim_initialization"

    def source(self):
        revision = git(self.checkout, "rev-parse", "HEAD")
        if git(self.checkout, "status", "--porcelain", "--untracked-files=no"):
            sys.exit("the checkout has uncommitted changes")
        return {"runtimeSourceCommit": revision,
                "runtimeSourceTree": git(self.checkout, "rev-parse", revision + "^{tree}")}

    def build_helpers(self):
        source = self.source()
        command = ["cargo", "+1.100.0", "build", "--offline", "--locked", "--manifest-path",
                   "runtime/Cargo.toml", "--no-default-features", "--features", "localnet",
                   "--example", self.helper.name, "--example", self.initializer.name]
        cargo = runpy.run_path(str(HERE.parents[1] / "cargo_target.py"))
        targets = cargo["use_checkout_target"](self.checkout, {})
        targets.mkdir(parents=True, exist_ok=True)
        self.helper.parent.mkdir()
        with tempfile.TemporaryDirectory(dir=targets, prefix="claim-") as target:
            subprocess.run(command, cwd=self.checkout, check=True, env=dict(os.environ, CARGO_TARGET_DIR=target))
            for program in (self.helper, self.initializer):
                shutil.copy(Path(target) / "debug/examples" / program.name, program)
        if self.source() != source:
            raise ValueError("checkout changed during claim build")
        save(self.public / "helper-provenance.json", {
            "schemaVersion": 1, "helperSha256": digest(self.helper), **source, "command": " ".join(command)})
        save(self.public / "helper-source-commit.json",
             {**source, "helperProvenanceSha256": digest(self.public / "helper-provenance.json")})

    def helper_pin(self):
        pin = load(self.public / "helper-provenance.json")["helperSha256"]
        if digest(self.helper) != pin:
            raise ValueError("claim helper changed after build")
        return pin

    def prepare(self):
        """Copy the inputs to their places and name the helper by its digest and revision."""
        options = self.options
        if self.root.exists():
            sys.exit(f"{self.root} exists already")
        self.root.mkdir(parents=True, mode=0o700)
        self.build_helpers()
        subprocess.run([sys.executable, "-B", "tests/check-claim-initialization.py", str(self.initializer),
                        str(options.candidate / "artifacts/PrivateClaim.claim.impact.json")],
                       cwd=self.checkout, check=True)
        self.srs.parent.mkdir()
        shutil.copy(options.parameters / "bls_midnight_2p9", self.srs)
        tool = load(options.zkir / "build-manifest.json")
        del tool["binary"]
        save(self.toolchain, tool)
        (self.root / "private").mkdir(mode=0o700)
        subprocess.run(["node", "scripts/zkir/claim-config.mjs", str(self.root / "private/synthetic-claim.json")],
                       cwd=self.checkout, check=True)

    def constructor(self, authority):
        config = load(self.root / "private/synthetic-claim.json")
        name = "PrivateClaim.claim.impact.json"
        raw = (self.options.candidate / "artifacts" / name).read_bytes()
        if hashlib.sha256(raw).hexdigest() != authority["record"]["artifacts"][name]:
            sys.exit("claim constructor plan differs from the authority")
        return constructor_record(self.initializer, json.loads(raw), config)

    def check_constructor(self):
        raw = (self.options.authority / "authority.json").read_bytes()
        if hashlib.sha256(raw).hexdigest() != self.options.authority_sha256:
            sys.exit("unreviewed claim authority")
        expected = self.constructor(json.loads(raw))
        if encode(load(self.public / "constructor.json")) != encode(expected):
            raise ValueError("claim constructor record changed")
        check_initialization(expected, load(self.specification)["initialization"])

    def specify(self, endpoint):
        """Write the specification with the finalized parameters of this node."""
        sys.path.insert(0, str(self.checkout / "scripts"))
        chain = runpy.run_path(str(self.checkout / "scripts/development_chain.py"))
        target = runpy.run_path(str(self.checkout / "scripts/midnight_targets.py"))["CURRENT"]
        raw = (self.options.authority / "authority.json").read_bytes()
        if hashlib.sha256(raw).hexdigest() != self.options.authority_sha256:
            sys.exit("unreviewed claim authority")
        authority = json.loads(raw)
        constructor = self.constructor(authority)
        save(self.public / "constructor.json", constructor)
        spec = {
            "schemaVersion": 1, "guaranteeVersion": "PrivateClaimDeploymentIdentity/v1",
            "authoritySha256": self.options.authority_sha256,
            "sourceCommit": authority["build"]["sourceCommit"], "sourceTree": authority["build"]["sourceTree"],
            "entrypoint": "claim", "initialization": constructor["initialization"],
            "policy": {"networkId": "undeployed", "genesis": chain["GENESIS"], "specVersion": chain["SPEC_VERSION"],
                       "transactionVersion": chain["TRANSACTION_VERSION"], "profile": target.name,
                       "maxDust": 10 ** 22},
            "ledgerParametersSha256": "0" * 64, "ledgerParametersBlockHash": "0" * 64, "ledgerParametersHeight": 0,
            "ledgerPricePolicy": "adaptive-fee-prices-v1", "srsSha256": digest(self.srs),
            "nativeToolchainSha256": digest(self.toolchain), "runtimeCodeHash": chain["RUNTIME"]["code"],
            "metadataSha256": chain["RUNTIME"]["metadata"]}
        identity = self.checkout / "scripts/compiler_identity.py"
        if identity.exists():
            spec["compilerDigest"] = runpy.run_path(str(identity))["compiler_digest"](
                self.checkout, authority["build"]["sourceCommit"])
        parameters = self.public / "ledger.params"
        with tempfile.TemporaryDirectory(prefix="noctium-measure-") as directory:
            draft, request = Path(directory) / "specification.json", Path(directory) / "request.json"
            save(draft, spec)
            save(request, {"mode": "measure-parameters", "specification": str(draft),
                           "specificationSha256": digest(draft), "authority": str(draft), "srs": str(self.srs),
                           "nativeToolchain": str(self.toolchain), "nativeBundle": directory,
                           "ledgerParameters": str(parameters), "endpoint": endpoint})
            self.helper_pin()
            measured = json.loads(subprocess.run([str(self.helper), str(request)], stdout=subprocess.PIPE,
                                                 check=True).stdout)
        if measured["ledgerParametersSha256"] != digest(parameters):
            sys.exit("the helper wrote other parameters than it reported")
        save(self.specification, {**spec, "ledgerParametersSha256": measured["ledgerParametersSha256"],
                                  "ledgerParametersBlockHash": measured["finalizedHash"],
                                  "ledgerParametersHeight": measured["height"]})

    def controller(self, mode, output, *arguments):
        options = self.options
        started = time.monotonic()
        result = subprocess.run([
            sys.executable, "-B", "scripts/proofs/check-private-claim-deployment.py", mode,
            "--authority", str(options.authority / "authority.json"),
            "--authority-sha256", options.authority_sha256,
            "--audit-bundle", str(options.candidate), "--specification", str(self.specification),
            "--specification-sha256", digest(self.specification), "--native-toolchain", str(self.toolchain),
            "--native-cli", str(options.zkir / "bin/zkir"), "--srs", str(self.srs), "--rust-helper", str(self.helper),
            "--rust-helper-sha256", self.helper_pin(), "--output", str(self.root / output), *map(str, arguments),
        ], cwd=self.checkout, stdout=subprocess.PIPE, text=True, check=False)
        if result.returncode:
            sys.exit(f"{mode} into {output} failed: {result.stdout.strip()[-2000:]}")
        print(f"{mode} into {output}: {time.monotonic() - started:.0f} s", flush=True)

    def material(self):
        return ("--deployment-bundle", self.root / "material",
                "--material-sha256", digest(self.root / "material/manifest.json"))

    def verify(self, output, endpoint):
        self.check_constructor()
        record = self.root / "execution/deployment.json"
        self.controller("verify", output, *self.material(), "--endpoint", endpoint, "--record", record,
                        "--record-sha256", digest(record), "--expected-address", load(record)["address"])

    def first(self, endpoint):
        """Everything that needs the first node: it cannot be started again."""
        self.specify(endpoint)
        self.check_constructor()
        self.controller("build", "material", "--ledger-parameters", self.public / "ledger.params")
        self.controller("execute", "execution", *self.material(), "--endpoint", endpoint,
                        "--private-config", self.root / "private/synthetic-claim.json",
                        "--private-journal", self.root / "private/journal",
                        "--parameter-cache", self.options.parameters,
                        "--approve", "--public-development-genesis")
        self.verify("audit", endpoint)

    def second(self, endpoint):
        """Audit twice more on the restored node, each time at a later finalized head."""
        height = load(self.root / "audit/audit.json")["currentFinalizedHeight"]
        for output in ("restored-audit", "reconstructed-audit"):
            time.sleep(30)
            self.verify(output, endpoint)
            later = load(self.root / output / "audit.json")["currentFinalizedHeight"]
            if later <= height:
                sys.exit(f"{output} ended at height {later}, not above {height}")
            height = later

    def ledger(self, stage, *arguments):
        """Start a node through claim-ledger.py and run one stage of this program against it."""
        command = [sys.executable, "-B", str(HERE), "--stage", stage, *sys.argv[1:]]
        output = subprocess.run([sys.executable, "-B", str(self.options.helpers / "claim-ledger.py"), str(self.checkout),
                                 *arguments, *command], stdout=subprocess.PIPE, text=True, check=True).stdout
        print(output, end="", flush=True)
        return json.loads(output.splitlines()[-1])

    def current(self):
        audit, package = load(self.root / "audit/audit.json"), load(self.root / "material/manifest.json")
        source = load(self.public / "helper-source-commit.json")
        return {
            "schemaVersion": 1, "recordKind": "private-claim-development-deployment",
            "operation": "PrivateClaim.claim", "operationSlot": "ContractOperation.v4", "releaseApproved": False,
            "compiledContractVerified": False, "specificationSha256": digest(self.specification), **source,
            "materialManifestSha256": digest(self.root / "material/manifest.json"),
            "keygenInvocationSha256": digest(self.root / "material/keygen-invocation.json"),
            "deploymentSha256": digest(self.root / "execution/deployment.json"),
            "auditSha256": digest(self.root / "audit/audit.json"), "specification": load(self.specification),
            "material": {name: package["materialIdentity"][name] for name in MATERIAL}, "audit": audit}

    def restored(self, archive):
        audits = [self.root / name / "audit.json" for name in ("audit", "restored-audit", "reconstructed-audit")]
        heads = [load(path) for path in audits]
        plain = [{k: v for k, v in head.items() if not k.startswith("currentFinalized")} for head in heads]
        if plain[1:] != plain[:-1]:
            sys.exit("the audits differ in more than the finalized head")
        return {
            "schemaVersion": 1, "recordKind": "private-claim-restored-development-audit",
            "operation": "PrivateClaim.claim", "releaseApproved": False, "compiledContractVerified": False,
            "archiveBytes": archive["archiveBytes"], "archiveSha256": archive["archiveSha256"],
            "previousAuditSha256": digest(audits[0]), "auditSha256": digest(audits[1]),
            "reconstructedAuditSha256": digest(audits[2]),
            "compilerDigest": heads[0]["compilerDigest"],
            "currentFinalizedHeight": heads[1]["currentFinalizedHeight"],
            "currentFinalizedHash": heads[1]["currentFinalizedHash"],
            "reconstructedFinalizedHeight": heads[2]["currentFinalizedHeight"],
            "reconstructedFinalizedHash": heads[2]["currentFinalizedHash"]}

    def whole(self):
        self.prepare()
        archive = self.root / "ledger.archive"
        saved = self.ledger("first", "save", str(archive))
        self.ledger("second", "restore", str(archive), saved["archiveSha256"])
        self.check_constructor()
        report = self.public / "database-archive.json"
        save(report, {"schemaVersion": 1, "archiveSha256": saved["archiveSha256"],
                      "archiveBytes": saved["archiveBytes"],
                      "sourceSpecificationSha256": digest(self.specification)})
        records = self.root / "records"
        save(records / "private-claim-current.json", self.current())
        save(records / "private-claim-restored.json", self.restored(saved))
        committed = [*sorted(records.iterdir()), self.specification, self.toolchain, self.public / "constructor.json",
                     self.root / "execution/deployment.json", self.root / "audit/audit.json"]
        paths = subprocess.run([sys.executable, "-B", str(self.options.helpers / "machine-paths.py"), str(self.root),
                                *map(str, committed)], capture_output=True, text=True, check=False)
        print(paths.stdout, end="")
        if paths.returncode:
            sys.exit("a file for Git holds a path of this machine")
        print("DRIVER_PIN", digest(HERE))
        print("CONSTRUCTOR_PIN", digest(self.public / "constructor.json"))
        print("SPEC_PIN", digest(self.specification))
        print("HELPER_PIN", self.helper_pin())
        print("SOURCE_PROVENANCE_PIN", digest(self.public / "helper-source-commit.json"))
        print("ARCHIVE_REPORT_PIN", digest(report))
        print("PRIVATE CLAIM RUN COMPLETE", self.root)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("run", type=Path)
    for name in ("authority", "candidate", "zkir", "parameters", "helpers"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--authority-sha256", required=True)
    parser.add_argument("--stage", choices=("first", "second"), help=argparse.SUPPRESS)
    options = parser.parse_args()
    for name in ("checkout", "run", "authority", "candidate", "zkir", "parameters", "helpers"):
        setattr(options, name, getattr(options, name).resolve())
    os.umask(0o077)
    run = Run(options)
    if options.stage:
        getattr(run, options.stage)(os.environ["NOCTIUM_CLAIM_NODE"])
    else:
        run.whole()


if __name__ == "__main__":
    main()
