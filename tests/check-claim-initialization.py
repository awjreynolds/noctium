import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
from types import SimpleNamespace
from unittest.mock import patch


def evaluate(program, request, refusal=None):
    result = subprocess.run([program], input=json.dumps(request), capture_output=True, text=True)
    if refusal is not None:
        if result.returncode == 0 or result.stdout or refusal not in result.stderr:
            raise ValueError(f"expected rejection: {refusal}")
        return
    result.check_returncode()
    if json.loads(result.stdout) != {"acceptedRoot": "41", "campaignId": "9", "spent": []}:
        raise ValueError("wrong initial claim state")


def check_record(folder, program, plan, arguments):
    driver = Path(__file__).resolve().parents[1] / "scripts/proofs/run-private-claim.py"
    scope = runpy.run_path(str(driver))
    save, digest = scope["save"], scope["digest"]
    artifact = folder / "artifacts/PrivateClaim.claim.impact.json"
    save(artifact, plan)
    authority = folder / "authority.json"
    save(authority, {"record": {"artifacts": {artifact.name: digest(artifact)}}})
    run = scope["Run"](SimpleNamespace(run=folder, checkout=driver.parents[2], candidate=folder,
                                       authority=folder, authority_sha256=digest(authority)))
    run.initializer = program
    config = {"state": arguments, "inputs": {**arguments, "secret": "excluded"}}
    save(folder / "private/synthetic-claim.json", config)
    state = {"acceptedRoot": "41", "campaignId": "9", "spent": []}
    record = run.constructor(scope["load"](authority))
    if record != {"constructorArguments": arguments, "initialization": state}:
        raise ValueError("incorrect public constructor record")
    path = run.public / "constructor.json"
    save(path, record)
    save(run.specification, {"initialization": state})
    run.check_constructor()
    save(folder / "audit/audit.json", {"currentFinalizedHeight": 1})
    save(folder / "execution/deployment.json", {"address": "fixture"})
    save(folder / "material/manifest.json", {})
    faults = (("acceptedRoot", {**state, "acceptedRoot": "42"}),
              ("campaignId", {**state, "campaignId": "10"}),
              ("spent", {**state, "spent": ["17"]}),
              ("field names", arguments))
    with patch.object(run, "specify"), patch("time.sleep"), patch.object(
            run, "controller", side_effect=AssertionError("controller reached with wrong initialization")):
        for stage in (run.first, run.second):
            for label, wrong in faults:
                save(run.specification, {"initialization": wrong})
                try:
                    stage("offline")
                except ValueError as error:
                    if str(error) != f"deployment initialization differs from evaluated constructor: {label}":
                        raise
                else:
                    raise ValueError(f"{stage.__name__} accepted incorrect initialization: {label}")
    save(run.specification, {"initialization": state})

    def restored_audit(mode, output, *args):
        if (mode, output) != ("verify", "restored-audit"):
            raise AssertionError("reconstructed audit reached with changed initialization")
        save(folder / output / "audit.json", {"currentFinalizedHeight": 2})

    def change_after_restore(seconds):
        if (folder / "restored-audit/audit.json").exists():
            save(run.specification, {"initialization": {**state, "acceptedRoot": "42"}})

    with patch("time.sleep", side_effect=change_after_restore), patch.object(
            run, "controller", side_effect=restored_audit) as controller:
        try:
            run.second("offline")
        except ValueError as error:
            if str(error) != "deployment initialization differs from evaluated constructor: acceptedRoot":
                raise
        else:
            raise ValueError("accepted a changed root after the restored audit")
        controller.assert_called_once()
    save(run.specification, {"initialization": state})
    save(path, {**record, "constructorArguments": {**arguments, "root": "42"}})
    try:
        run.check_constructor()
    except ValueError as error:
        if str(error) != "claim constructor record changed":
            raise
    else:
        raise ValueError("accepted changed constructor arguments")


def main(program, path):
    plan = json.loads(Path(path).read_bytes())
    arguments = {"root": "41", "campaign": "9"}
    request = {"plan": plan, "arguments": arguments, **arguments}
    evaluate(program, request)
    with tempfile.TemporaryDirectory() as folder:
        check_record(Path(folder), program, plan, arguments)
    for wrong in ({"acceptedRoot": "41", "campaignId": "9", "spent": []},
                  {"root": "9", "campaign": "41"}, {**arguments, "spent": ["17"]}, {"root": "41"}):
        evaluate(program, {**request, "arguments": wrong}, "claim arguments differ from the call")
    evaluate(program, {**request, "plan": {**plan, "entrypoint": "other"}}, "wrong claim plan")
    renamed = json.loads(json.dumps(request).replace('"acceptedRoot"', '"probeRoot"'))
    probe = subprocess.run([program], input=json.dumps(renamed), capture_output=True, text=True, check=True)
    if json.loads(probe.stdout) != {"probeRoot": "41", "campaignId": "9", "spent": []}:
        raise ValueError("readback ignored plan field names")
    crossed = json.loads(json.dumps(request))
    first, second = crossed["plan"]["constructor"]["initializers"]
    first["value"], second["value"] = second["value"], first["value"]
    evaluate(program, crossed, "public state differs from the claim constructor")
    evaluate(program, request)
    print("PrivateClaim constructor matched the public state and refused six crossed inputs and four incorrect initializations")


if __name__ == "__main__":
    main(*sys.argv[1:])
