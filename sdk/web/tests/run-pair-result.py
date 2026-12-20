"""Run one uninterrupted named call using the same isolated Chrome launcher as recovery."""
import json
from pathlib import Path
import runpy
import sys


if __name__ == "__main__":
    qualify = runpy.run_path(str(Path(__file__).with_name("run-localnet.py")))["qualify"]
    web, provider, endpoint, parameters, chrome = sys.argv[1:]
    result = qualify(Path(web), Path(provider).resolve(), endpoint, Path(parameters).resolve(),
                     Path(chrome).resolve(), False)
    if result.get("passed") is not True or result.get("workerRestarted") is not False:
        if result.get("error") in ("browser_witness_failed", "browser_signing_failed", "browser_submission_failed",
                                    "browser_conflict_failed", "browser_finality_failed", "browser_recovery_failed"):
            sys.exit(result["error"])
        stage = {"pair_setup_failed": "setup", "pair_deployment_failed": "deployment",
                 "pair_submit_failed": "submission"}.get(result.get("error"), "worker")
        sys.exit(f"browser_{stage}_failed")
    print(json.dumps(result, allow_nan=False))
