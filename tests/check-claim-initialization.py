import json
from pathlib import Path
import subprocess
import sys


def evaluate(program, request, refusal=None):
    result = subprocess.run([program], input=json.dumps(request), capture_output=True, text=True)
    if refusal is not None:
        if result.returncode == 0 or result.stdout or refusal not in result.stderr:
            raise ValueError(f"expected rejection: {refusal}")
        return
    result.check_returncode()
    if json.loads(result.stdout) != {"acceptedRoot": "41", "campaignId": "9", "spent": []}:
        raise ValueError("wrong initial claim state")


def main(program, path):
    plan = json.loads(Path(path).read_bytes())
    arguments = {"root": "41", "campaign": "9"}
    request = {"plan": plan, "arguments": arguments, **arguments}
    evaluate(program, request)
    for wrong in ({"acceptedRoot": "41", "campaignId": "9", "spent": []},
                  {"root": "9", "campaign": "41"}, {**arguments, "spent": ["17"]}, {"root": "41"}):
        evaluate(program, {**request, "arguments": wrong}, "claim arguments differ from the call")
    evaluate(program, {**request, "plan": {**plan, "entrypoint": "other"}}, "wrong claim plan")
    crossed = json.loads(json.dumps(request))
    first, second = crossed["plan"]["constructor"]["initializers"]
    first["value"], second["value"] = second["value"], first["value"]
    evaluate(program, crossed, "public state differs from the claim constructor")
    evaluate(program, request)
    print("PrivateClaim constructor matched the public state and refused six crossed inputs")


if __name__ == "__main__":
    main(*sys.argv[1:])
