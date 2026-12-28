import ast
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from development_chain import TRANSACTION_VERSION
from native_220_receipts import CURRENT, invalid_run

fixture = json.loads((Path(__file__).with_name("identity.json")).read_bytes())
profile = fixture["profile"]
if not CURRENT.names_profile(profile) or json.loads((ROOT / CURRENT.profile_path).read_bytes()) != profile:
    raise ValueError("receipt profile differs from the pinned target")
if CURRENT.ir_version != fixture["zkirVersion"] or TRANSACTION_VERSION != fixture["transactionVersion"]:
    raise ValueError("receipt protocol mismatch")
for name in ("record-local-receipts.py", "replay-live-receipts.py"):
    tree = ast.parse((ROOT / "scripts" / name).read_bytes())
    [target] = [ast.literal_eval(node.value) for node in tree.body if isinstance(node, ast.Assign)
                and any(isinstance(key, ast.Name) and key.id == "PROFILE" for key in node.targets)]
    if target != profile["name"] or invalid_run(name, {"target": target}, False):
        raise ValueError(f"{name} target mismatch")
    print(f"passed {name} target")
