import hashlib
import json
import shutil


def check_offline(run, project, source, script, check_damage):
    def paste(stage, *expected, reject=False):
        return run(stage, project, script, *expected, reject=reject, paste=True)

    output = paste("prove", "Mine.transfer rows=", "Mine.mint rows=",
                   "PASS offline proof Mine.transfer", "changed commitment rejected")
    check_damage()
    build = project / "build/noctium"
    metadata = json.loads((build / "noctium.json").read_bytes())
    transfer, = (entry for contract in metadata["contracts"] if contract["name"] == "Mine"
                 for entry in contract["entrypoints"] if entry["name"] == "transfer")
    digest = hashlib.sha256((build / transfer["nativeCircuitFile"]).read_bytes()).hexdigest()
    row = project / "return.json"
    previous = row.read_bytes()
    contract = project / "Contract.lean"
    changed = source.replace('    assert eq(persistentHash32(secret), sender), "wrong spender"\n', '')
    if changed == source:
        raise AssertionError("missing spender assertion")
    contract.write_text(changed)
    try:
        refused = paste("changed contract", "new or empty directory", reject=True)
        if row.exists() or "PASS offline proof" in refused or "Mine.transfer rows=" in refused:
            raise AssertionError("continued after compile failure or retained old return.json")
    finally:
        contract.write_text(source)
    if f"circuit sha256={digest}" not in output:
        raise AssertionError(f"missing transfer circuit sha256={digest}")
    shutil.rmtree(build)
    row.write_bytes(previous)
    tests = project / "Tests.lean"
    suite = tests.read_text()
    tests.write_text('import Contract\n')
    try:
        refused = paste("failed return", "Return.lean:", reject=True)
        if row.exists() or "PASS offline proof" in refused:
            raise AssertionError("reused old return.json after Lean failure")
    finally:
        tests.write_text(suite)
