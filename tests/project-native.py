import json
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory

from refused import refused

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / ".lake/build/bin/noctium"
TARGET = runpy.run_path(str(ROOT / "scripts/cargo_target.py"))["use_checkout_target"](ROOT)
HOST = TARGET / "debug/noctium-replay"
SECRET = "3567190281"


def check(*args, calls=None, refusal=None, raw=None):
    result = subprocess.run(args, cwd=ROOT, text=True, capture_output=True,
                            input=json.dumps(calls) if calls is not None else raw)
    output = result.stdout + result.stderr
    if SECRET in output:
        raise AssertionError("private input reached the report")
    if refusal is None:
        assert result.returncode == 0, output
    else:
        assert refused(result) and refusal in output, output
    return output


def exercise(work):
    source = work / "Contract.lean"
    source.write_text("""import Noctium.Frontend
open scoped Noctium

noctium_circuit priceInputs where
  public seen : UInt 32
  private secret : UInt 32
  assert eq(secret, seen), "wrong witness"
  output quoted : UInt 32 := seen
end

noctium_contract Quote where
  cell price : UInt 32
  entry update uses priceInputs where
    write price := quoted
  end
  entry verify uses priceInputs where
    read price as current
    assert eq(current, seen), "stale"
  end
end
""")
    bundle = work / "bundle"
    check(CLI, "compile", source, "--output", bundle)
    baseline = work / "baseline.json"
    report = check(CLI, "cost", bundle, "--save", baseline)
    assert "Circuit size is not a ledger fee" in report
    sizes = json.loads(baseline.read_bytes())
    assert [row["operation"] for row in sizes] == ["Quote.update", "Quote.verify"]
    assert all(row["rows"] > 0 and row["k"] > 0 for row in sizes)
    assert sizes[0]["rows"] != sizes[1]["rows"]
    check(CLI, "cost", bundle, "--baseline", baseline)
    check(CLI, "cost", bundle, "--save", baseline, refusal="File exists")
    for changed, message in [
            (sizes[:1], "extra operation Quote.verify"),
            (sizes + [dict(sizes[0], operation="Quote.extra")], "missing operation Quote.extra"),
            (sizes + sizes, "duplicate baseline operation"),
            ([sizes[0], dict(sizes[1], rows=sizes[1]["rows"] - 1)], "Quote.verify rows"),
            ([dict(sizes[0], k=sizes[0]["k"] - 1), sizes[1]], "Quote.update k")]:
        baseline.write_text(json.dumps(changed))
        check(CLI, "cost", bundle, "--baseline", baseline, refusal=message)
    print("PASS per-operation rows, k, growth, missing, extra and duplicate operations")
    call = dict(operation="update", inputs=dict(seen="8", secret="8"), before=dict(price="5"),
                after=dict(price="8"), outputs=dict(quoted="8"), refused=False)
    wrong = dict(call, inputs=dict(seen="8", secret=SECRET))
    refused = dict(wrong, refused=True, after=call["before"], outputs={})
    check(HOST, "replay", bundle, calls=[refused, call])
    untested = check(HOST, "replay", bundle, calls=[refused])
    for operation in ("Quote.update", "Quote.verify"):
        assert f"{operation}: NOT CHECKED, no accepted call in the tests" in untested, untested
    for changed, code, message in [
            (wrong, "CircuitRefused", "Source accepted, circuit refused."),
            (dict(call, refused=True), "CircuitAccepted", "Source refused, circuit accepted.")]:
        output = check(HOST, "replay", bundle, calls=[call, changed],
                       refusal=f"call 2 Quote.update: [{code}]")
        assert message in output, output
    for changed, field in [
            (dict(refused, refused=False), "[CircuitRefused]"),
            (dict(refused, outputs=call["outputs"]), "[RefusedOutputs]"),
            (dict(call, after={}), "[DecodeState]"),
            (dict(wrong, wallet={"key": SECRET}, walletAfter={"key": SECRET}), "[CircuitRefused]"),
            (dict(call, inputs=dict(seen="8")), "[Inputs]"),
            (dict(call, outputs=dict(quoted="7")), "[WrongOutput]"),
            (dict(call, after=dict(price="7")), "[WrongState]"),
            (dict(refused, after=dict(price="8")), "state after refusal")]:
        check(HOST, "replay", bundle, calls=[call, changed],
              refusal=f"call 2 Quote.update: {field}")
    untried = check(HOST, "replay", bundle, calls=[dict(call, changes=[])],
                    refusal="FAIL changed secret: no trial gave its wires another valid value")
    assert untried.endswith("\n2 replay faults\n"), untried
    for seen, secret in [("9", str(2 ** 32)), ("8", "08")]:
        invalid = dict(names=["seen", "secret"], state=None, inputs=dict(seen=seen, secret=secret),
                       before=call["before"], after=call["before"], outputs={}, refused=True)
        report = check(HOST, "replay", bundle, calls=[dict(call, changes=[invalid])],
                       refusal="call 1 Quote.update: changed values: invalid input 'secret'")
        assert "accepted" not in report, report
    other = dict(names=["seen", "secret"], state=None, inputs=dict(seen="9", secret="9"),
                 before=call["before"], after=dict(price="9"), outputs=dict(quoted="9"), refused=False)
    report = check(HOST, "replay", bundle, calls=[dict(call, changes=[other])])
    assert "Quote.update: " in report and "refused by the circuit" in report, report
    assert "Quote.verify: NOT CHECKED, no accepted call in the tests" in report, report
    lie = dict(names=["secret"], state=None, inputs=dict(seen="8", secret=SECRET),
               before=call["before"], after=call["after"], outputs=call["outputs"], refused=False)
    check(HOST, "replay", bundle, calls=[dict(call, changes=[lie])],
          refusal="FAIL changed secret: differs from the source call in [CircuitRefused]")
    print("PASS changed values, unchecked operations and a wrong source verdict")
    print("PASS private witness, refusal, retry, missing input, outputs, state and redaction")
    for file, replacement, reason in [
            ("Quote.update.impact.json", b" ", "plan differs from the compiler record"),
            ("Quote.update.zkir", b"{", "circuit differs from the compiler record"),
            ("noctium.json", b"{", "noctium.json: invalid JSON")]:
        path = bundle / file
        original = path.read_bytes()
        path.write_bytes(original + replacement)
        check(CLI, "cost", bundle, refusal=reason)
        check(HOST, "replay", bundle, calls=[call], refusal=reason)
        path.write_bytes(original)
    for suffix, role in [("impact.json", "plan"), ("zkir", "circuit")]:
        path = bundle / f"Quote.update.{suffix}"
        backup = path.rename(bundle / "saved")
        check(HOST, "check-replay", bundle, refusal=f"Quote.update: {role}: missing. Recompile")
        backup.rename(path)
    for raw, reason in [("[", "incomplete JSON"), ("[!", "invalid JSON")]:
        output = check(HOST, "replay", bundle, raw=raw, refusal=reason)
        assert "Replay input at line 1, column " in output, output
    check(HOST, "check-replay", work / "missing", refusal="noctium.json: missing")
    for args in [("unknown",), ("check-replay", "bad"), ("cost", "--save"), ("replay", "--bad")]:
        check(HOST, args[0], work / "missing", *args[1:], refusal="[Usage] Use check-replay")
    for data in [{}, [{"operation": SECRET}], [dict(call, refused=SECRET)]]:
        check(HOST, "replay", bundle, calls=data, refusal="wrong call fields or types")
    print("PASS plan digest mismatch, malformed artifacts, options and replay input")


def direct_check(work):
    source = work / "Contract.lean"
    source.write_text("""import Noctium.Frontend
open scoped Noctium
noctium_circuit narrow where
  public n : UInt 16
  let low : UInt 8 := cast(UInt 8, n)
end
noctium_contract Narrow where
  entry inspect uses narrow where end
end
""")
    bundle = work / "narrow"
    check(CLI, "compile", source, "--output", bundle)
    row = dict(operation="inspect", inputs={"n": "300"}, before={}, after={}, outputs={}, refused=True)
    check(HOST, "replay", bundle, calls=[row], refusal="[DirectCheck]")
    print("PASS failed cast is not an assertion refusal")


def storage(work):
    for project in ("examples/Token", "tests/ReplayCollections"):
        bundle = work / Path(project).name
        check(CLI, "compile", ROOT / project / "Contract.lean", "--output", bundle)
        check(HOST, "check-replay", bundle)
        check(HOST, "replay", bundle, calls=[], refusal="empty replay")
        print(f"PASS replay support for {project}")
    for source in ["ConstructorLoops"]:
        bundle = work / source
        check(CLI, "compile", ROOT / "tests" / f"{source}.lean", "--output", bundle)
        check(CLI, "cost", bundle)
        check(HOST, "check-replay", bundle)
        check(HOST, "replay", bundle, calls=[], refusal="empty replay")
        print(f"PASS replay support for {source}")
    supported = {
        "AggregateState": ["state composite", "operation pushFields"],
    }
    for source, expected in [
            ("AggregateState", ["operation indexRecordPath", "operation merkleTreeInsertHash", "state merkleTree"]),
            ("ConstructorMerkle", ["constructor merkleInsert", "state merkleTree"]),
            ("NumberedMembers", ["state numberedSet", "operation numberedInsert"])]:
        bundle = work / source
        check(CLI, "compile", ROOT / "tests" / f"{source}.lean", "--output", bundle)
        check(CLI, "cost", bundle)
        for command in ["check-replay", "replay"]:
            output = check(HOST, command, bundle, calls=[], refusal="unsupported native replay")
            for name in supported.get(source, []):
                assert name not in output, (source, name, output)
            for name in expected:
                assert f"{source}." in output and name in output, (source, name, output)
        print(f"PASS named replay limits for {source}")
    for source, operation, inputs, before, after, outputs in [
            ("LedgerLocals", "applyDelta", {"delta": "7"}, {"total": "10", "previous": "0"},
             {"total": "17", "previous": "10"}, {"original": "10", "current": "17", "expected": "17"}),
            ("LedgerLoops", "applyBatch", {"amounts.0": "2", "amounts.1": "4", "amounts.2": "7"},
             {"total": "0"}, {"total": "6247"}, {"sum": "6247"})]:
        bundle = work / source
        check(CLI, "compile", ROOT / "tests" / f"{source}.lean", "--output", bundle)
        call = dict(operation=operation, inputs=inputs, before=before, after=after,
                    outputs=outputs, refused=False)
        check(HOST, "check-replay", bundle)
        check(HOST, "replay", bundle, calls=[call])
        check(HOST, "replay", bundle, calls=[dict(call, after=before)], refusal="state after call")
        print(f"PASS replay and wrong state refusal for {source}")
    for source, bounded in [("CounterRaise", max), ("CounterLower", min)]:
        bundle = work / source
        check(CLI, "compile", ROOT / "tests" / f"{source}.lean", "--output", bundle)
        check(CLI, "cost", bundle)
        check(HOST, "check-replay", bundle)
        for before in (3, 11):
            after = bounded(before, 7)
            call = dict(operation="update", inputs=dict(limit="7"), before=dict(total=str(before)),
                        after=dict(total=str(after)), outputs={}, refused=False)
            check(HOST, "replay", bundle, calls=[call])
            check(HOST, "replay", bundle, calls=[dict(call, after=dict(total=str(after + 1)))],
                  refusal=f"call 1 {source}.update: [WrongState]")
        print(f"PASS replay and wrong state refusal for {source}")


if __name__ == "__main__":
    scratch = ROOT / "build/experiments"
    scratch.mkdir(exist_ok=True, parents=True)
    with TemporaryDirectory(dir=scratch) as directory:
        exercise(Path(directory))
        storage(Path(directory))
        direct_check(Path(directory))
