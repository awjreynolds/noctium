"""Mutation checks over freshly generated SDK inputs in the caller's private scratch."""
import json
from pathlib import Path
import runpy
import shutil
import sys

root = Path(__file__).resolve().parents[1]
checker = runpy.run_path(str(root / "scripts/proofs/check-sdk-operation-registry.py"))
work = Path(sys.argv[1])
registry = work / "lean-registry.json"
witness = work / "first"
constructor = work / "ctor"
baseline = (work / "sdk-registry.json").read_bytes()


summary = (work / "sdk-registry.txt").read_text()
if summary != checker["summary"](baseline) or checker["digest"](baseline) not in summary:
    raise AssertionError("SDK summary differs from checked inventory")
for source in json.loads(baseline)["sources"]:
    for op in source["operations"]:
        if summary.count("  " + op["operation"] + " ") != 1:
            raise AssertionError("missing or repeated SDK operation in summary")
        if op["kind"] == "constructor":
            assert op["schemaSha256"] in summary
        else:
            for role in ("binding", "plan", "zkir"):
                name = op[role]
                assert f"{name} SHA-256 {source['files'][name]}" in summary


def changed(path, mutate, expected):
    original = path.read_bytes()
    try:
        value = json.loads(original)
        mutate(value)
        path.write_bytes(checker["encoded"](value))
        try:
            checker["report"](registry, witness, constructor)
        except ValueError as error:
            if expected not in str(error):
                raise
        else:
            raise AssertionError(f"accepted mutation: {expected}")
    finally:
        path.write_bytes(original)


changed(registry, lambda r: r["WitnessSource"].pop(2), "contract inventory mismatch")
changed(registry, lambda r: r["ConstructorPreflight"][0].update(constructor=False), "constructor mismatch")
changed(registry, lambda r: r["WitnessSource"][0].update(declaration="wrong"), "wrong Lean declaration")
changed(registry, lambda r: r["WitnessSource"][0]["entrypoints"][0].update(circuit="wrong"), "circuit mismatch")
changed(witness / "noctium.json", lambda r: r["contracts"][1]["entrypoints"].append(
    {**r["contracts"][1]["entrypoints"][0], "name": "alias"}), "entrypoint inventory mismatch")
changed(constructor / "noctium.json", lambda r: r["contracts"][0]["constructor"]["initializers"].pop(),
        "constructor differs in Impact")
changed(constructor / "noctium.json", lambda r: r["artifacts"][1].update(abiVersion=True),
        "binding ABI or bytes mismatch")
path = witness / "bindings/typescript/TypedWitness.PairCallArguments.claim.ts"
original = path.read_bytes()
try:
    shutil.copyfile(path.with_name("TypedWitness.PairWitness.claim.ts"), path)
    try:
        checker["report"](registry, witness, constructor)
    except ValueError as error:
        if "binding ABI or bytes mismatch" not in str(error):
            raise
    else:
        raise AssertionError("accepted crossed binding for shared circuit")
finally:
    path.write_bytes(original)
extra = witness / "bindings/typescript/Unrequested.ts"
with extra.open("xb") as output:
    output.write(b"export const unrequested = true\n")
try:
    try:
        checker["report"](registry, witness, constructor)
    except ValueError as error:
        if "binding file inventory differs from manifest" not in str(error):
            raise
    else:
        raise AssertionError("accepted unlisted TypeScript binding")
    changed(witness / "noctium.json", lambda m: m["artifacts"].append(
        {"file": extra.relative_to(witness).as_posix(), "role": "rustBinding",
         "sha256": checker["digest"](extra.read_bytes())}), "unexpected binding role or path")
finally:
    extra.unlink()
if checker["report"](registry, witness, constructor) != baseline:
    raise AssertionError("SDK operation registry did not reproduce")
print("SDK registry passed for five entrypoints and five constructors, including ten mutations.")
