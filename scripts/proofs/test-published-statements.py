import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
DRIVER = "scripts/proofs/published-statements.py"
CHECK = runpy.run_path(str(ROOT / DRIVER))
NAME = "Noctium.EffectCall.iff_source"
SOURCE = "proofs/EffectCallExact.lean"


def faults(value):
    for key in list(value) if isinstance(value, dict) else range(len(value)):
        original = value[key]
        if isinstance(original, (list, dict)):
            yield from faults(original)
        value[key] = "changed"
        yield
        del value[key]
        yield
        if isinstance(value, list):
            value.insert(key, original)
            value.insert(key, original)
            yield
            del value[key]
        else:
            value[key] = original
            value[f"extra-{key}"] = original
            yield
            del value[f"extra-{key}"]
    if value == []:
        value.append("added")
        yield
        value.pop()


def fields():
    record = CHECK["RECORD"]
    content = json.loads(record.read_text())
    stable = json.dumps(content, sort_keys=True)
    diff = CHECK["differences"]
    assert not list(diff(record, stable, stable))
    count = 0
    for _ in faults(content):
        assert next(diff(record, json.dumps(content, sort_keys=True), stable), None)
        count += 1
    assert json.dumps(content, sort_keys=True) == stable
    print(f"Rejected {count} field and list mutations", flush=True)
    trust = CHECK["TRUST"].read_text()
    rows = content["theorems"]
    assert CHECK["trust_page"](trust, rows) == trust
    for line in trust.splitlines():
        if line.startswith("| ") and not line.startswith(("| ---", "| You trust", "| Model")):
            for change in ("", "unknown", line.split("|")[-2] + ", unknown"):
                damaged = trust.replace(line, "|".join(line.split("|")[:-2] + [change, ""]))
                assert CHECK["trust_page"](damaged, rows) != damaged, line
    print("Rejected missing, replaced and extra trust links in every row", flush=True)


def once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


def trials(work, lean):
    original = (ROOT / SOURCE).read_text()
    for path in (DRIVER, "scripts/check-reader-pages.py"):
        (work / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(ROOT / path, work / path)
    (work / "docs").mkdir()
    (work / "docs/compiler.md").write_text("")
    output = work / "record.json"
    env = dict(os.environ, NOCTIUM_PUBLISHED_STATEMENTS=str(output))
    paths = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(work), *paths])
    template = (ROOT / CHECK["SOURCE"]).read_text()
    template = "\n".join(
        line for line in template.splitlines()
        if not line.startswith("import proofs.") or line == "import proofs.StatementFingerprint"
    )
    page = work / "docs/proofs.md"

    def generate(source, module="EffectCallExact", error=None):
        path = f"{module}.lean"
        (work / path).write_text(source)
        page.write_text(f"[`iff_source`](../{path})\n")
        (work / "Inspect.lean").write_text(f"import {module}\n" + template)
        subprocess.run([*lean, "-o", f"{module}.olean", path], cwd=work, env=env, check=True)
        output.unlink(missing_ok=True)
        task = subprocess.run([*lean, "Inspect.lean"], cwd=work, env=env,
                              capture_output=True, text=True)
        message = task.stdout + task.stderr
        if error:
            assert task.returncode == 1 and error in message and not output.exists(), message
            print(f"Rejected {error}", flush=True)
            return
        assert task.returncode == 0, message
        return output.read_text()

    base = generate(original)
    expected = next(r for r in json.loads(CHECK["RECORD"].read_text())["theorems"] if r["name"] == NAME)
    assert json.loads(base)["theorems"] == [expected], json.loads(base)["theorems"]
    print(f"Matched published {NAME}", flush=True)
    for source, fault in [
        (once(original, "(checkSizes call).toOption.isSome",
              "((checkSizes call).toOption.isSome || decls.isEmpty)"), "Noctium.EffectCall.checkIn"),
        (once(original, "theorem iff_source (", "theorem iff_source (extra : True) ("), "extra"),
    ]:
        result = generate(source)
        changes = "".join(CHECK["differences"](CHECK["RECORD"], base, result))
        assert f"changed theorem {NAME}" in changes and fault in changes, changes
        assert json.loads(base)["theorems"][0]["fingerprint"] != json.loads(result)["theorems"][0]["fingerprint"]
        print(f"Rejected {fault} in {NAME} after Lean accepted the proof", flush=True)
    proof = "⟨to_called checked encoded, to_accepted checked modulus law hash encoded⟩"
    axiom = once(original, "theorem iff_source (", "axiom extraAssumption : False\ntheorem iff_source (")
    generate(once(axiom, proof, "False.elim extraAssumption"), error="unapproved axiom Noctium.EffectCall.extraAssumption")
    generate(once(original, "theorem iff_source (", "theorem renamed ("), error="does not declare iff_source")
    assert generate(once(original, proof, f"Iff.symm (Iff.symm {proof})")) == base
    print("Accepted a pure proof rewrite", flush=True)
    assert generate(original, "Moved") == base
    print("Accepted a moved Lean module", flush=True)
    page.write_text(page.read_text() + "[`ghost`](../Moved.lean)\n")
    try:
        CHECK["published"](work)
    except ValueError as error:
        assert "does not declare ghost" in str(error), error
    else:
        raise AssertionError("accepted nonexistent theorem ghost")
    print("Rejected nonexistent theorem ghost", flush=True)
    assert generate(original) == base
    print("Restored original statement, proof and definitions", flush=True)


def review(work, lean):
    failed = []

    def expect(number, ok):
        print(f"Review {number}: {'PASS' if ok else 'FAIL'}", flush=True)
        if not ok:
            failed.append(number)

    trust = (ROOT / "docs/trust.md").read_text()
    def refused(action, word):
        try:
            action()
        except ValueError as error:
            return word in str(error)
        return False

    (work / "docs").mkdir()
    page = work / "docs/compiler.md"
    (work / "docs/proofs.md").write_text("")
    source = work / "Example.lean"
    original = "namespace Noctium.EffectCall\ntheorem iff_source : True := trivial\nend Noctium.EffectCall\n"
    source.write_text(original)
    link = "[`iff_source`](../Example.lean)\n"
    page.write_text(link + "The theorem is [`ghost`](../Example.lean#L1).")
    expect(2, refused(lambda: CHECK["published"](work), "ghost"))
    page.write_text(link)
    names = CHECK["published"](work)
    for extra in ["/-\nnamespace Example\n-/", "namespace Example\nend Example"]:
        source.write_text(original + extra)
        expect(3, CHECK["published"](work) == names)
    expect(5, refused(lambda: CHECK["trust_page"](trust + "|Extra trust | scope | evidence | ghost |", []), "Extra trust"))

    env = dict(os.environ, LEAN_PATH=str(work) + os.pathsep + os.environ["LEAN_PATH"])
    def compile_module(name, text):
        (work / f"{name}.lean").write_text(text)
        subprocess.run([*lean, "-o", f"{name}.olean", f"{name}.lean"], cwd=work, env=env, check=True)

    def sample(left, right):
        for module, value in [("P", left), ("Q", right)]:
            compile_module(module, f"namespace Demo\nprivate def guard : Prop := {value}\nend Demo\ndef {module} := Demo.guard\n")
        compile_module("Claims", """import P
import Q
def OpenZeppelinPort.ConfidentialTokenNative.Coordinates : Prop := True
def Demo.Coordinates : Prop := True
theorem swap : (P ∧ ¬Q) → True := fun _ => trivial
theorem both (law : OpenZeppelinPort.ConfidentialTokenNative.Coordinates ∧ True) : True := law.2
theorem other (law : Demo.Coordinates) : Demo.Coordinates := law
""")
        compile_module("Read", """import Claims
import proofs.StatementFingerprint
open Lean
run_cmd do
  let result ← Elab.Command.liftTermElabM <| PublishedStatements.manifest ["swap", "both", "other"]
  IO.FS.writeFile "sample.json" result.compress
""")
        return json.loads((work / "sample.json").read_text())["theorems"]

    first, both, other = sample("True", "False")
    expect(1, first["fingerprint"] != sample("False", "True")[0]["fingerprint"])
    expect(4, refused(lambda: CHECK["trust_page"](trust, [other]), "Demo.Coordinates"))
    row = next(line for line in CHECK["trust_page"](trust, [both]).splitlines()
               if line.startswith("| Hash and curve"))
    expect(4, row.endswith("| `both` |"))
    assert not failed, failed


def main():
    os.chdir(ROOT)
    fields()
    runner = runpy.run_path("scripts/check-unrun-lean.py")
    graph = runner["imports"](ROOT, {p for p in runner["repository_files"](ROOT) if p.endswith(".lean")})
    jobs = runner["jobs_for"]([SOURCE, "proofs/StatementFingerprint.lean"], graph)
    del jobs[("proofs.EffectCallExact", SOURCE)]
    parent = ROOT / "build/experiments"
    parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=parent) as tmp:
        scratch = Path(tmp)
        modules = runner["imported_modules"]({p for _, p in jobs} | {CHECK["SOURCE"], SOURCE})
        lean = runner["lean_command"](scratch, modules)
        runner["emit_token"]([source for _, source in jobs], scratch)
        if runner["compile_jobs"](lean, jobs, {}, 4, scratch):
            raise SystemExit("import failed")
        with TemporaryDirectory(dir=parent) as work:
            review(Path(work), lean)
        with TemporaryDirectory(dir=parent) as work:
            trials(Path(work), lean)


if __name__ == "__main__":
    main()
