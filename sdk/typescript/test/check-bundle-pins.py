"""Build the SDK browser bundles from this checkout and compare them with the pins of the replay.

The ledger replay refuses a build whose bytes differ from the pins in replay_graph.py and
replay_corpus.py. Those replays run seldom, so a pin can go stale without notice. This check needs
only Node packages. It builds no Rust, WebAssembly or native addon, and starts no ledger. It prints
every pin that differs, with the value of this checkout. The client binding is a committed copy of
compiler output. Pass --compile to emit it again with the compiler of this checkout.
"""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import replay_corpus
import replay_graph
from replay_evidence import shared_graph

ROOT = Path(__file__).resolve().parents[3]
SDK = ROOT / "sdk/typescript"
TOOLS = SDK / "node_modules/.bin"
BINDING = "TypedWitness.ScalarWitness.claim.ts"
TARGET = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
# The replay copies these files unchanged.
COPIED = {
    ("replay_graph", "LIVE_GRAPH_SOURCES", "fixture"): "sdk/typescript/test/proof/scalar-fixture.mjs",
    ("replay_corpus", "REPLAY_BOOTSTRAP", "browserBootstrap"): "sdk/web/tests/witness-smoke.html",
    ("replay_corpus", "REPLAY_BOOTSTRAP", "browserController"): "sdk/web/tests/run-localnet.py",
    ("replay_corpus", "REPLAY_NODE_ADAPTER"): "sdk/node/transaction.mjs",
    ("replay_corpus", "REPLAY_WORKERS", "nodeWorker"): "sdk/node/tests/localnet-replay.mjs",
    ("replay_corpus", "REPLAY_WORKERS", "nodeRunner"): "sdk/node/tests/replay-worker.mjs",
    ("replay_corpus", "REPLAY_WORKERS", "browserWorker"): "sdk/web/tests/transaction-replay.mjs",
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(*command, cwd=ROOT):
    subprocess.run([str(part) for part in command], cwd=cwd, check=True, stdout=sys.stderr)


def pins(modules=(replay_graph, replay_corpus)):
    """Every pin of a current bundle, by module, constant and entry. A new constant is included."""
    found = {}
    for module in modules:
        name = module.__name__
        for constant, value in vars(module).items():
            live = name == "replay_graph" and constant.isupper()
            current = live or constant.startswith("REPLAY_")
            if current and isinstance(value, dict):
                found.update({(name, constant, entry): pin for entry, pin in value.items()})
            elif current:
                found[name, constant] = value
    return found


def compile_binding(work):
    """Emit the client binding with the compiler of this checkout."""
    compiler = ROOT / ".lake/build/bin/noctium"
    if not compiler.is_file():
        raise SystemExit("run `lake build noctium` first")
    run(compiler, "compile", "contracts/WitnessSource.lean", "--target", TARGET, "--emit", "ledger",
        "--emit", "witness", "--bindings", "typescript", "--output", work / "compiled")
    return work / "compiled/bindings/typescript" / BINDING


def build(work, binding):
    """Build the bundles in the layout of the installed archive. Return their digests by pin."""
    package = work / "node_modules/@noctium/sdk"
    run(TOOLS / "tsc", "-p", SDK / "tsconfig.json", "--outDir", package / "typescript/dist")
    (work / "web").mkdir()
    (package / "web").mkdir()
    shutil.copy(ROOT / "sdk/web/transaction.mjs", package / "web")
    exports = {".": "./typescript/dist/index.js",
               "./transaction-host": "./typescript/dist/transaction-host.js"}
    (package / "package.json").write_text(json.dumps({"type": "module", "exports": exports}))
    sources = {"application": SDK / "test/proof/app.ts", "recovery": SDK / "test/proof/recover.ts",
               "binding": binding}
    built = {("replay_graph", "LIVE_GRAPH_SOURCES", name): digest(path)
             for name, path in sources.items()}
    built.update({pin: digest(ROOT / path) for pin, path in COPIED.items() if pin in pins()})
    built.update({("replay_graph", "LIVE_GRAPH_SDK", name): digest(package / name)
                  for name in replay_graph.LIVE_GRAPH_SDK if (package / name).is_file()})
    # The esbuild comments name the paths, so both commands run in the work directory.
    run(TOOLS / "esbuild", "node_modules/@noctium/sdk/web/transaction.mjs", "--bundle",
        "--format=esm", "--platform=browser", "--outfile=web/transaction.mjs", cwd=work)
    built["replay_corpus", "REPLAY_BROWSER_ADAPTER"] = digest(work / "web/transaction.mjs")
    reviewed = replay_graph.LIVE_GRAPH_SOURCES
    if any(built["replay_graph", "LIVE_GRAPH_SOURCES", name] != reviewed.get(name)
           for name in sources):
        print("The graph was not bundled. First correct LIVE_GRAPH_SOURCES and the equal pins in "
              "shared-client.mjs.", file=sys.stderr)
        return built
    for path in sources.values():
        shutil.copy(path, work)
    run("node", SDK / "test/shared-client.mjs", work)
    built.update({("replay_graph", "LIVE_GRAPH_OUTPUTS", name): pin
                  for name, pin in shared_graph(work).items()})
    return built


def differences(pinned, built):
    """Name each pin that differs from the build, each pin without a build, and each new output."""
    lines = []
    for pin in sorted(pinned.keys() | built.keys()):
        if pinned.get(pin) != built.get(pin):
            lines.append(f"{'.'.join(pin[:2])}{f'[{pin[2]}]' if len(pin) > 2 else ''}: "
                         f"pinned {pinned.get(pin, 'nothing')}, built {built.get(pin, 'nothing')}")
    return lines


def unresolved(lines, waiting):
    remaining = []
    for line in lines:
        module = line.split(".", 1)[0]
        path = f"sdk/typescript/test/{module}.py"
        item = waiting.get(path)
        if item and item["step"] == "R5" and line in item["reason"].splitlines():
            print(f"{path}: needs evidence from R5: {line}")
        else:
            remaining.append(line)
    return remaining


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.partition("\n")[0])
    parser.add_argument("--compile", action="store_true",
                        help="emit the client binding with the compiler of this checkout")
    parser.add_argument("--report-pending", action="store_true")
    args = parser.parse_args(argv)
    if not (TOOLS / "esbuild").exists():
        raise SystemExit("run `npm ci --prefix sdk/typescript --ignore-scripts` first")
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="bundle-pins.", dir=scratch) as directory:
        work = Path(directory)
        binding = compile_binding(work) if args.compile else SDK / "test/generated" / BINDING
        lines = differences(pins(), build(work, binding))
    if args.report_pending:
        sys.path.insert(0, str(ROOT / "scripts"))
        import pending_evidence
        outstanding = unresolved(lines, pending_evidence.check(ROOT))
        if lines and not outstanding:
            print(f"{len(lines)} differences need evidence. No SDK replay credit.")
            return
        lines = outstanding
    if lines:
        print("\n".join(lines), file=sys.stderr)
        raise SystemExit(f"{len(lines)} SDK bundle pins are stale")
    print(f"{len(pins())} SDK bundle pins match this checkout")


if __name__ == "__main__":
    main()
