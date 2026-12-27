"""Copy runtime snapshots into the paused packages and regenerate their target pins."""
import json
from pathlib import Path
import runpy
import shutil
import tempfile

shared = runpy.run_path(str(Path(__file__).with_name("regenerate-snapshot-fixtures.py")))
ROOT, replay, digest = shared["ROOT"], shared["replay"], shared["digest"]
SWIFT = ROOT / "sdk/swift/Tests/NoctiumTests"
FIXTURES = SWIFT / "Fixtures"
ANDROID = ROOT / "sdk/android/tests"
MANIFEST = ANDROID / "collection-pages-fixture.json"


def update_manifest(files):
    manifest = json.loads(MANIFEST.read_text())

    def update(entry):
        if "sha256" in entry:
            entry["sha256"] = digest(files[entry["file"]])
        else:
            for value in entry.values():
                if isinstance(value, dict):
                    update(value)

    update(manifest)
    MANIFEST.write_text(json.dumps(manifest, indent=2) + "\n")


def refresh_scalar_copies():
    writer = runpy.run_path(str(ROOT / "scripts/proofs/write-scalar-states.py"))
    states = json.loads((writer["STATES"] / "states.json").read_bytes())
    registry = ROOT / "docs/compatibility/runtime-suites.json"
    before = json.loads(registry.read_bytes())
    previous = before["groups"]["paused-hosts"]["scalarState"]
    for name in writer["HOST_COPIES"].keys() - writer["COPIES"].keys():
        path = ROOT / name
        text = path.read_text()
        old = states if states["callSha256"] in text else previous
        path.write_text(writer["copied"](text, name, old, states))
    if previous["callSha256"] != states["callSha256"]:
        registry.write_text(registry.read_text().replace(previous["callSha256"], states["callSha256"]))


def refresh(scratch):
    refresh_scalar_copies()
    source = str((ANDROID / "CollectionPages.lean").relative_to(ROOT))
    recipes = json.loads(replay["RECIPES"].read_text())["committed"]
    origins = {p: r for p, r in replay["committed_origins"](recipes).items() if FIXTURES in p.parents}
    replay["build_compiler"](replay["origin_sources"](origins) | {source})
    before = {p: digest(p) for p in FIXTURES.rglob("*") if p.is_file()}
    shutil.copytree(shared["FIXTURES"], FIXTURES, dirs_exist_ok=True)
    for path, fresh in replay["compare_artifacts"](origins)[1].items():
        if fresh is None:
            raise ValueError(f"no current output for {path}")
        shutil.copyfile(fresh, path)
    shared["update_pins"](before, {p: digest(p) for p in before}, sorted(SWIFT.glob("*.swift")))
    plan = replay["origin_output"]({"source": source, "roles": ["ledger"]})[1]
    plan = plan / "AndroidCollectionPages.inspect.impact.json"
    named = {p.name: p for p in [ANDROID / "CollectionPages.lean", plan,
                                 *shared["PAGES"].glob("*.state"), *ANDROID.glob("*.state")]}
    update_manifest(named)
    shared["run_exporter"]("collection_reads", "android_collection_snapshot_transitions",
                           {"NOCTIUM_ANDROID_COLLECTION_PLAN": plan,
                            "NOCTIUM_ANDROID_COLLECTION_EXPORT": scratch})
    for state in scratch.glob("*.state"):
        shutil.copyfile(state, ANDROID / state.name)
    update_manifest(named)


if __name__ == "__main__":
    replay["STATE"].mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=replay["STATE"]) as scratch:
        refresh(Path(scratch) / "android")
