"""Exercise the real qualification wrappers with fast stand-ins for slow stages."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import textwrap
import unittest

ROOT = Path(__file__).resolve().parents[1]
SDK = Path("sdk/typescript/test")
# The step keeps the summary for the Chrome report, so the command continues on the next line.
LOCALNET = f'python3 -B {SDK}/localnet.py "$SDK_WORK/replay" \\'


class QualificationStages(unittest.TestCase):
    def test_indexer_step_installs_the_block_reader_before_recording(self):
        workflow = (ROOT / ".github/workflows/sdk-linux-qualification.yml").read_text()
        recorder = "python3 -B scripts/localnet/record-browser-indexer-state.py"
        step, = (step for step in workflow.split("\n      - ") if recorder in step)
        self.assertIn("npm ci --prefix scripts/preview --ignore-scripts", step.split(recorder)[0])

    def test_hosted_job_uploads_only_the_public_records(self):
        workflow = (ROOT / ".github/workflows/sdk-linux-qualification.yml").read_text()
        steps = workflow.split("\n      - ")
        uploads = [i for i, step in enumerate(steps) if "actions/upload-artifact@" in step]
        self.assertEqual(workflow.count("actions/upload-artifact@"), 3)
        self.assertEqual(len(uploads), 3)
        expected = (
            ("Upload the Chrome report", "host-conformance-browser", ["browser.json"]),
            ("Upload the Chrome and indexer record", "indexer-sdk-state", [
                "indexer-sdk-state/indexer-sdk-state-fixture.json",
                "indexer-sdk-state/indexer-sdk-state-receipt.json",
            ]),
            ("Upload the Rust and Chrome recovery record", "k7-host-recovery", ["k7-host-recovery-receipt.json"]),
        )
        for index in (*uploads, uploads[1] - 1, uploads[2] - 1):
            self.assertNotRegex(steps[index], r"(?m)^\s*(?:if|continue-on-error):")
        for index, (title, name, files) in zip(uploads, expected, strict=True):
            step = steps[index]
            self.assertEqual(step.splitlines()[0], "name: " + title)
            paths = ["${{ runner.temp }}/" + file for file in files]
            value = paths[0] if len(paths) == 1 else "|\n            " + "\n            ".join(paths)
            self.assertEqual(step.split("        with:\n", 1)[1].rstrip(),
                             f"          name: {name}\n          path: {value}\n          if-no-files-found: error")
        for index, script in zip(uploads[1:], ("record-browser-indexer-state.py", "record-host-recovery.py"), strict=True):
            step = steps[index - 1]
            self.assertIn("scripts/localnet/" + script, step)
            self.assertNotRegex(step, r"\btee\b")

    def test_workflow_requires_preflight_in_the_selected_policy_before_ledger(self):
        workflow = (ROOT / ".github/workflows/sdk-linux-qualification.yml").read_text()
        steps = workflow.split("\n      - ")
        commands = (
            f'bash {SDK}/prepare-localnet.sh "$SDK_WORK/replay" "$SDK_WORK/package/"*.tgz',
            'python3 -B scripts/proofs/check-named-sdk-readbacks.py "$SDK_WORK/replay/scalar-profile"',
            f'python3 -B {SDK}/check-live-qualification.py "$SDK_WORK/replay"',
            LOCALNET,
        )
        previous = (-1, -1)
        for command in commands:
            with self.subTest(command=command):
                matching = [
                    (step_index, line_index, step)
                    for step_index, step in enumerate(steps)
                    for line_index, line in enumerate(step.splitlines())
                    if line.strip().removeprefix("run: ") == command
                ]
                self.assertEqual(len(matching), 1)
                step_index, line_index, step = matching[0]
                self.assertGreater((step_index, line_index), previous)
                previous = step_index, line_index
                self.assertNotRegex(step, r"(?m)^        (?:if|continue-on-error):")
                self.assertRegex(
                    step,
                    r"(?m)^        env:\n(?:^          .*\n)*"
                    r"^          NOCTIUM_SDK_POLICY: \$\{\{ inputs\.policy \}\}$",
                )

    def test_workflow_requires_browser_maintenance_after_the_ledger_replay(self):
        workflow = (ROOT / ".github/workflows/sdk-linux-qualification.yml").read_text()
        steps = workflow.split("\n      - ")

        def step_with(command):
            found = [i for i, step in enumerate(steps)
                     if any(line.strip().removeprefix("run: ") == command for line in step.splitlines())]
            self.assertEqual(len(found), 1, command)
            return found[0]

        live = step_with('bash sdk/web/tests/qualify-maintenance.sh "$SDK_WORK"')
        self.assertGreater(live, step_with(LOCALNET))
        self.assertNotRegex(steps[live], r"(?m)^        (?:if|continue-on-error):")
        self.assertNotIn("||", steps[live])

    def test_the_node_writer_is_terminated_only_on_request(self):
        workflow = (ROOT / ".github/workflows/sdk-linux-qualification.yml").read_text()
        step, = (step for step in workflow.split("\n      - ") if LOCALNET in step)
        self.assertRegex(workflow, r"      terminate_node_writer:\n.*\n        type: boolean\n        default: false\n")
        self.assertIn("NOCTIUM_CRASH_AFTER_ACCEPTANCE: "
                      "${{ inputs.terminate_node_writer && '1' || '0' }}\n", step)

    def test_ledger_replay_step_keeps_the_failure_and_the_summary(self):
        workflow = (ROOT / ".github/workflows/sdk-linux-qualification.yml").read_text()
        step, = (step for step in workflow.split("\n      - ") if LOCALNET in step)
        body = textwrap.dedent(step.split("        run: |\n")[1])
        for code in (0, 3):
            with self.subTest(code=code), tempfile.TemporaryDirectory() as directory:
                fake = Path(directory) / "python3"
                fake.write_text(f"#!/bin/sh\necho summary >&2\nexit {code}\n")
                fake.chmod(0o700)
                result = subprocess.run(
                    ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", body],
                    check=False, capture_output=True, text=True, env=dict(
                        os.environ, SDK_WORK=directory, RUNNER_TEMP=directory,
                        PATH=f"{directory}:{os.environ['PATH']}"))
                self.assertEqual(result.returncode, code)
                self.assertEqual(result.stderr, "summary\n")
                self.assertEqual((Path(directory) / "localnet.txt").read_text(), "summary\n")

    def test_browser_maintenance_stops_at_the_first_failure(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            script = root / "sdk/web/tests/qualify-maintenance.sh"
            work = root / "work"

            def write(path, body):
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("#!/usr/bin/env bash\nset -eu\n" + body + "\n")
                path.chmod(0o700)

            script.parent.mkdir(parents=True)
            shutil.copy2(ROOT / "sdk/web/tests/qualify-maintenance.sh", script)
            # The real environment file leaves the caller's shell options alone.
            (root / "scripts").mkdir()
            (root / "scripts/noctium-dev-env.sh").write_text(f'export NOCTIUM_CHECKOUT="{root}"\n')
            write(root / "scripts/proofs/build-verifier-maintenance-bundles.sh",
                  'echo bundles >> trace; [[ $FAIL != bundles ]]')
            write(work / "package/sdk.tgz", "package")
            write(work / "public-parameters/dust/11/spend.prover", "")
            write(work / "public-parameters/bls_midnight_2p12", "")
            write(work / "zkir/bin/zkir", "")
            for name in ("cargo", "npm"):
                write(root / "bin" / name, ":")
            write(root / "bin/curl", 'echo parameter >> parameters; for last; do :; done; touch "$last"')
            write(root / "bin/python3", '''
if [[ $1 == -c ]]; then echo pinned; exit; fi
[[ "$*" == *"--live-browser-proposal "* && "$*" == *" --sdk-sha256 pinned "* && "$*" == *" --chrome chrome" ]]
echo live >> trace
[[ $FAIL != live ]]
echo browser-report''')
            write(root / "bin/node", '''
if [[ $1 == */staged-target.mjs ]]; then echo target >> trace; [[ $FAIL != target ]]; exit; fi
grep -qx browser-report "$2"
echo reader >> trace
[[ $FAIL != reader ]]''')
            stages = ("bundles", "target", "live", "reader")
            for fail in (*stages, "none"):
                with self.subTest(fail=fail):
                    for path in (root / "trace", root / "parameters"):
                        path.unlink(missing_ok=True)
                    result = subprocess.run(["bash", script, work], check=False, capture_output=True, text=True, env=dict(
                        os.environ, FAIL=fail, CHROME="chrome", PATH=f"{root / 'bin'}:{os.environ['PATH']}"))
                    reached = stages if fail == "none" else stages[:stages.index(fail) + 1]
                    self.assertEqual(tuple((root / "trace").read_text().split()), reached, result.stderr)
                    self.assertEqual(result.returncode == 0, fail == "none")
                    self.assertEqual("browser-report" in result.stdout, fail == "none")

    def test_only_a_checked_archive_reaches_the_ledger(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)

            def script(name, body):
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("#!/usr/bin/env bash\nset -eu\n" + body + "\n")
                path.chmod(0o700)

            for name in ("qualify", "localnet", "prepare-localnet", "check-qualification-package"):
                path = SDK / (name + ".sh")
                (root / SDK).mkdir(parents=True, exist_ok=True)
                shutil.copy2(ROOT / path, root / path)
            script("scripts/noctium-dev-env.sh", 'export CARGO_TARGET_DIR="$PWD/target"')
            for name in ("lake", "npm", "wasm-bindgen", "chrome"):
                script("bin/" + name, ":")
            for name in ("tsc", "esbuild"):
                script("sdk/typescript/node_modules/.bin/" + name, ":")
            script("bin/node", """
case "$1" in
  -p) echo 24 ;;
  sdk/typescript/test/scalar-processor-matrix.mjs)
    [[ "$NOCTIUM_SCALAR_MATRIX" == "$2/scalar-profile/sdk-scalar-matrix.tsv" ]]
    grep -qx checked "$2/ready"
    echo matrix >> trace
    [[ $FAIL != matrix ]] ;;
  sdk/typescript/pack.mjs)
    echo pack >> trace
    if [[ $FAIL != missing ]]; then echo package > "$2/client.tgz"; fi ;;
esac""")
            script("bin/cargo", """
if [[ "$2" == rustc ]]; then
  [[ "$*" == *" --locked "* && "$*" == *" --features localnet "* ]]
  echo runtime >> trace
fi""")
            script("tests/typescript-bindings.sh", """
[[ "$#" == 1 && "$1" == --native-constructor ]]
grep -qx runtime trace
echo bindings >> trace
[[ $FAIL != bindings ]]""")
            script("tests/typescript-map-readback.sh", """
grep -qx bindings trace
echo map >> trace
[[ $FAIL != map ]]""")
            for name in ("sdk/node/tests/proof-replay.sh",
                         "sdk/web/tests/proof-replay.sh"):
                script(name, ":")
            for name in ("installed", "journal"):
                script(SDK / (name + ".sh"), f'''
test "$(cat "$1")" = package
echo {name} >> trace
[[ $FAIL != {name} ]]''')
            script("scripts/proofs/replay-sdk-boundaries.sh", "echo boundary")
            script("scripts/proofs/replay-sdk-scalar.sh", '''
grep -qx boundary "$NOCTIUM_SDK_BOUNDARY_REPORT"
echo proofs >> trace
[[ $FAIL != proofs ]]''')
            script(SDK / "prepare-replay-build.sh", '''
test "$(cat "$2")" = package
grep -qx covered "$1/sdk-coverage.json"
echo checked > "$1/ready"''')
            script("bin/python3", '''
if [[ "$2" == scripts/proofs/sdk-operation-coverage.py ]]; then
  [[ "$1" == -B && "$3" == */scalar-profile && "$4" == --policy && "$#" == 5 ]]
  echo policy >> trace
  if [[ "$FAIL" == strict ]]; then
    [[ "$5" == sdk-strict-v1 ]] || exit 2
    echo "missing SDK evidence" >&2
    exit 1
  fi
  [[ "$5" == sdk-development-v1 ]]
  echo covered
  exit 0
fi
[[ "$1" == -B && "$#" == 3 ]]
grep -qx checked "$3/ready"
grep -qx sdk-development-v1 "$3/sdk-policy"
case "$2" in
  sdk/typescript/test/check-live-qualification.py)
    echo preflight >> trace
    [[ $FAIL != preflight ]] ;;
  sdk/typescript/test/localnet.py)
    echo ledger >> trace ;;
  *) exit 2 ;;
esac''')
            stages = [
                "runtime", "bindings", "map", "pack", "installed", "journal", "proofs",
                "policy", "matrix", "preflight", "ledger",
            ]
            for failure, count in (("bindings", 2), ("map", 3), ("missing", 4), ("installed", 5),
                                   ("journal", 6), ("proofs", 7), ("strict", 8), ("matrix", 9),
                                   ("preflight", 10), ("none", 11)):
                with self.subTest(failure=failure):
                    (root / "trace").write_text("")
                    env = dict(os.environ, PATH=f"{root}/bin:{os.environ['PATH']}", FAIL=failure,
                               NOCTIUM_REPLAY_FIXTURE=directory, NOCTIUM_REPLAY_PARAMETERS=directory,
                               CHROME=str(root / "bin/chrome"))
                    env.pop("NOCTIUM_SDK_POLICY", None)
                    if failure == "strict":
                        env["NOCTIUM_SDK_POLICY"] = "sdk-strict-v1"
                    result = subprocess.run(["bash", SDK / "qualify.sh"], cwd=root, env=env,
                                            capture_output=True, text=True)
                    if failure == "strict":
                        self.assertEqual(result.returncode, 1)
                        self.assertIn("missing SDK evidence", result.stderr)
                    self.assertEqual(result.returncode == 0, failure == "none", result.stderr)
                    self.assertEqual((root / "trace").read_text().splitlines(), stages[:count])
                    self.assertFalse(list((root / "build/experiments").iterdir()))


if __name__ == "__main__":
    unittest.main()
