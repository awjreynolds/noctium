import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
CHECK = Path(os.environ.get('STOP_CHECK_SCRIPT', str(ROOT / 'scripts/check-emergency-stop.py')))
CLAIM = 'examples/EitherKey/CLAIM.md'
SOURCE = 'proofs/EitherKeySource.lean'
RULES = 'proofs/EitherKeyRules.lean'
TRACE = 'docs/development/stop-trace.json'
PLAN = 'scripts/proofs/check-either-key-plan.sh'
RECORD = json.loads((ROOT / TRACE).read_text())
FILES = RECORD['files']
PLAN_DIGEST = RECORD['live']['planSha256']
SOURCE_LINE = hashlib.sha256((ROOT / SOURCE).read_bytes()).hexdigest() + '  ' + SOURCE
ONLY = 'EitherKeySourceCheats.only_a_breaks_accepts: [propext, Classical.choice, Quot.sound]'
REPEAT = 'EitherKeySourceCheats.repeat_breaks_accepts: [propext, Classical.choice, Quot.sound]'
LEAK = 'EitherKeyLeak, published digest: 49 fields, 6 public reads with code A, codes differ in fields [29, 30, 31, 32, 33, 34, 35, 36]'
CIRCUIT = 'PASS 13698 bytes of proofs/EitherKeyBytes.lean equal /scratch/Contract/EitherKey.stop.zkir'
KERNEL = 'EitherKeyProof.rules: [propext, Classical.choice, Quot.sound]'
PARTS = ('source theorem', 'only-A refusal', 'repeat refusal', 'public-read leak refusal', 'exact circuit', 'circuit theorem',
         'plan comparison', 'plan theorem')
LINES = (SOURCE_LINE, ONLY, REPEAT, LEAK, CIRCUIT, KERNEL)
COMPARED = 'COMPARED 3978 bytes with the plan of the typed contract'
PLAN_THEOREM = 'KERNEL EitherKeyPlan.file_is_the_plan_of_stop: [propext, Classical.choice, Quot.sound]'
FIELDS = ('schemaVersion', 'contractName', 'entrypoint', 'nativeCircuitFile', 'target', 'targetProfile',
          'stateLayout', 'state', 'constructor', 'circuit', 'fifteenth')
REFUSED = tuple(f'KERNEL REFUSED {fault}' for fault in ('slot', 'code', 'missing', 'order', 'other',
                                                       *(f'field {name}' for name in FIELDS)))
EMITTED = f'SHA-256 {PLAN_DIGEST} EitherKey.stop.impact.json'
PLAN_LINES = (COMPARED, EMITTED, PLAN_THEOREM, *REFUSED)


class EmergencyStop(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        for name in (CLAIM, TRACE, *FILES):
            target = self.root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / name, target)
        self.replay = self.root / 'scripts/proofs/replay-either-key.sh'
        self.plan = self.replay.with_name('check-either-key-plan.sh')
        self.write_plan(PLAN_LINES)

    def tearDown(self):
        self.temp.cleanup()

    def write_plan(self, lines, exit_code=0):
        self.plan.write_text("#!/usr/bin/env bash\ncat <<'LOG'\n" + '\n'.join(lines) + f'\nLOG\nexit {exit_code}\n')
        self.renew(PLAN)

    def run_check(self, lines=LINES, kernel=True, exit_code=0, script=None, timeout=60):
        if script is None:
            self.replay.write_text("#!/usr/bin/env bash\ncat <<'LOG'\n"+'\n'.join(lines)+f'\nLOG\nexit {exit_code}\n')
        else:
            self.replay.write_text(script)
        command = ['python3', '-B', str(CHECK), '--root', str(self.root), '--timeout', str(timeout)]
        if kernel:
            command.append('--kernel')
        return subprocess.run(command, capture_output=True, text=True, timeout=90)

    def expect(self, result, code, marker):
        self.assertEqual(result.returncode, code, result.stdout + result.stderr)
        self.assertIn(marker, result.stdout)

    def test_all_parts_pass_from_synthetic_log(self):
        result = self.run_check()
        self.expect(result, 0, 'accepted circuit SHA-256:')
        for part in PARTS:
            self.assertIn(part + ': passed', result.stdout)

    def test_missing_each_part(self):
        for index, part in enumerate(PARTS[:6]):
            with self.subTest(part=part):
                result = self.run_check(LINES[:index] + LINES[index + 1:])
                self.expect(result, 1, part + ': did not run')

    def test_failed_each_part(self):
        replacements = ('ERROR: source theorem failed', ONLY.replace('Quot.sound', 'sorryAx'), REPEAT.replace('Quot.sound', 'sorryAx'), LEAK.replace('29, 30', '28, 30'), CIRCUIT.replace('13698', '0'), KERNEL.replace('Quot.sound','sorryAx'))
        for index, replacement in enumerate(replacements):
            with self.subTest(part=PARTS[index]):
                result = self.run_check(LINES[:index]+(replacement,)+LINES[index+1:], exit_code=1)
                self.expect(result, 1, 'FAILED: replay-either-key.sh: replay exit 1:')
                self.assertNotIn(PARTS[index] + ': passed', result.stdout)

    def test_missing_plan_part(self):
        self.write_plan(PLAN_LINES[1:])
        self.expect(self.run_check(), 1, 'plan comparison: did not run')
        self.expect(self.run_check(LINES[:-1], kernel=False), 1, 'plan comparison: did not run')
        self.write_plan((COMPARED, PLAN_THEOREM, *REFUSED))
        self.expect(self.run_check(), 1, 'plan comparison: did not run')
        self.write_plan((COMPARED, EMITTED, *REFUSED))
        self.expect(self.run_check(), 1, 'plan theorem: did not run')
        self.plan.unlink()
        self.expect(self.run_check(), 1, "check-either-key-plan.sh'")

    def test_refused_plan_part(self):
        self.write_plan(PLAN_LINES[:1], exit_code=1)
        result = self.run_check()
        self.expect(result, 1, 'FAILED: check-either-key-plan.sh: replay exit 1')
        self.assertIn('plan theorem: did not run', result.stdout)
        self.write_plan((COMPARED, EMITTED, PLAN_THEOREM.replace('Quot.sound', 'sorryAx'), *REFUSED))
        self.expect(self.run_check(), 1, 'plan theorem: failed: unapproved axiom')

    def test_another_plan_than_the_one_that_ran_is_refused(self):
        other = '0' * 64
        self.write_plan([line.replace(PLAN_DIGEST, other) for line in PLAN_LINES])
        result = self.run_check()
        self.expect(result, 1, 'plan comparison: failed: the plan that ran on the local network is '
                               f'{PLAN_DIGEST}, this one is {other}')
        self.assertIn('plan theorem: passed', result.stdout)

    def test_each_changed_plan_must_be_refused(self):
        for line in REFUSED:
            self.write_plan([other for other in PLAN_LINES if other != line])
            with self.subTest(line=line):
                self.expect(self.run_check(), 1, 'plan theorem: failed: a changed plan was not refused')

    def test_the_plan_waits_for_the_replay(self):
        result = self.run_check(exit_code=1)
        self.expect(result, 1, 'plan comparison: did not run')

    def test_the_axioms_of_the_plan_theorem_are_shown(self):
        self.expect(self.run_check(), 0, PLAN_THEOREM)

    def test_no_kernel_distinct_exit(self):
        result = self.run_check(LINES[:-1], kernel=False)
        self.expect(result, 2, 'circuit theorem: did not run')
        self.expect(self.run_check(LINES[1:-1], kernel=False), 1, 'source theorem: did not run')

    def test_changed_circuit_byte(self):
        path = self.root / 'proofs/EitherKeyBytesFront.lean'
        path.write_text(path.read_text().replace('  123, 34,', '  124, 34,', 1))
        self.expect(self.run_check(), 1, 'changed since the record of the stop: proofs/EitherKeyBytesFront.lean')
        self.renew('proofs/EitherKeyBytesFront.lean')
        self.expect(self.run_check(), 1, 'accepted circuit digest mismatch')

    def test_changed_rule_file(self):
        path = self.root / CLAIM
        path.write_text(path.read_text().replace('Either code is enough.', 'Only one code is enough.'))
        self.expect(self.run_check(), 1, 'changed since the record of the stop: ' + CLAIM)

    def renew(self, name):
        path = self.root / TRACE
        trace = json.loads(path.read_text())
        trace['files'][name] = hashlib.sha256((self.root / name).read_bytes()).hexdigest()
        path.write_text(json.dumps(trace))

    def test_every_file_of_the_record(self):
        for name in FILES:
            path = self.root / name
            text = path.read_text()
            path.write_text(text + '\n')
            with self.subTest(file=name):
                self.expect(self.run_check(), 1, f'changed since the record of the stop: {name}')
            path.write_text(text)

    def test_renewed_rules_need_no_change_of_the_command(self):
        path = self.root / RULES
        path.write_text(path.read_text() + '\n')
        self.renew(RULES)
        self.expect(self.run_check(), 0, 'circuit theorem: passed')

    def test_note_below_the_accepted_text(self):
        path = self.root / CLAIM
        path.write_text(path.read_text() + 'A later note.\n')
        self.expect(self.run_check(), 0, 'circuit theorem: passed')

    def test_record_without_its_parts(self):
        path = self.root / TRACE
        good = json.loads(path.read_text())
        for part in ('claim', 'files'):
            path.write_text(json.dumps({key: value for key, value in good.items() if key != part}))
            with self.subTest(part=part):
                self.expect(self.run_check(), 1, 'FAILED')
        path.write_text(json.dumps({**good, 'files': {}}))
        self.expect(self.run_check(), 1, 'names other files')
        path.unlink()
        self.expect(self.run_check(), 1, 'stop-trace.json')

    def test_weaker_formal_rule(self):
        path = self.root / RULES
        text = path.read_text()
        weaker = text.replace("s.stopped = false ∧ (H code = s.A ∨ H code = s.B)", "True", 1)
        self.assertNotEqual(text, weaker)
        path.write_text(weaker)
        self.expect(self.run_check(), 1, 'changed since the record of the stop: ' + RULES)

    def test_lines_that_a_real_run_adds(self):
        proof = 'PASS EitherKeyLeak, published digest: 49 fields, skipped [0, 9], k=13, two verified proofs equal Lean, codes differ first at field (29, \'30\', \'0\')'
        nanoda = 'nanoda accepts EitherKeyProof.rules: 13709 declarations, 176891876 bytes, 40 s, peak 5.86 GB'
        self.expect(self.run_check(LINES + (nanoda, proof)), 0, 'public-read leak refusal: passed')
        self.expect(self.run_check((*LINES[:3], *LINES[4:], proof)), 1, 'public-read leak refusal: did not run')

    def test_source_theorem_of_other_bytes(self):
        self.expect(self.run_check(('0' * 64 + '  ' + SOURCE, *LINES[1:])), 1, 'source theorem: did not run')

    def test_timeout_stops_the_children(self):
        late = self.root / 'late'
        self.expect(self.run_check(script=f'(sleep 1; touch {late}) & wait\n', timeout=.2), 1, 'replay timed out')
        time.sleep(1.2)
        self.assertFalse(late.exists())

    def test_a_timeout_says_how_to_give_more_time(self):
        result = self.run_check(script='#!/usr/bin/env bash\nsleep 120\n', timeout=.1)
        self.expect(result, 1, 'replay timed out after 0.1 seconds. That is no fault of the stop. Give it more with --timeout SECONDS')

    def test_a_replay_gets_as_long_as_a_part_on_a_hosted_machine(self):
        workflow = (ROOT / '.github/workflows/long-checks.yml').read_text()
        hosted = max(map(int, re.findall(r'timeout-minutes: (\d+)', workflow)))
        values = runpy.run_path(str(CHECK))
        self.assertEqual(values['SECONDS'], hosted * 60)
        with mock.patch.object(sys, 'argv', [str(CHECK), '--root', str(self.root)]):
            given = []
            values['main'].__globals__['run_replay'] = lambda *arguments: (given.append(arguments[-1]), (1, '', 0, 0, False))[1]
            with contextlib.redirect_stdout(io.StringIO()):
                values['main']()
        self.assertEqual(given, [values['SECONDS']])

    def test_swapped_reason(self):
        self.expect(self.run_check((SOURCE_LINE, REPEAT, ONLY, LEAK, CIRCUIT, KERNEL)), 1, 'source refusal reasons exchanged')

    def test_tool_missing(self):
        self.expect(self.run_check(script='#!/usr/bin/env bash\necho "lean: command not found"\nexit 127\n'), 1, 'lean: command not found')

    def test_empty_successful_tool(self):
        self.expect(self.run_check(lines=()), 1, 'source theorem: did not run')

    def test_tool_hangs(self):
        self.expect(self.run_check(script='#!/usr/bin/env bash\nsleep 120\n', timeout=.1), 1, 'replay timed out')

    def test_missing_kernel_marker_with_skip_message(self):
        result = self.run_check(LINES + ('NOT RUN: the kernel proofs of the EitherKey file.',))
        self.expect(result, 1, 'circuit theorem: did not run')


if __name__ == "__main__":
    unittest.main()
