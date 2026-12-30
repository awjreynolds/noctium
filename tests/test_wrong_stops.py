import contextlib
import copy
import io
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
SCRIPT = Path(os.environ.get('WRONG_STOPS_SCRIPT', str(ROOT / 'scripts/proofs/check-wrong-stops.py')))
RECORD = ROOT / 'docs/development/either-key-wrong-versions.json'
SIGNED = 'PASS 13698 bytes of proofs/EitherKeyBytes.lean equal /scratch/Contract/EitherKey.stop.zkir'
ONLY = 'EitherKeySourceCheats.only_a_breaks_accepts: [propext, Classical.choice, Quot.sound]'
REPEAT = 'EitherKeySourceCheats.repeat_breaks_accepts: [propext, Classical.choice, Quot.sound]'
LEAK = 'EitherKeyLeak, published digest: 49 fields, 6 public reads with code A, codes differ in fields [29, 30, 31, 32, 33, 34, 35, 36]'
LEAK_THEOREM = 'only_the_view_rule_fails: [propext, Classical.choice, Quot.sound]'
ROW = 'decoded row 148, the disjunction, no longer matches effect 4, the code assertion'
CONJUNCTION = 'EitherKeyRefusals.conjunction_refused: [propext, Classical.choice, Quot.sound]'
ORIGINAL = ('EitherKey, published digest: 40 fields, 5 public reads with code A, codes differ in fields []',
            'EitherKey, other digest: 40 fields, 5 public reads with code A, codes differ in fields []')
END = 'PASS with renewed digests the host loads the changed circuit; its call fails'
LOG = '\n'.join((SIGNED, *ORIGINAL, LEAK, ONLY, REPEAT, ROW, CONJUNCTION, LEAK_THEOREM, END)) + '\n'


class WrongStops(unittest.TestCase):
    def run_check(self, log, record=None):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'log.txt'
            path.write_text(log)
            args = ['python3', '-B', str(SCRIPT), str(path)]
            if record is not None:
                data = Path(directory) / 'record.json'
                data.write_text(json.dumps(record))
                args += ['--record', str(data)]
            return subprocess.run(args, text=True, capture_output=True)

    def rejected(self, log, reason, record=None):
        result = self.run_check(log, record)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn(reason, result.stdout)

    def test_complete_synthetic_log(self):
        result = self.run_check(LOG)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('4 versions; 4 matching reasons', result.stdout)

    def test_lean_info_prefix(self):
        log = LOG.replace(ONLY, 'tests/EitherKey/SourceCheats.lean:80:0: info: ' + ONLY)
        self.assertEqual(self.run_check(log).returncode, 0)

    def test_exchanged_reasons(self):
        log = LOG.replace(ONLY, 'SWAP').replace(REPEAT, ONLY).replace('SWAP', REPEAT)
        self.rejected(log, 'reasons exchanged')

    def test_missing_version(self):
        self.rejected(LOG.replace(ROW + '\n', ''), 'and-instead-of-or: did not run')
        data = json.loads(RECORD.read_text())
        data['versions'].pop()
        self.rejected(LOG, 'each of the four versions once', data)

    def test_wrong_row(self):
        self.rejected(LOG.replace('row 148', 'row 149'), 'and-instead-of-or: failed')

    def test_wrong_fields(self):
        self.rejected(LOG.replace('29, 30, 31, 32, 33, 34, 35, 36', '29, 30, 31'), 'extra-read: failed')

    def test_further_axiom(self):
        self.rejected(LOG.replace(ONLY, ONLY.replace(']', ', sorryAx]')), 'only-a: failed')
        self.rejected(LOG.replace(LEAK_THEOREM, LEAK_THEOREM.replace(']', ', sorryAx]')), 'extra-read: failed')

    def test_name_without_reason(self):
        self.rejected(LOG.replace(ONLY, 'EitherKeySourceCheats.only_a_breaks_accepts: [unexpected]'), 'only-a: failed')

    def test_empty_log(self):
        self.rejected('', '0 matching reasons')

    def test_other_circuit(self):
        self.rejected(LOG.replace('Contract/EitherKey.stop.zkir', 'Blind/EmergencyStop.stop.zkir'), 'another circuit')

    def test_kernel_skipped_and_truncated(self):
        self.rejected(LOG + '\nNOT RUN: the kernel proofs of the EitherKey file. Pass --kernel to run them.\n', 'kernel part did not run')
        self.rejected(LOG.replace(END, ''), 'replay completion marker missing')

    def test_original_missing(self):
        self.rejected(LOG.replace(ORIGINAL[0], ''), 'original contract baseline did not run')

    def test_repeated_result(self):
        self.rejected(LOG.replace(ONLY, ONLY + '\n' + ONLY), 'ambiguous repeated result')

    def test_the_kind_of_result_is_printed(self):
        lines = self.run_check(LOG).stdout.splitlines()
        kinds = {line.split(':')[0]: lines[place + 1].strip()
                 for place, line in enumerate(lines) if ': refused: ' in line}
        self.assertEqual(kinds, {
            'only-a': 'breaks an accepted rule, proved for the source',
            'repeat': 'breaks an accepted rule, proved for the source',
            'extra-read': 'shows in public which code was used, proved for its circuit file',
            'and-instead-of-or': 'the check refuses the file, no rule is proved broken'})

    def test_every_field_of_a_version(self):
        record = json.loads(RECORD.read_text())
        module = runpy.run_path(str(SCRIPT))
        accepted = set()
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'record.json'
            for place, how, changed in altered(record):
                path.write_text(json.dumps(changed))
                try:
                    with contextlib.redirect_stdout(io.StringIO()):
                        passed = module['compare'](module['read_record'](path), LOG)
                except (KeyError, TypeError, ValueError):
                    passed = False
                if passed:
                    accepted.add((place[-1], how))
        self.assertEqual(accepted, FREE_TEXT)


FREE_TEXT = {('provenance', 'changed'), ('provenance', 'removed'), ('reason', 'changed')}


def altered(record):
    def places(value, place=()):
        if place:
            yield place
        items = value.items() if isinstance(value, dict) else enumerate(value) if isinstance(value, list) else ()
        for key, child in items:
            yield from places(child, (*place, key))

    for place in places({key: value for key, value in record.items() if key != 'run'}):
        for how in ('removed', 'changed'):
            changed = copy.deepcopy(record)
            holder = changed
            for key in place[:-1]:
                holder = holder[key]
            value = holder[place[-1]]
            if how == 'removed':
                del holder[place[-1]]
            elif isinstance(value, bool):
                holder[place[-1]] = not value
            elif isinstance(value, int):
                holder[place[-1]] = value + 1
            else:
                holder[place[-1]] = value + 'x' if isinstance(value, str) else None
            yield place, how, changed


if __name__ == "__main__":
    unittest.main()
