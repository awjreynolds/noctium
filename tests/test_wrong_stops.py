import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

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


if __name__ == '__main__':
    unittest.main()
