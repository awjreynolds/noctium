import importlib.util
import json
from pathlib import Path
import tomllib
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('checker', ROOT / 'scripts/check-node-ledger-table.py')
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


class NodeLedgerTable(unittest.TestCase):
    def setUp(self):
        self.table = json.loads(checker.TABLE.read_text())
        self.releases = json.loads((ROOT / 'midnight-releases.json').read_text())
        self.lock = tomllib.loads((ROOT / 'runtime/Cargo.lock').read_text())

    def check(self):
        return checker.check(self.table, self.releases, self.lock)

    def row(self, crate):
        return next(r for r in self.table['crates'] if r['crate'] == crate)

    def test_valid(self):
        self.assertEqual(self.check(), 13)

    def test_wrong_local_commit(self):
        self.row('midnight-onchain-vm')['nodeCommit'] = '0' * 40
        with self.assertRaisesRegex(ValueError, 'commit mismatch'):
            self.check()

    def test_wrong_target_commit(self):
        self.row('midnight-storage')['targetCommit'] = '0' * 40
        with self.assertRaisesRegex(ValueError, 'commit mismatch'):
            self.check()

    def test_missing_crate(self):
        self.table['crates'].pop()
        with self.assertRaisesRegex(ValueError, 'missing or unknown crate'):
            self.check()

    def test_empty_table(self):
        self.table['crates'].clear()
        with self.assertRaisesRegex(ValueError, 'missing or unknown crate'):
            self.check()

    def test_duplicate(self):
        self.table['crates'].append(self.table['crates'][0].copy())
        with self.assertRaisesRegex(ValueError, 'duplicate crate'):
            self.check()

    def test_no_reason(self):
        self.row('midnight-storage-core')['reason'] = ' '
        with self.assertRaisesRegex(ValueError, 'reason required'):
            self.check()

    def test_missing_verdict(self):
        del self.row('midnight-base-crypto')['verdict']
        with self.assertRaises(KeyError):
            self.check()

    def test_unknown_verdict(self):
        self.row('midnight-storage-core')['verdict'] = 'not assessed'
        with self.assertRaisesRegex(ValueError, 'unknown verdict'):
            self.check()

    def test_false_no_change(self):
        self.row('midnight-storage-core')['verdict'] = 'no change'
        with self.assertRaisesRegex(ValueError, 'verdict contradicts trees'):
            self.check()

    def test_false_file_count(self):
        self.row('midnight-storage-core')['changedFiles'] = 0
        with self.assertRaisesRegex(ValueError, 'count contradicts trees'):
            self.check()

    def test_target_commit_absent_from_lock(self):
        package = next(p for p in self.lock['package'] if p['name'] == 'midnight-ledger-v10')
        package['source'] = package['source'].split('#')[0] + '#' + '0' * 40
        with self.assertRaisesRegex(ValueError, 'runtime lock identity mismatch'):
            self.check()

    def test_wrong_path(self):
        self.row('midnight-base-crypto')['path'] = 'ledger/src'
        with self.assertRaisesRegex(ValueError, 'wrong source path'):
            self.check()


if __name__ == "__main__":
    unittest.main()
