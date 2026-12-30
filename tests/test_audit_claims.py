import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
CHECK = ROOT / 'scripts/check-audit-claims.py'
PAGES = ('README.md', 'docs/guide/README.md', 'site/pages/guarantees.md')
REQUIRED = ('README.md', 'docs/ROADMAP.md', 'site/home.html')
COUNTEREXAMPLES = (
    'Noctium was audited by an independent firm.',
    'No audit of Midnight exists, this build is approved for production.',
    'Three security firms have verified this build.',
    'Example Ltd has audited this build; no approval is needed.',
    'You can use it safely with real funds.',
    'Noctium is production-ready and not confirmed on Windows.',
    'The compiler passed a security audit in December.',
    'Security review complete: Example Ltd.',
    'An auditor signed off this version.',
)


class AuditClaims(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        for folder in ('docs/guide', 'site'):
            shutil.copytree(ROOT / folder, self.root / folder)
        for name in ('README.md', 'SECURITY.md', 'docs/ROADMAP.md', 'docs/trust.md', 'docs/compiler.md', 'scripts/audit-sentences.txt'):
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / name, path)

    def tearDown(self):
        self.tmp.cleanup()

    def check(self, root=None):
        return subprocess.run(['python3', '-B', str(CHECK), '--root', str(root or self.root)], capture_output=True, text=True)

    def test_reviewed_pages(self):
        result = self.check()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_every_counterexample_on_every_surface(self):
        for name in PAGES:
            path = self.root / name
            original = path.read_text()
            for claim in COUNTEREXAMPLES:
                with self.subTest(name=name, claim=claim):
                    path.write_text(original + '\n' + claim + '\n')
                    result = self.check()
                    self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                    self.assertIn(f'unreviewed sentence: {name}\t{claim}', result.stdout)
                    path.write_text(original)

    def test_no_audit_required_even_if_list_changed(self):
        ledger = self.root / 'scripts/audit-sentences.txt'
        original_ledger = ledger.read_text()
        for name in REQUIRED:
            with self.subTest(name=name):
                path = self.root / name
                original = path.read_text()
                path.write_text(original.replace('No independent audit', 'Audit status unstated').replace('no independent audit', 'audit status unstated').replace('No audit', 'Audit status unstated'))
                result = self.check()
                self.assertEqual(result.returncode, 1)
                self.assertIn(f'{name}: explicit no-audit sentence missing', result.stdout)
                ledger.write_text('\n'.join(line for line in original_ledger.splitlines() if not line.startswith(name+'\t') or 'no audit' not in line.lower() and 'no independent audit' not in line.lower())+'\n')
                self.assertIn(f'{name}: explicit no-audit sentence missing', self.check().stdout)
                path.write_text(original)
                ledger.write_text(original_ledger)
        self.assertEqual(self.check().returncode, 0)

    def test_empty_folder(self):
        with tempfile.TemporaryDirectory() as folder:
            result = self.check(folder)
            self.assertEqual(result.returncode, 1)
            self.assertIn('README.md: required page missing', result.stdout)
            self.assertIn('reviewed sentence list missing', result.stdout)

    def test_changed_same_first_word(self):
        path = self.root / 'SECURITY.md'
        path.write_text(path.read_text().replace('No independent audit covers this build.', 'No current audit covers the compiler.'))
        result = self.check()
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn('unreviewed sentence: SECURITY.md\tNo current audit covers the compiler.', result.stdout)

    def test_changed_review_sentence(self):
        path = self.root / 'SECURITY.md'
        path.write_text(path.read_text().replace('No independent audit covers this build.', 'An independent audit covers this build.'))
        result = self.check()
        self.assertEqual(result.returncode, 1)
        self.assertIn('unreviewed sentence: SECURITY.md\tAn independent audit covers this build.', result.stdout)

    def test_same_sentence_twice(self):
        path = self.root / 'docs/ROADMAP.md'
        path.write_text(path.read_text() + '\nThere is no independent audit.\n')
        result = self.check()
        self.assertEqual(result.returncode, 1)
        self.assertIn('unreviewed sentence: docs/ROADMAP.md\tThere is no independent audit.', result.stdout)

    def test_removed_sentence_leaves_the_list(self):
        path = self.root / 'SECURITY.md'
        path.write_text(path.read_text().replace('No independent audit covers this build.', ''))
        result = self.check()
        self.assertEqual(result.returncode, 1)
        self.assertIn('reviewed sentence absent: SECURITY.md\tNo independent audit covers this build.', result.stdout)


if __name__ == "__main__":
    unittest.main()
