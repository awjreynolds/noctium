import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import review_claim_deployment as gate

EVERY_PULL_REQUEST = True


class DeploymentReview(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.work = Path(folder.name) / "R9d-deployment.first"
        self.review = self.work / "review-pins"
        self.request = self.review / "request.json"
        self.run = self.work / "run"
        session = patch.dict(os.environ, NOCTIUM_REFRESH_SESSION="round")
        session.start()
        self.addCleanup(session.stop)
        for name, path in gate.WRITER["FILES"].items():
            file = self.run / path
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(name)
        source = dict(sourceCommit="a" * 40, sourceTree="b" * 40)
        self.ledger = self.work.parent / "R6-a5.current/review"
        self.ledger.parent.mkdir()
        self.ledger.write_bytes(gate.encoded(dict(artifactAudit=dict(**source, externalAuthoritySha256="f" * 64))))
        for path, data in (
                ("public/specification.json", dict(**source, authoritySha256="f" * 64)),
                ("public/constructor.json", dict(root=1, campaign=2)),
                ("execution/deployment.json", dict(deployment=dict(receipt=dict(contractState=[1])))),
                ("public/helper-source-commit.json", dict(runtimeSourceCommit="a" * 40, runtimeSourceTree="b" * 40)),
                ("public/database-archive.json", dict(archiveSha256="e" * 64, archiveBytes=7))):
            (self.run / path).write_bytes(gate.encoded(data))

    def approve(self, reviewer="reader"):
        (self.review / "ledger.json").write_bytes(self.ledger.read_bytes())
        (self.review / "approval.json").write_bytes(gate.encoded(dict(
            decision="approved", reviewer=reviewer, requestSha256=gate.digest(self.request.read_bytes()))))

    def test_no_review(self):
        self.assertEqual(gate.main(self.work), 78)
        self.assertEqual(list(self.review.iterdir()), [self.request])
        self.assertEqual(gate.main(self.work), 78)

    def test_old_review(self):
        gate.main(self.work)
        self.approve()
        old = self.ledger.read_bytes().replace(b"a" * 40, b"c" * 40)
        (self.review / "ledger.json").write_bytes(old)
        with self.assertRaisesRegex(ValueError, "source identity"):
            gate.main(self.work)

    def test_other_run(self):
        gate.main(self.work)
        self.approve()
        self.request.unlink()
        approval = (self.review / "approval.json").read_bytes()
        (self.review / "approval.json").unlink()
        (self.run / "audit/audit.json").write_bytes(b"other run")
        gate.main(self.work)
        (self.review / "approval.json").write_bytes(approval)
        with self.assertRaisesRegex(ValueError, "source identity"):
            gate.main(self.work)

    def test_right_review(self):
        gate.main(self.work)
        self.approve()
        self.assertEqual(gate.main(self.work), 0)
        (self.run / "reconstructed-audit/audit.json").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "source identity"):
            gate.main(self.work)

    def test_wrong_source_and_self_approval(self):
        gate.main(self.work)
        self.approve("run-private-claim.py")
        with self.assertRaisesRegex(ValueError, "source identity"):
            gate.main(self.work)
        self.approve()
        self.ledger.write_bytes(self.ledger.read_bytes().replace(b"a" * 40, b"c" * 40))
        with self.assertRaisesRegex(ValueError, "source identity"):
            gate.main(self.work)

    def test_resume_binds_original_request(self):
        gate.main(self.work)
        marker = self.work.parent / "attempt.review"
        marker.write_bytes(gate.encoded(dict(work=self.work.name, request=gate.digest(self.request.read_bytes()))))
        self.assertEqual(gate.resume_work(marker), self.work)
        self.request.write_bytes(b"replaced")
        with self.assertRaisesRegex(ValueError, "source identity"):
            gate.resume_work(marker)

    def test_scheduler_resumes_only_the_audited_attempt(self):
        scheduler = runpy.run_path(str(gate.ROOT / "scripts/refresh-evidence.py"))
        execute = scheduler["execute"]
        board = scheduler["Board"]()
        board.head = "head"
        step = "R9d-deployment"
        state = self.work.parent
        node = dict(outputs=[], port=39944)
        calls = []

        def driver(command, *, env, stdout, **options):
            work = Path(command[command.index(step) + 1])
            calls.append(work)
            if len(calls) == 1:
                self.assertIn(str(state / "ledger.py"), command)
                self.assertNotIn("NOCTIUM_RESUME_DEPLOYMENT", env)
                self.run.rename(work / "run")
                stdout.write(b"live audits complete\n")
            else:
                self.assertNotIn(str(state / "ledger.py"), command)
                self.assertEqual(env["NOCTIUM_RESUME_DEPLOYMENT"], "1")
            return subprocess.CompletedProcess(command, gate.main(work))

        with patch.dict(execute.__globals__, STATE=state), patch.object(subprocess, "run", driver):
            for _ in range(2):
                self.assertEqual(execute(step, node, state, "key", (), board)[0], "REVIEW")
            self.assertEqual(calls[0], calls[1])
            self.assertEqual((calls[0] / "step.log").read_bytes(), b"live audits complete\n")
            self.assertFalse((state / (step + ".pending")).exists())


if __name__ == "__main__":
    unittest.main()
