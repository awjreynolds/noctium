"""Public ABI host controls. All parser inputs below are synthetic."""
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch

CPP = runpy.run_path(str(Path(__file__).resolve().parents[1] / "scripts/proofs/native_k9_cpp.py"))
WRONG_PIN = sha256(b"wrong library").hexdigest()

REQUEST = dict(abiVersion=1, status="need_proof", operation="native.prove.v1",
               capability="host.prover", profile="midnight-ledger-10-zkir-4.0.0-rc.2",
               encoding="midnight-prove-v2", maxResponseBytes=1048576, k=9, requestId=1,
               privatePayloadBytes=456374, sourceManifestSha256=CPP["MANIFEST"], srsSha256=CPP["SRS"])
RESULT = dict(abiVersion=1, status="proved", profile="midnight-ledger-10-zkir-4.0.0-rc.2",
              intentEncoding="public-pedersen-commitment", funded=False, submitted=False,
              publicIntentHex="616263", publicIntentSha256=sha256(b"abc").hexdigest())


def encode(request=REQUEST, result=RESULT):
    return (json.dumps(request) + "\n" + json.dumps(result) + "\n").encode()


def completed(out, code=0, err=b""):
    return subprocess.CompletedProcess([], code, out, err)


class CppK9(unittest.TestCase):
    def refuse(self, completed, reject=False):
        with self.assertRaisesRegex(ValueError, r"C\+\+ PrivateClaim check failed") as error:
            CPP["decode"](completed, reject=reject)
        self.assertNotIn("private-sentinel", str(error.exception))

    def test_one_ordered_proof_or_exact_refusal(self):
        out = encode()
        refusal = b"NOCTIUM_CPP_K9_INVALID_ARGUMENT\n"
        self.assertEqual(CPP["decode"](completed(out), reject=False), RESULT["publicIntentSha256"])
        self.assertIsNone(CPP["decode"](completed(refusal), reject=True))
        for reject, good, crossed in ((False, out, refusal), (True, refusal, out)):
            for bad in (b"", crossed, good + good, good[:-1], b"private-sentinel\n" + good):
                self.refuse(completed(bad), reject)
            self.refuse(completed(good, code=1), reject)
            self.refuse(completed(good, err=b"private-sentinel"), reject)
        self.refuse(completed(encode(RESULT, REQUEST)))
        self.refuse(completed(out.replace(b'"k": 9', b'"k": 8, "k": 9')))

    def test_closed_request_and_result(self):
        for request in (True, False):
            original = REQUEST if request else RESULT

            def mutate(row):
                self.refuse(completed(encode(request=row) if request else encode(result=row)))

            mutate(dict(original, privateJournal="private-sentinel"))
            for key, value in original.items():
                mutate({k: v for k, v in original.items() if k != key})
                mutate(dict(original, **{key: None}))
                if type(value) is bool:
                    for bad in (int(value), not value, str(value).lower()):
                        mutate(dict(original, **{key: bad}))
                elif type(value) is int:
                    for bad in (True, float(value), 0, -1):
                        mutate(dict(original, **{key: bad}))
                else:
                    mutate(dict(original, **{key: "0" * 64}))
        for key, bad in (("requestId", 2**64), ("privatePayloadBytes", 1048577)):
            self.refuse(completed(encode(request=dict(REQUEST, **{key: bad}))))
        for raw in ("", "a", "FF", "61 62 63", "616264", "gg"):
            self.refuse(completed(encode(result=dict(RESULT, publicIntentHex=raw))))

    def test_changed_or_unpinned_library_never_runs(self):
        with tempfile.TemporaryDirectory() as directory, patch.object(subprocess, "run") as command:
            root = Path(directory)
            path = root / "lib.dylib"
            path.write_bytes(b"changed")
            alias = root / "alias.dylib"
            alias.symlink_to(path)
            for args in ({}, dict(library=path), dict(library_sha256=WRONG_PIN),
                         dict(library=path, library_sha256=WRONG_PIN),
                         dict(library=alias, library_sha256=CPP["digest"](path))):
                with self.assertRaisesRegex(ValueError, r"C\+\+ PrivateClaim check failed"):
                    CPP["replay"](root, root, **args)
            command.assert_not_called()


if __name__ == "__main__":
    unittest.main()
