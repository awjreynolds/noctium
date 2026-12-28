"""Wrong and right ways to test a refusal, with the hits of the code rules."""

REFUSALS = {
    "sdk/refuse.test.mjs": (
        "assert.throws(() => a())\nawait assert.rejects(b)\nassert.throws(c, TypeError, 'd')\n"
        "assert.throws(c, 'd')\nassert.rejects(c, `d ${e}`)\nassert.rejects(c, 'd' + e)\n"
        "assert.rejects(c, Error)\nassert.throws(c, assert.AssertionError)\n"
        "assert.throws(c, undefined, 'd')\n",
        {"vague-refusal": 9},
    ),
    "sdk/refuse.test.ts": (
        "assert.throws(() => a())\nassert.rejects(b, Error)\nassert.throws(b, 'c')\n"
        "assert.throws(b, undefined)\n",
        {"vague-refusal": 4},
    ),
    "tests/test_crash.py": (
        "def test_a(self, run, why, log, require):\n"
        "    self.assertNotEqual(run.returncode, 0)\n    self.assertNotEqual(run.returncode, 0, log)\n"
        "    self.assertTrue(run.returncode)\n    print(run.returncode != 0)\n"
        "    if run.returncode == 0 and why in log:\n        return\n    self.assertTrue(run.returncode, log)\n"
        "    assert run.returncode, log\n    assert run.returncode and why in log, log\n"
        "    assert run.returncode != 0 and why in log\n    require(run.returncode != 0, log)\n"
        "    if run.returncode == 0 or why not in log:\n        raise SystemExit(log)\n"
        "    if not run.returncode or why not in log:\n        raise SystemExit(log)\n"
        "    assert run.returncode == 1 and why in log\n    require(run.returncode == 1, log)\n"
        "    if run.returncode != 1 or why not in log:\n        raise SystemExit(log)\n"
        "    if run.returncode:\n        raise SystemExit(log)\n    assert run.returncode == 0, log\n",
        {"crash-as-refusal": 10},
    ),
    "tests/crash.mjs": (
        "assert.notEqual(run.status, 0)\nassert.notEqual(run.status, 0, log)\n"
        "assert.ok(run.status > 0)\nassert.ok(run.status > 0, log)\n"
        "assert.equal(run.status, 1, log)\nassert.equal(run.status, 0)\n",
        {"crash-as-refusal": 4},
    ),
    "tests/crash.ts": (
        "assert.notEqual(run.status, 0)\nassert.ok(run.status > 0, log)\n"
        "assert.notEqual(run.status, 0, log)\nassert.ok(run.status > 0)\n"
        "assert.equal(run.status, 1, log)\n",
        {"crash-as-refusal": 4},
    ),
    "tests/crash.sh": (
        "#!/usr/bin/env bash\nif lean a > b 2>&1; then exit 1; fi\n"
        "if lean a > b 2>&1; then\n  echo c >&2\n  exit 1\nfi\n"
        "refused b b lean a\nif ! lean a > b 2>&1; then exit 1; fi\n"
        "if grep -Fq a b; then exit 1; fi\nif lean a > b; then echo c; fi\n"
        "if lean a > b; then exit 1; else echo c; fi\n",
        {"crash-as-refusal": 2},
    ),
}
