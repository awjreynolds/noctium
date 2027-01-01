"""Tests that prove nothing and right ones beside them, with the hits of the code rules."""

CATCHES = (
    "try { a() } catch (error) {\n    return { answer: refusal(error) };\n  }\n"
    "try { a() } catch (error) {\n    return { state, answer: { ...refusal(error), ...failure(error, twin, state),\n"
    "      state: stored(twin, state) } };\n  }\n"
    "try { a() } catch { b = 'refused' }\n"
    "try { a() } catch (error) { if (!refuses(error)) throw error; b = refusal(error) }\n"
    "try { a() } catch (error) { rejected = error === 3 }\n"
    "try { a() } catch (error) { rejected = error instanceof Refusal }\n"
    "try { a() } catch (error) { check(error?.code === 'closed'); rejected = true }\n"
    "try { a() } catch (error) { assert.match(error.message, /closed/); rejected = true }\n"
    "try { a() } catch (error) { assert.equal(error, 4); rejected = true }\n"
    "try { a() } catch (error) { log(error) }\n"
    "try { a() } catch (error) { b = { accepted: false, text: error instanceof Error ? error.message : '' } }\n"
    "try { a() } catch (error) { if (step.code === 'x') rejected = true }\n"
    "try { a() } catch (err) { assert.match(err.message, /^failed assert: closed$/); rejected = true }\n"
    "try { a() } catch (thrown) { rejected = thrown.message === 'closed' }\n"
    "try { a() } catch (e) { rejected = e instanceof Error && e.code === 'closed' }\n"
)
REFUSALS = {
    "tests/test_idle.py": (
        "import unittest\nclass Idle(unittest.TestCase):\n    def test_value(self): self.assertTrue(True)\n",
        {"missing-unittest-main": 1},
    ),
    "runtime/src/doc.rs": ('#[doc = "unlisted"]\npub fn f() {}\n', {"doc-attribute": 1}),
    "Noctium/Testing.lean": (
        'def verdict r := match r with\n  | .error "failed" => true\n'
        '  | .error reason => reason.startsWith "unsupported" || reason == "guard failed"\n'
        '  | .ok _ => false\n'
        'def matchRules conditions action := conditions.length == action.constraints.length\n'
        'def byIndex conditions := conditions.zipIdx\n',
        {"runner-prose": 3, "rule-count": 1},
    ),
    "Noctium/Compile/SecondWrite.lean": (
        "def save := IO.FS.writeFile path text\n",
        {"second-write": 1},
    ),
    "runtime/tests/name.rs": (
        "#[test]\nfn a_finalized_call() { FakeChain::new(); }\n"
        '#[test]\n#[ignore = "b"]\nfn it_runs_on_localnet() { LedgerState::new("local"); }\n'
        "#[tokio::test]\nasync fn a_node_answers() { serve(chain); }\n"
        "#[test]\nfn the_ledger_refuses() { FakeChain::new(); }\n",
        {"ledger-name": 4},
    ),
    "runtime/tests/outcome.rs": (
        "fn a() {\n    if let Ok(b) = c() { assert!(d(b).is_err()); }\n"
        "    if let Err(b) = c() { refused_in(b); }\n    match c() {\n        Err(_) => {}\n"
        "        Ok(b) => assert_eq!(b, 1),\n    }\n"
        "    match c() { Ok(b) => { refused(b); } Err(..) => (), }\n}\n",
        {"either-outcome": 4},
    ),
    "sdk/skip.test.mjs": (
        "it.skip('a', b)\ntest('c', {skip: true}, d)\ntest.only('e', f)\n",
        {"skipped-test": 3},
    ),
    "sdk/skip.test.ts": (
        "it.skip('a', b)\ntest('c', {skip: true}, d)\ntest.only('e', f)\ndescribe.todo('g')\n",
        {"skipped-test": 4},
    ),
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
        "assert.equal(run.status, 1, log)\nassert.equal(run.status, 0)\n"
        "const fixture = `import Contract\nimport { refused } from './refused.mjs'`\n" + CATCHES,
        {"crash-as-refusal": 10},
    ),
    "tests/crash.ts": (
        "assert.notEqual(run.status, 0)\nassert.ok(run.status > 0, log)\n"
        "assert.notEqual(run.status, 0, log)\nassert.ok(run.status > 0)\n"
        "assert.equal(run.status, 1, log)\n"
        "const fixture = `import Contract\nimport { refused } from './refused.mjs'`\n" + CATCHES,
        {"crash-as-refusal": 10},
    ),
    "tests/crash.sh": (
        "#!/usr/bin/env bash\nif lean a > b 2>&1; then exit 1; fi\n"
        "if lean a > b 2>&1; then\n  echo c >&2\n  exit 1\nfi\n"
        "refused b b lean a\nif ! lean a > b 2>&1; then exit 1; fi\n"
        "if grep -Fq a b; then exit 1; fi\nif lean a > b; then echo c; fi\n"
        "if lean a > b; then exit 1; else echo c; fi\n",
        {"crash-as-refusal": 2, "uncalled-shell-test": 1},
    ),
}
