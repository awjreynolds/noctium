"""Check each code rule against examples that it must refuse and examples that it must accept.

uv run --project scripts/code_rules python -B tests/test_code_rules.py
"""

from __future__ import annotations

import contextlib
import hashlib
import importlib
import io
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
CHECK = runpy.run_path(str(ROOT / "scripts/check-code-rules.py"))
TOOLS = importlib.import_module("code_rules.tools")
CARGO = importlib.import_module("code_rules.cargo")
RUNS = importlib.import_module("code_rules.run_records")
LEAN = importlib.import_module("code_rules.lean")
SOURCES = importlib.import_module("code_rules.sources")
SWITCH_OFF = "-".join(("ast-grep", "ignore"))

REPORT = '{"Noctium.a": {"axioms": ["propext"]}}'
CLAIM = '{"Noctium.a": {"axioms": "propext"}}'


def pin(text: str) -> str:
    """Write a script that pins the digest of a text."""
    return f'REPORT = "{hashlib.sha256(text.encode()).hexdigest()}"\n'


REFUSED = {
    "runtime/src/off_line.rs": (
        f"pub fn a() {{ b().unwrap(); }} // {SWITCH_OFF}\n",
        {"suppressed-check": 1},
    ),
    "scripts/off_rule.sh": (
        f"# shellcheck shell=bash\na || true # {SWITCH_OFF}: a\n",
        {"comment": 1, "suppressed-check": 1, "swallowed-error": 1},
    ),
    "sdk/off_file.ts": (
        f"// {SWITCH_OFF}\n\n// why\nlet a: any\ntry {{ b() }} catch {{}}\n",
        {"suppressed-check": 1},
    ),
    "Noctium/Line.lean": ("import Lean\n-- why\ndef a := 1\n", {"comment": 1}),
    "Noctium/Nested.lean": ("/- a /- b -/ -- c -/ def a := 1 -- d\n", {"comment": 2}),
    "Noctium/Char.lean": ("def q := '\"' -- why\ndef r := '\"'\n", {"comment": 1}),
    "Noctium/Prime.lean": ("def a' := b' -- why '\n", {"comment": 1}),
    "Noctium/Raw.lean": ('def a := r"\\" -- why\ndef b := r#""--"# -- why\n', {"comment": 2}),
    "Noctium/LateDoc.lean": ("/-! A. -/\ndef a := 1\n/-! ## B -/\n", {"comment": 1}),
    "Noctium/SecondDoc.lean": ("/-! A. -/\n/-! B. -/\ndef a := 1\n", {"comment": 1}),
    "Noctium/PrivateDoc.lean": ("/-- A. -/\n@[simp] private def a := 1\n", {"private-doc": 1}),
    "Noctium/Excuse.lean": ("/-- This does not\nyet hold. -/\ndef a := 1\n", {"excuse": 1}),
    "Noctium/Claims.lean": (
        "axiom a : False\ntheorem b : c := by sorry\ntheorem d : c := by native_decide\n"
        "theorem e : c := by decide +native\ntheorem f : c := by admit\n"
        "theorem g : c := by\n  admit\ntheorem h : c := by bv_decide\n"
        "set_option debug.skipKernelTC true\n",
        {"unproved": 8},
    ),
    "tests/exercises/reference/Hole.lean": ("theorem a : b := sorry\n", {"unproved": 1}),
    "Noctium/Kernel.lean": (
        "partial def a := a\nprivate unsafe def b := 1\nattribute [implemented_by b] c\n"
        '@[inline, extern "d"] opaque d : Nat\n',
        {"outside-kernel": 4},
    ),
    "proofs/Budget.lean": (
        "set_option maxHeartbeats 400_000 in\nset_option maxHeartbeats 1500 in\n",
        {"proof-budget": 402},
    ),
    "proofs/Unlimited.lean": ("set_option maxHeartbeats 0 in\n", {"proof-budget": 1_000_000}),
    "proofs/Linter.lean": (
        "set_option linter.unusedVariables false\nset_option warn.sorry false\n",
        {"suppressed-check": 2},
    ),
    "runtime/src/head.rs": (
        'fn report() { json!({"finalizedHeight": r.height, "finalizedHash": r.finalized_hash}); }',
        {"finality-height": 1},
    ),
    "runtime/src/comment.rs": ("// why\n/* a */\nfn a() {} //// b\n", {"comment": 3}),
    "runtime/tests/outcome.rs": (
        "fn a() {\n    if let Ok(b) = c() { assert!(d(b).is_err()); }\n"
        "    if let Err(b) = c() { refused_in(b); }\n    match c() {\n        Err(_) => {}\n"
        "        Ok(b) => assert_eq!(b, 1),\n    }\n"
        "    match c() { Ok(b) => { refused(b); } Err(..) => (), }\n}\n",
        {"either-outcome": 4},
    ),
    "runtime/tests/name.rs": (
        "#[test]\nfn a_finalized_call() { FakeChain::new(); }\n"
        '#[test]\n#[ignore = "b"]\nfn it_runs_on_localnet() { LedgerState::new("local"); }\n'
        "#[tokio::test]\nasync fn a_node_answers() { serve(chain); }\n"
        "#[test]\nfn the_ledger_refuses() { FakeChain::new(); }\n",
        {"ledger-name": 4},
    ),
    "scripts/features.sh": (
        "#!/bin/sh\ncargo build --features gone,lost\ncargo build --features=gone\n"
        "features=gone\necho $features\n",
        {"unknown-feature": 4},
    ),
    "tests/a-evidence.json": ('{"sha256": "a", "result": "passed"}', {"unmarked-record": 1}),
    "tests/a-receipt.json": (
        '{"transactionId": null, "sameTransactionId": true}',
        {"unmarked-record": 1},
    ),
    "docs/development/unpinned-report.json": (REPORT, {"unmarked-record": 1}),
    "scripts/check-report.py": (pin(REPORT), {}),
    "docs/development/pinned-claim.json": (CLAIM, {"unmarked-record": 1}),
    "scripts/proofs/check-claim.py": (pin(CLAIM), {}),
    "docs/development/a.json": ('{"ledgerRevision": "%s"}' % ("a" * 40), {"unmarked-record": 1}),
    "tests/compact/writes.mjs": (
        "import {writeFileSync} from 'node:fs'\nconst a = join(root, 'tests/a-evidence.json')\n"
        "writeFileSync(a, b)\nfs.writeFileSync('tests/a/evidence/c.json', b)\n"
        "await writeFile(`${d}/e-evidence.json`, b)\ncopyFileSync(b, a)\n"
        "fs.renameSync(b, 'tests/a-evidence.json')\nfs.createWriteStream(a)\n",
        {"comparison-evidence": 6},
    ),
    "tests/compact/runs.mjs": (
        "import '@midnight-ntwrk/compact-runtime'\n"
        "const [a, b] = process.argv.slice(2)\nwriteFileSync(b, c)\n",
        {"comparison-evidence": 1},
    ),
    "tests/compact/resolves.mjs": (
        "createCircuitContext()\nconst a = process.env.A\nconst b = resolve(a)\n"
        "await writeFile(b, c)\n",
        {"comparison-evidence": 1},
    ),
    "tests/compact/inline.mjs": (
        "createConstructorContext()\nwriteFileSync(resolve(process.env.A), b)\n",
        {"comparison-evidence": 1},
    ),
    "tests/unnamed-evidence.json": (
        '{"date": "2026-12-24", "comparison": "Compact", "run": "node tests/compact/runs.mjs a"}',
        {"comparison-evidence": 1},
    ),
    "tests/compact/writes.sh": (
        "#!/bin/sh\ncompare > tests/a-evidence.json\ncp a tests/b/evidence/c.json\n",
        {"comparison-evidence": 2},
    ),
    "scripts/compare.sh": (
        "#!/bin/sh\nnode tests/compact/a.mjs tests/a-evidence.json\n"
        "node tests/compact/a.mjs > tests/a-evidence.json\n"
        "node tests/compact/a.mjs tests/a-evidence.json > tests/b-evidence.json\n",
        {"comparison-evidence": 3},
    ),
    ".github/workflows/compare.yml": (
        "on: push\njobs:\n  a:\n    steps:\n      - run: |\n"
        "          node tests/compact/a.mjs > tests/a-evidence.json\n",
        {"comparison-evidence": 1},
    ),
    "scripts/features.py": (
        'A = ["--features",\n     "gone"]\nFEATURES = "gone"\n',
        {"unknown-feature": 2},
    ),
    ".github/workflows/features.yml": (
        "on: push\njobs:\n  a:\n    steps:\n      - run: cargo build --features gone\n",
        {"unknown-feature": 1},
    ),
    "runtime/src/private.rs": (
        "/// A.\n#[inline]\nfn a() {}\n/** B. */\nstruct B {\n    /// C.\n    c: u8,\n}\n"
        "pub fn d() {\n    /// E.\n    let e = 1;\n}\n",
        {"private-doc": 4},
    ),
    "runtime/src/late.rs": ("//! A.\nuse a::b;\n//! C.\n", {"comment": 1}),
    "runtime/src/excuse.rs": (
        '#[ignore = "TODO"]\nfn a() {}\n'
        '#[allow(dead_code, reason = "unused for now")]\nfn b() {}\n',
        {"excuse": 2},
    ),
    "runtime/src/allow.rs": (
        "#![allow(dead_code)]\n#[expect(unused)]\nfn a() {}\n#[cfg_attr(b, allow(unused))]\n"
        "fn c() {}\n",
        {"suppressed-check": 3},
    ),
    "runtime/src/ignored.rs": ("#[test]\n#[ignore]\nfn a() {}\n", {"skipped-test": 1}),
    "runtime/src/swallow.rs": (
        "pub fn a() {\n    let _ = b();\n    let _ = c().await;\n    d().ok();\n}\n",
        {"swallowed-error": 3},
    ),
    "runtime/src/panic.rs": (
        'pub fn a() {\n    b().unwrap();\n    c().expect("d");\n    panic!("e");\n'
        "    unreachable!()\n}\n",
        {"panic": 4},
    ),
    "runtime/src/shipped.rs": (
        "#[cfg(not(test))]\npub fn a() { b().unwrap(); }\n"
        '#[cfg(any(test, feature = "c"))]\npub fn c() { d().unwrap(); }\n'
        '#[cfg(not(all(test, feature = "c")))]\npub fn e() { f().unwrap(); }\n'
        "#[cfg(all(any(test, unix), windows))]\npub fn g() { h().unwrap(); }\n"
        '#[cfg(feature = "test")]\npub fn i() { j().unwrap(); }\n'
        "#[cfg_attr(test, inline)]\npub fn k() { l().unwrap(); }\n"
        "#[cfg(not(test))]\nmod real;\n#[cfg(any(test, unix))]\nmod inline {\n"
        '    include!("shipped/part.rs");\n}\n',
        {"panic": 6},
    ),
    "runtime/src/shipped/real.rs": ("fn a() { b().unwrap(); }\n", {"panic": 1}),
    "runtime/src/shipped/part.rs": ("fn a() { b().unwrap(); }\n", {"panic": 1}),
    "runtime/examples/prover.rs": ("pub fn a() { MockProver::run(); }\n", {"stand-in": 1}),
    "sdk/a.ts": (
        "// why\nexport const a: any = 1; // @ts-ignore\n// @ts-expect-error b\n",
        {"comment": 1, "suppressed-check": 3},
    ),
    "sdk/b.ts": (
        "try { a() } catch {}\ntry { b() } catch (e) { /* c */ }\nd().catch(() => {})\n",
        {"comment": 1, "swallowed-error": 3},
    ),
    "sdk/c.ts": ("/** A. */\nfunction a() {}\n", {"private-doc": 1}),
    "sdk/d.ts": ("import {fakeWallet} from './wallet-mock.js'\n", {"stand-in": 1}),
    "sdk/a.mjs": (
        "#!/usr/bin/env node\n/* why */\ntry { a() } catch (e) {}\n",
        {"comment": 1, "swallowed-error": 1},
    ),
    "sdk/b.mjs": ("export function a() {\n  /** B. */\n  return 1\n}\n", {"private-doc": 1}),
    "sdk/c.mjs": ("import {createCircuitContext} from 'runtime'\n", {"stand-in": 1}),
    "sdk/skip.test.mjs": (
        "it.skip('a', b)\ntest('c', {skip: true}, d)\ntest.only('e', f)\n",
        {"skipped-test": 3},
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
    "sdk/skip.test.ts": (
        "it.skip('a', b)\ntest('c', {skip: true}, d)\ntest.only('e', f)\ndescribe.todo('g')\n",
        {"skipped-test": 4},
    ),
    "scripts/a.py": (
        '#!/usr/bin/env python3\n"""A."""\n# why\na = 1  # noqa: F401\n'
        'b = 2  # type: ignore\n"""c"""\n',
        {"comment": 2, "suppressed-check": 2},
    ),
    "scripts/b.py": ('def _a():\n    """B."""\n    return 1\n', {"private-doc": 1}),
    "scripts/c.py": ('def a():\n    """Temporary fix."""\n    return 1\n', {"excuse": 1}),
    "scripts/d.py": (
        "try:\n    print()\nexcept:\n    pass\ntry:\n    print()\nexcept Exception:\n    print()\n",
        {"swallowed-error": 2},
    ),
    "scripts/e.py": ("def a(): pass\ndef a(): pass\nprint(b)\n", {"lost-name": 2}),
    "scripts/f.py": ("from unittest import mock\nimport my_simulator\n", {"stand-in": 2}),
    "tests/test_a.py": (
        'class A(B):\n    def a(self):\n        self.skipTest("for now")\n'
        "        self.assertRaises(ValueError)\n",
        {"skipped-test": 1, "excuse": 1, "vague-refusal": 1, "lost-name": 1},
    ),
    "scripts/a.sh": (
        "#!/usr/bin/env bash\n# why\na || true\nb || :\nset +e\n# shellcheck disable=SC2034\nc=1\n",
        {"comment": 1, "swallowed-error": 3, "suppressed-check": 1},
    ),
    "scripts/b.sh": ('#!/usr/bin/env bash\nexport a="$(b)"\n', {"shell-warning": 1}),
    "scripts/heredoc.sh": (
        "#!/usr/bin/env bash\npython3 - <<'PY'\n# why\nPY\nnode <<'JS'\n// why\nJS\n"
        "cat > a.lean <<'LEAN'\n-- why\ntheorem a : b := sorry\nLEAN\nbash <<'SH'\n# why\nSH\n",
        {"comment": 4, "unproved": 1},
    ),
    ".github/workflows/a.yml": (
        "# why\non: push\njobs:\n  a:\n    steps:\n      - run: |\n          # why\n"
        "          a || true\n      - run: b || true\n        continue-on-error: true\n",
        {"comment": 2, "swallowed-error": 3},
    ),
    "sdk/A.swift": (
        "// why\n/* b */\n/// C.\nprivate func c() {}\nfunc d() {\n    try? e()\n"
        "    do { try f() } catch {}\n}\n",
        {"comment": 2, "private-doc": 1, "swallowed-error": 2},
    ),
    "sdk/Skip.swift": ('func a() throws { throw XCTSkip("b") }\n', {"skipped-test": 1}),
    "sdk/A.kt": (
        '// why\n/* b */\n/** C. */\nprivate fun c() {}\n@Suppress("D")\nfun d() {\n'
        "    try { e() } catch (f: Exception) {}\n}\n@Ignore\nfun g() {}\n",
        {
            "comment": 2,
            "private-doc": 1,
            "suppressed-check": 1,
            "swallowed-error": 1,
            "skipped-test": 1,
        },
    ),
    "sdk/a.c": ("/* why */\n/** B. */\nint a; // c\n", {"comment": 3}),
    "sdk/a.h": ("/* why */\nint a(void);\n", {"comment": 1}),
    "sdk/a.html": ("<!-- why --><p># no</p>\n", {"comment": 1}),
    "sdk/a.rb": ("# why\na = '# no'\n", {"comment": 1}),
    "sdk/a.cpp": ("// why\nint a;\n", {"comment": 1}),
    "docs/live.json": (
        '{"runs": [{"live": true, "host": "Ledger 8 simulator"}]}',
        {"stand-in": 1},
    ),
    "docs/network.json": (
        '{"network": "localnet", "proofs": {"kind": "mock"}}',
        {"stand-in": 1},
    ),
}
ACCEPTED = {
    "Noctium/Strings.lean": (
        "-- SPDX-License-Identifier: MIT\nimport Lean\n/-! Module. -/\n"
        '/-- Public. A sorry for `partial def`. -/\ndef a := "-- no /- no \\" -- no"\n'
        'def b := r#"-- "no" \\"# ++ "/-"\ndef c := \'"\'\ndef «d--e» := \'-\'\n'
        "theorem f' : a = a := by simp [admit, g]\ndef h := !admit\n"
        "def i := f'\"' -- no\"\n#print axioms f'\n"
    ),
    "Noctium/Guard.lean": "/-- error: this is not yet supported -/\n#guard_msgs in\ndef a := 1\n",
    "tests/Partial.lean": "partial def a := a\n",
    "tests/exercises/start/Hole.lean": "theorem a : b := sorry\n",
    "tests/proof-corpus/negatives/Claim.lean": "axiom a : False\n",
    "proofs/Option.lean": "set_option linter.unusedVariables true\nset_option maxRecDepth 900\n",
    "runtime/src/inclusion.rs": 'fn report() { json!({"finalizedHeight": r.height, "finalizedHash": r.block_hash}); }',
    "runtime/src/good.rs": (
        "//! Module.\n//! More.\n#![forbid(unsafe_code)]\n/// Public.\n#[inline]\n"
        'pub fn a() -> &\'static str { "// no /* no" }\n/// B.\n'
        "pub enum B {\n    /// C.\n    C,\n}\n"
        "/// D.\npub trait D {\n    /// E.\n    fn e();\n}\n"
        '#[allow(dead_code, reason = "the FFI reads it")]\npub fn f() { let _guard = g(); }\n'
        "#[cfg(test)]\nmod checks {\n    fn a() { b().unwrap(); }\n}\n"
        "#[cfg(test)]\nmod only_here;\n"
        '#[cfg(test)]\nmod inline {\n    include!("good/part.rs");\n}\n'
        "#[test]\nfn g() { b().unwrap(); }\n#[tokio::test]\nasync fn h() { b().unwrap(); }\n"
        '#[cfg(all(test, feature = "c"))]\nfn i() { b().unwrap(); }\n'
        "#[cfg(all(not(windows), test))]\nmod checked {\n    fn a() { b().unwrap(); }\n}\n"
    ),
    "runtime/Cargo.toml": (
        '[features]\nlocalnet = []\n[dependencies]\na = { version = "1", optional = true }\n'
        'b = { version = "1" }\nc = "1"\n'
    ),
    "scripts/features.sh": (
        '#!/bin/sh\ncargo build --features localnet,a\ncargo build --features "$features"\n'
        "features=localnet\necho $features\ncargo build --package other --features binary\n"
    ),
    "scripts/features.py": 'B = "b"\nFEATURES = B\nA = ["--features", FEATURES]\n',
    "tests/b-evidence.json": '{"runs": [{"recordedOn": "2026-12-24"}]}',
    "docs/development/b.json": '{"sourceRevision": "%s"}' % ("a" * 40),
    "docs/development/c.json": '{"durationSeconds": 5}',
    "docs/development/report.json": f"[{REPORT}]",
    "scripts/proofs/check-report.py": pin(f"[{REPORT}]"),
    "docs/development/sdk-gate-records.json": '{"gate": "a"}',
    "docs/development/policy.json": '{"rule": "a"}',
    "tests/fixtures/c-evidence.json": "{}",
    "tests/compact/reads.mjs": (
        "const a = readFileSync('tests/a-evidence.json')\nconst c = process.argv[2]\n"
        "writeFileSync(c, 'tests/a-evidence.json')\ncopyFileSync('tests/a-evidence.json', c)\n"
    ),
    "tests/compact/says.mjs": (
        "import '@midnight-ntwrk/compact-runtime'\nconst [a] = process.argv.slice(2)\n"
        "const b = {comparison: 'Compact JavaScript, without proof and without ledger'}\n"
        "writeFileSync(a, b)\n"
    ),
    "tests/compact/scratch.mjs": (
        "import '@midnight-ntwrk/compact-runtime'\nconst [a] = process.argv.slice(2)\n"
        "const b = join(c, 'd')\nwriteFileSync(b, a)\nconst e = resolve(b)\nwriteFileSync(e, a)\n"
    ),
    "tests/compact/plain.mjs": "const [a] = process.argv.slice(2)\nwriteFileSync(a, b)\n",
    "tests/compact/shell.sh": (
        "#!/bin/sh\n: compact-runtime\nnode - <<'NODE'\nconst a = process.argv[2]\n"
        "writeFileSync(a, b)\nNODE\n"
    ),
    "tests/said-evidence.json": (
        '{"date": "2026-12-24", "runs": [{"by": "tests/compact/says.mjs", '
        '"comparison": "Compact JavaScript, without proof and without ledger"}]}'
    ),
    "tests/plain-evidence.json": '{"date": "2026-12-24", "by": "tests/compact/plain.mjs"}',
    "tests/fixtures/cites-evidence.json": '{"by": "tests/compact/says.mjs"}',
    "docs/development/cites.json": '{"date": "2026-12-24", "by": "tests/compact/says.mjs"}',
    "tests/compact/reads.sh": (
        "#!/bin/sh\ncmp tests/a-evidence.json b\ncp tests/a-evidence.json b\n"
        "read -r a < tests/a-evidence.json\necho $a\nnode tests/compact/a.mjs > b\n"
    ),
    "tests/live.mjs": "writeFileSync('tests/a-evidence.json', a)\n",
    "docs/features.yml": "run: cargo build --features gone\n",
    "runtime/tests/outcome.rs": (
        "fn a() {\n    if let Ok(b) = c() { assert!(b); } else { panic!() }\n"
        "    if let Some(b) = c() { assert!(b); }\n    if let Ok(b) = c() { d(b); }\n"
        "    match c() { Err(LIMIT) => {} Ok(b) => assert!(b), Err(e) => panic!() }\n"
        "    match c() { Err(_) => {} Ok(b) => d(b) }\n}\n"
    ),
    "runtime/tests/name.rs": (
        "#[test]\nfn a_fake_chain_keeps_the_finalized_call() { FakeChain::new(); }\n"
        "#[test]\nfn a_call_is_finalized() { deploy(); }\n"
        "#[test]\nfn a_call_is_kept() { FakeChain::new(); }\n"
        "fn finalized() { FakeChain::new(); }\n"
    ),
    "runtime/src/good/only_here.rs": "mod deeper;\nfn a() { b().unwrap(); }\n",
    "runtime/src/good/only_here/deeper.rs": "fn a() { b().unwrap(); }\n",
    "runtime/src/good/part.rs": 'include!("more.rs");\nfn a() { b().unwrap(); }\n',
    "runtime/src/good/more.rs": "fn a() { b().unwrap(); }\n",
    "runtime/tests/good.rs": 'fn a() { b().unwrap(); }\n#[ignore = "needs a node"]\nfn c() {}\n',
    "scripts/good.rs": "pub fn a() { b().unwrap(); }\n",
    "sdk/good.ts": (
        '/** Public. */\nexport const a = "// no"\nexport const b = `/* no ${a}`\n'
        "try { c() } catch (error) { report(error) }\nd().catch((error) => report(error))\n"
    ),
    "sdk/test/types.ts": "// @ts-expect-error an integer needs bigint\na(1)\n",
    "sdk/good.test.mjs": (
        "import {mock} from './mock.mjs'\nassert.throws(() => a('// no'), /b/)\n"
        "test('c', {skip: false}, d)\nconst url = 'https://a.b/c'\n"
        "assert.throws(a, {name: 'TypeError', message: 'b'}, 'c')\n"
        "assert.rejects(a, error => error.code === 'b')\nassert.throws(a, depthError)\n"
        "check.rejects(a, 'invalid_reply')\nassert.equal(a, 'b')\n"
    ),
    "sdk/good.test.ts": (
        "test('c', {skip: false}, d)\nassert.throws(a, {message: 'b'})\nit('e', f)\n"
    ),
    "scripts/good.py": (
        '#!/usr/bin/env python3\n"""Module."""\n\n\ndef a() -> str:\n    """Return a mark."""\n'
        '    try:\n        return "# no"\n    except ValueError as error:\n'
        '        raise SystemExit("b") from error\n'
    ),
    "tests/test_good.py": (
        "import unittest\nfrom unittest import mock\n\n\nclass A(unittest.TestCase):\n"
        '    def test_a(self):\n        with self.assertRaisesRegex(ValueError, "b"):\n'
        "            mock.a()\n        with self.assertRaises(ValueError) as caught:\n"
        "            mock.b()\n        self.assertEqual(caught.exception.args, ())\n"
    ),
    "scripts/good.sh": (
        '#!/usr/bin/env bash\nset -euo pipefail\necho "# no" "${1#*/}" \'# no\' $#\n'
        "cat <<'EOF'\n# no\nEOF\ntrue && a\n"
    ),
    ".github/workflows/good.yml": (
        'on: push\njobs:\n  a:\n    steps:\n      - uses: a/b@0123 # v4.1\n        name: "# no"\n'
        '      - run: |\n          echo "# no"\n'
    ),
    "sdk/Good.swift": (
        '/// Public.\npublic func a() -> String { "// no" }\nfunc b() {\n'
        "    do { try c() } catch { report(error) }\n}\n"
    ),
    "sdk/Good.kt": (
        '/** Public. */\nfun a(): String = "// no"\nfun b() {\n'
        "    try { c() } catch (error: Exception) { report(error) }\n}\n"
    ),
    "sdk/good.h": "/** Public. */\nconst char *a(void);\n",
    "sdk/good.cpp": 'const char *a = "// no";\n',
    "docs/platform.json": '{"network": "localnet", "platform": "iOS 27.0 simulator arm64"}',
    "docs/offline.json": '{"live": false, "scope": "Ledger 8 simulator only"}',
}
OTHER_RULES = {"relabelled-record", "unrun-test", "unrun-test-file", "unpublished-version"}


def example_hits(sources: dict[str, str]) -> dict:
    """Write the sources to a new directory and count what the check finds there."""
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory).resolve()
        for name, text in sources.items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_text(text)
        return CHECK["counted"](CHECK["source_hits"](root, sorted(sources)))


class Rules(unittest.TestCase):
    """Every rule refuses its bad examples and accepts the good ones."""

    maxDiff = None

    def test_bad_examples_are_refused(self):
        found = example_hits({name: text for name, (text, _) in REFUSED.items()})
        for name, (_, expected) in REFUSED.items():
            with self.subTest(name):
                self.assertEqual(found.get(name, {}), expected)

    def test_good_examples_are_accepted(self):
        self.assertEqual(example_hits(ACCEPTED), {})

    def test_every_rule_has_a_bad_example(self):
        shown = {rule for _, expected in REFUSED.values() for rule in expected}
        self.assertEqual(shown | OTHER_RULES, set(CHECK["RULES"]))

    def test_a_feature_list_on_the_next_line_is_found_there(self):
        text = 'A = [\n  "--features",\n  "gone",\n]\n'
        self.assertEqual(list(CARGO.named_features("a.py", text)), [(3, "gone")])

    def test_a_required_dependency_is_no_feature(self):
        with tempfile.TemporaryDirectory() as directory:
            manifest = '[dependencies]\na = { version = "1", optional = true }\n'
            (Path(directory) / "Cargo.toml").write_text(manifest + 'b = { version = "1" }\n')
            found = CARGO.crate_features(Path(directory), ["Cargo.toml"])
        self.assertEqual(found, {"default", "a"})

    def test_each_excuse_is_refused(self):
        for text in (
            "FIXME",
            "HACK",
            "a workaround",
            "a simplified version",
            "a placeholder until b",
            "not yet implemented",
            "we do that in a later release",
            "good enough",
        ):
            with self.subTest(text):
                self.assertEqual(len(TOOLS.excuses("a", 1, text)), 1)

    def test_plain_words_are_no_excuse(self):
        for text in ("a temporary directory", "names not yet seen", "todo lists", "a placeholder"):
            with self.subTest(text):
                self.assertEqual(TOOLS.excuses("a", 1, text), [])

    def test_unclosed_lean_text_ends_at_the_end_of_the_file(self):
        for text, kind in (("/- a /- b -/", "block"), ('"a', "literal"), ('r#"a"', "literal")):
            with self.subTest(text):
                found = list(LEAN.spans(text))
                self.assertEqual([(s.kind, s.end) for s in found], [(kind, len(text))])


COMMENTS = {
    ".html": "<!-- why -->\n",
    ".lean": "-- why\n",
    ".py": "# why\n",
    ".rb": "# why\n",
    ".sh": "# shellcheck shell=bash\n# why\n",
    ".yml": "# why\na: 1\n",
}


class Sources(unittest.TestCase):
    """No file passes because nothing reads it."""

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()

    def refusal(self, name: str, raw: bytes) -> str:
        (self.root / name).write_bytes(raw)
        with self.assertRaises(TOOLS.ToolError) as caught:
            CHECK["source_hits"](self.root, [name])
        return str(caught.exception)

    def test_each_type_of_code_is_read(self):
        files = {f"a{end}": COMMENTS.get(end, "// why\n") for end in SOURCES.CODE}
        self.assertEqual(example_hits(files), {name: {"comment": 1} for name in sorted(files)})

    def test_a_file_that_is_no_utf_8_text_is_named(self):
        for end in (*SOURCES.CODE, *SOURCES.DATA):
            with self.subTest(end):
                found = self.refusal(f"a{end}", b"// why\n// \xff\n")
                self.assertEqual(found, f"a{end}: no UTF-8 text at byte 10")

    def test_an_unknown_type_is_named(self):
        for name in ("New.java", "new-tool", "a.tsx", "a.PY"):
            with self.subTest(name):
                found = self.refusal(name, b"#!/usr/bin/env bash\na || true\n")
                self.assertIn(f"{name}: no rule reads this type of file", found)

    def test_a_type_that_no_rule_reads_can_be_listed(self):
        for name in (*(f"a{end}" for end in SOURCES.NOT_READ), *SOURCES.NAMES_NOT_READ):
            (self.root / name).write_bytes(b"\xff")
            SOURCES.refuse_unread(self.root, [name])

    def test_a_file_that_ast_grep_skips_is_named(self):
        (self.root / "a.md").write_text("// why\n")
        with self.assertRaisesRegex(TOOLS.ToolError, "did not read:\na.md"):
            TOOLS.ast_grep(self.root, ["a.md"])


class ProjectChecks(unittest.TestCase):
    """The rules that reuse a project script read its report and refuse its failure."""

    def report(self, versions: str, unrun: str, suites: str = "") -> list[tuple[str, str]]:
        with tempfile.TemporaryDirectory() as directory:
            scripts = Path(directory) / "scripts"
            scripts.mkdir()
            (scripts / "check-midnight-versions.py").write_text(versions)
            (scripts / "list-unrun-tests.py").write_text(unrun)
            (scripts / "check-runtime-suites.py").write_text(suites)
            return [(hit.rule, hit.path) for hit in TOOLS.project_hits(Path(directory))]

    def test_reports_become_hits(self):
        versions = 'print("a/b.toml: zkir 9 is not a listed release")\nraise SystemExit(1)\n'
        unrun = 'print("python: no workflow runs 1 of 2 test files")\nprint("  tests/test_a.py")\n'
        suites = 'import sys\nassert sys.argv[1:] == ["--unrun"]\nprint("a/b.rs:3: b c::d")\n'
        self.assertEqual(
            self.report(versions, unrun, suites),
            [
                ("unpublished-version", "a/b.toml"),
                ("unrun-test-file", "tests/test_a.py"),
                ("unrun-test", "a/b.rs"),
            ],
        )

    def test_a_script_that_stops_early_is_refused(self):
        with self.assertRaisesRegex(TOOLS.ToolError, "no ruby"):
            self.report("", 'raise SystemExit("no ruby")\n')
        with self.assertRaisesRegex(TOOLS.ToolError, "no cargo"):
            self.report("", "", 'raise SystemExit("no cargo")\n')

    def test_a_version_check_that_crashes_is_refused(self):
        for crash in (
            'raise RuntimeError("gone")\n',
            'print("half done")\nraise SystemExit(1)\n',
        ):
            with (
                self.subTest(crash),
                self.assertRaisesRegex(TOOLS.ToolError, "check-midnight-versions.py failed"),
            ):
                self.report(crash, "")

    def test_a_related_check_that_fails_without_a_message_is_reported(self):
        with tempfile.TemporaryDirectory() as directory:
            scripts = Path(directory) / "scripts"
            scripts.mkdir()
            (scripts / "check-refusal-guards.py").write_text("raise SystemExit(1)\n")
            (scripts / "check-bare-refusals.py").write_text("")
            found = CHECK["related_checks"](Path(directory))
        self.assertEqual(found, ["check-refusal-guards.py failed without a message"])

    def test_a_file_that_ast_grep_cannot_read_is_refused(self):
        with (
            tempfile.TemporaryDirectory() as directory,
            self.assertRaisesRegex(TOOLS.ToolError, "gone.rs"),
        ):
            TOOLS.ast_grep(Path(directory), ["gone.rs"])


RECORD = {
    "target": "midnight-ledger-9-zkir-3.2.1",
    "command": "run a",
    "recordedOn": "2026-12-20",
    "sources": {"a.rs": {"sha256": "a" * 64, "bytes": 10}},
    "calls": [
        {"name": "b", "transactionId": "b" * 64, "keySha256": "c" * 64, "seconds": 5},
        {"name": "d", "transactionId": "d" * 64, "keySha256": "e" * 64, "seconds": 6},
    ],
}
UNMARKED = {"compiler": "0.36.0", "sha256": "a" * 64, "command": "a", "k": 9, "result": "ok"}


COMMIT_RECORDS = (
    *(
        f"docs/development/{name}.json"
        for name in (
            "bounded-scalars-elaboration",
            "private-claim-elaboration",
            "sdk-caller-readback",
            "sdk-constructor-readback",
            "sdk-deployment-corpus",
            "sdk-inspect-readback",
            "sdk-pair-arguments-readback",
            "sdk-pair-registration-replay",
            "sdk-pair-witness-readback",
            "sdk-scalar-readback",
            "sdk-scalar-registration",
            "sdk-scalar-registration-replay",
        )
    ),
    "tests/helpers/helper-prove-evidence.json",
    "tests/narrow-byte-packing-evidence.json",
    "tests/private-claim-privacy-evidence.json",
    "tests/two-byte-uint-codec-evidence.json",
    "tests/utf8-byte-literals-evidence.json",
    "tests/zero-only-uint-codec-evidence.json",
)


class RunRecords(unittest.TestCase):
    """A record of a run may only change together with a mark of a new run."""

    def places(self, change, record: dict = RECORD) -> list[str]:
        new = json.loads(json.dumps(record))
        change(new)
        return RUNS.relabelled(record, new)

    def test_a_relabelled_record_is_refused(self):
        for key, value in (("target", "midnight-ledger-10-zkir-4.0.0"), ("command", "b")):
            with self.subTest(key):
                self.assertEqual(
                    self.places(lambda new, change={key: value}: new.update(change)), [key]
                )

    def test_a_copied_digest_is_refused(self):
        file = {"sha256": "f" * 64, "bytes": 11}
        self.assertEqual(
            self.places(lambda new: new["sources"].update({"a.rs": file})),
            ["sources.a.rs.sha256", "sources.a.rs.bytes"],
        )

    def test_a_refreshed_record_with_other_digests_needs_another_commit(self):
        def flipped(value: object) -> object:
            if isinstance(value, dict):
                return {key: flipped(item) for key, item in value.items()}
            if isinstance(value, list):
                return [flipped(item) for item in value]
            return "0" * 64 if isinstance(value, str) and RUNS.DIGEST.match(value) else value

        for path in COMMIT_RECORDS:
            current = json.loads((ROOT / path).read_text())
            old = {**current, "commit": "1" * 40}
            new = flipped(current)
            with self.subTest(path):
                self.assertNotEqual(new, current)
                for before in (current, old):
                    self.assertEqual(RUNS.relabelled(before, {**new, "commit": "2" * 40}), [])
                self.assertNotEqual(RUNS.relabelled(old, {**new, "commit": "1" * 40}), [])

    def test_a_new_run_passes(self):
        def rerun(new: dict) -> None:
            new.update(target="midnight-ledger-10-zkir-4.0.0", recordedOn="2026-12-24")
            new["sources"]["a.rs"]["sha256"] = "f" * 64

        self.assertEqual(self.places(rerun), [])

    def test_the_run_of_one_call_does_not_cover_another(self):
        def rerun(new: dict) -> None:
            new["calls"][0].update(transactionId="f" * 64, keySha256="f" * 64)
            new["calls"][1].update(keySha256="f" * 64)

        self.assertEqual(self.places(rerun), ["calls[].keySha256"])

    def test_an_edited_list_item_is_compared_with_itself(self):
        change = {"keySha256": "f" * 64}
        places = self.places(lambda new: new["calls"][1].update(change))
        self.assertEqual(places, ["calls[].keySha256"])
        record = {"date": "2026-12-20", "checks": ["a", "b", "c"]}
        self.assertEqual(self.places(lambda new: new["checks"].reverse(), record), [])

    def test_a_measured_result_shows_a_run(self):
        record = {"date": "2026-12-20", "gates": 9, "sha256": "a" * 64}
        change = {"gates": 10, "sha256": "f" * 64}
        self.assertEqual(self.places(lambda new: new.update(change), record), [])
        change = {"seconds": 7, "keySha256": "f" * 64}
        self.assertEqual(self.places(lambda new: new["calls"][0].update(change)), [])

    def test_the_commit_of_a_run_is_a_mark_and_that_of_a_tool_is_not(self):
        for key, refused in (
            ("sourceRevision", []),
            ("commit", []),
            ("ledgerRevision", ["ledgerRevision", "tool"]),
            ("nativeSource", ["nativeSource.revision", "tool"]),
        ):
            old = {"revision": "a" * 40} if key == "nativeSource" else "a" * 40
            new = {"revision": "b" * 40} if key == "nativeSource" else "b" * 40
            record = {"date": "2026-12-20", key: old, "tool": "1.0"}
            with self.subTest(key):
                found = self.places(
                    lambda after, k=key, v=new: after.update({k: v, "tool": "1.1"}), record
                )
                self.assertEqual(found, refused)

    def test_a_record_without_marks_is_refused_when_only_labels_change(self):
        change = {"compiler": "0.36.1", "sha256": "b" * 64, "command": "b", "extra": "c" * 64}
        places = self.places(lambda new: new.update(change), UNMARKED)
        self.assertEqual(places, ["compiler", "sha256", "command", "extra"])
        for result in ({"k": 10}, {"result": "refused"}):
            with self.subTest(result):
                both = {**change, **result}
                self.assertEqual(self.places(lambda new, b=both: new.update(b), UNMARKED), [])

    def test_a_version_inside_a_text_is_a_label(self):
        places = self.places(
            lambda new: new.update(scope="Ledger 10 with 0.36.1"), {"scope": "Ledger 9 with 0.36.0"}
        )
        self.assertEqual(places, ["scope"])

    def test_a_version_number_is_no_result(self):
        record = {"zkir": {"major": 3, "minor": 2}}
        places = self.places(lambda new: new.update(zkir={"major": 4, "minor": 0}), record)
        self.assertEqual(places, ["zkir.major", "zkir.minor"])

    def test_a_claim_can_be_withdrawn(self):
        def withdraw(new: dict) -> None:
            new["calls"][0].update(status="needs evidence", note="the run is gone")

        self.assertEqual(self.places(withdraw), [])
        self.assertEqual(self.places(lambda new: new["calls"].reverse()), [])

    def test_a_removed_result_needs_a_new_run(self):
        cases = [{"name": "a", "result": "passed"}, {"name": "b", "result": "failed"}]
        run = {"recordedOn": "2026-12-20", "cases": cases, "passed": 1, "failures": 1}

        def drop_case(new: dict) -> None:
            new["cases"].pop()

        def drop_case_and_adjust_count(new: dict) -> None:
            new["cases"].pop()
            new["failures"] = 0

        def drop_count(new: dict) -> None:
            new.pop("failures")

        unmarked = {key: value for key, value in run.items() if key != "recordedOn"}
        for drop, place in (
            (drop_case, "cases[] is gone"),
            (drop_case_and_adjust_count, "cases[] is gone"),
            (drop_count, "failures is gone"),
        ):
            for record in (run, unmarked):
                with self.subTest(drop.__name__, marked=record is run):

                    def rerun(new: dict, drop=drop) -> None:
                        drop(new)
                        new["recordedOn"] = "2026-12-25"

                    self.assertEqual(self.places(rerun, record), [])
                    self.assertEqual(self.places(drop, record), [place])

    def test_a_new_run_of_one_item_does_not_explain_a_removed_one(self):
        cases = [{"name": "a", "seconds": 1.5}, {"name": "b", "seconds": 2.5, "error": "x"}]

        def rerun_the_other(new: dict) -> None:
            new["cases"].pop()
            new["cases"][0]["seconds"] = 1.6

        def rerun_all(new: dict) -> None:
            rerun_the_other(new)
            new["recordedOn"] = "2026-12-25"

        def date_only(new: dict) -> None:
            new["cases"].pop()
            new["recordedOn"] = "2026-12-25"

        dated = {"recordedOn": "2026-12-20", "cases": cases}
        nested = {"recordedOn": "2026-12-20", "report": {"cases": cases}}
        for record in (dated, {"cases": cases}):
            with self.subTest(record=record):
                self.assertEqual(self.places(rerun_the_other, record), ["cases[] is gone"])
        self.assertEqual(self.places(rerun_all, dated), [])
        self.assertEqual(self.places(date_only, dated), ["cases[] is gone"])

        def in_report(new: dict) -> None:
            rerun_the_other(new["report"])

        self.assertEqual(self.places(in_report, nested), ["report.cases[] is gone"])

    def test_bundle_inventory_requires_exact_fields(self):
        path = "docs/development/inventory.json"
        entry = dict(name="source", path="source/a", role="source", sha256="a" * 64, size=8)
        compiler = dict(sourceDigest="b" * 64)
        inventory = dict(compiler=compiler, entries=[entry])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / path).parent.mkdir(parents=True)

            def refused(value):
                (root / path).write_text(json.dumps(value))
                return [hit.rule for hit in RUNS.unmarked_hits(root, [path])]

            self.assertEqual(refused(inventory), [])
            for record in (
                dict(inventory, compiler={}), dict(inventory, status="passed"),
                dict(inventory, compiler=dict(compiler, result="passed")),
                dict(inventory, entries=[dict(entry, receipt={})]),
                dict(inventory, stages=[{"transaction": "submitted"}]),
                dict(inventory, entries=[dict(entry, size=True)]),
                dict(inventory, entries=[]), dict(readback="accepted"),
            ):
                with self.subTest(record=record):
                    self.assertEqual(refused(record), ["unmarked-record"])

    def test_review_binds_path_and_both_versions(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)

            def git(*args):
                subprocess.run(["git", "-c", "user.name=a", "-c", "user.email=a@example.invalid",
                                *args], cwd=root, check=True, capture_output=True)

            git("init", "-b", "main")
            paths = ["docs/development/" + name + ".json" for name in
                     ("sdk-supplement", "confidential-token-mint-case", "third")]
            (root / paths[0]).parent.mkdir(parents=True)
            old = b'{"command":"old","recordedOn":"2026-12-01"}'
            new = b'{"command":"new","recordedOn":"2026-12-01"}'
            for path in paths:
                (root / path).write_bytes(old)
            git("add", ".")
            git("commit", "-m", "base")
            table = root / "scripts/code_rules/reviewed-records.json"
            table.parent.mkdir(parents=True)
            rows = {path: dict(base=hashlib.sha256(old).hexdigest(),
                               new=hashlib.sha256(new).hexdigest(), reason="reviewed")
                    for path in paths[:2]}
            table.write_text(json.dumps(rows))

            def hits():
                return [hit.path for hit in RUNS.relabelled_hits(root, "main")]

            for path in paths[:2]:
                (root / path).write_bytes(new)
            self.assertEqual(hits(), [])
            for path in paths[:2]:
                (root / path).write_bytes(new + b" ")
                self.assertEqual(hits(), [path])
                (root / path).write_bytes(new)
            (root / paths[2]).write_bytes(new)
            self.assertEqual(hits(), [paths[2]])
            table.write_text(json.dumps({**rows, paths[2]: rows[paths[0]]}))
            self.assertEqual(hits(), [paths[2]])
            table.write_text(json.dumps(rows))
            (root / paths[2]).write_bytes(old)
            (root / paths[0]).write_bytes(old + b" ")
            git("commit", "-m", "changed base", "--", paths[0])
            (root / paths[0]).write_bytes(new)
            self.assertEqual(hits(), [paths[0]])
            git("commit", "-am", "reviewed files now on main")
            with contextlib.redirect_stdout(io.StringIO()) as messages:
                self.assertEqual(hits(), [])
            self.assertEqual(messages.getvalue().count("no longer needed"), 2)
            (root / paths[0]).write_bytes(old)
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(hits(), [paths[0]])

    def test_the_merge_base_is_what_counts(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)

            def git(*words: str) -> None:
                identity = ["-c", "user.name=a", "-c", "user.email=a@example.invalid"]
                command = ["git", *identity, *words]
                subprocess.run(command, cwd=root, check=True, capture_output=True)

            def write(name: str, record: dict) -> None:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(json.dumps(record, indent=1))

            git("init", "-b", "main")
            for name in ("edited", "copied", "moved", "rerun"):
                write(f"docs/development/{name}.json", {**RECORD, "name": name})
            write("tests/fixtures/a-evidence.json", RECORD)
            git("add", ".")
            git("commit", "-m", "a")
            git("checkout", "-b", "work")
            relabelled = {**RECORD, "command": "b"}
            write("docs/development/edited.json", {**relabelled, "name": "edited"})
            write("docs/development/rerun.json", {**relabelled, "recordedOn": "2026-12-24"})
            write("docs/development/twin.json", {**relabelled, "name": "copied"})
            git("mv", "docs/development/moved.json", "docs/development/new.json")
            write("docs/development/new.json", {**relabelled, "name": "moved"})
            write("tests/fixtures/a-evidence.json", relabelled)
            git("add", ".")
            git("commit", "-m", "b")
            git("checkout", "main")
            write("docs/development/copied.json", {**relabelled, "name": "copied"})
            git("commit", "-am", "c")
            git("checkout", "work")
            hits = [(hit.path, hit.text) for hit in RUNS.relabelled_hits(root, "main")]
            with self.assertRaisesRegex(TOOLS.ToolError, "gone"):
                list(RUNS.relabelled_hits(root, "gone"))
        names = ("edited", "new", "twin")
        self.assertEqual(hits, [(f"docs/development/{name}.json", "command") for name in names])


class KnownHits(unittest.TestCase):
    """The list of known hits can only get shorter."""

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.known = self.root / CHECK["KNOWN"]
        self.known.parent.mkdir(parents=True)
        self.report = CHECK["report"]
        self.addCleanup(self.report.__globals__.__setitem__, "ROOT", ROOT)
        self.report.__globals__["ROOT"] = self.root

    def compare(self, hits: list, known: dict, update: bool = False) -> list[str]:
        self.known.write_text(json.dumps(known))
        return self.report(hits, update)

    def hits(self, count: int) -> list:
        return [TOOLS.Hit("comment", "a.py", line + 1, "# why") for line in range(count)]

    def test_the_known_number_passes(self):
        self.assertEqual(self.compare(self.hits(2), {"a.py": {"comment": 2}}), [])

    def test_a_new_hit_is_shown_with_its_place(self):
        lines = self.compare(self.hits(3), {"a.py": {"comment": 2}})
        self.assertIn("a.py: comment 3, known 2.", lines[0])
        self.assertEqual(lines[-1], "  a.py:3: # why")

    def test_a_repaired_hit_must_leave_the_list(self):
        lines = self.compare(self.hits(1), {"a.py": {"comment": 2}})
        self.assertEqual(lines[0], "a.py: comment 1, known 2")

    def test_update_lowers_a_count_and_drops_a_clean_file(self):
        known = {"a.py": {"comment": 2, "excuse": 1}, "gone.py": {"comment": 1}}
        self.assertEqual(self.compare(self.hits(1), known, True), [])
        self.assertEqual(json.loads(self.known.read_text()), {"a.py": {"comment": 1}})

    def test_update_never_raises_a_count_or_adds_a_file(self):
        known = {"a.py": {"comment": 1}}
        new = TOOLS.Hit("comment", "b.py", 1, "# why")
        self.assertEqual(len(self.compare([*self.hits(2), new], known, True)), 5)
        self.assertEqual(json.loads(self.known.read_text()), known)

    def test_a_missing_list_fails_and_only_update_writes_it(self):
        for update in (False, True):
            self.assertIn("was missing", self.report(self.hits(1), update)[0])
            self.assertEqual(self.known.is_file(), update)
        self.assertEqual(json.loads(self.known.read_text()), {"a.py": {"comment": 1}})

    def test_a_switched_off_file_keeps_failing_after_an_update(self):
        text = f"// {SWITCH_OFF}\n\npub fn a() {{ b().unwrap(); }}\n"
        name = "runtime/src/a.rs"
        (self.root / name).parent.mkdir(parents=True)
        (self.root / name).write_text(text)
        for update in (True, False):
            hits = CHECK["source_hits"](self.root, [name])
            lines = self.compare(hits, {name: {"panic": 1}}, update)
            self.assertIn(f"{name}: suppressed-check 1, known 0.", lines[0])

    def test_the_list_may_not_grow_since_the_merge_base(self):
        def git(*words: str) -> None:
            identity = ["-c", "user.name=a", "-c", "user.email=a@example.invalid"]
            command = ["git", *identity, *words]
            subprocess.run(command, cwd=self.root, check=True, capture_output=True)

        def raised(known: dict) -> list[str]:
            self.known.write_text(json.dumps(known))
            with contextlib.redirect_stdout(io.StringIO()) as shown:
                found = CHECK["raised"](self.root, "main")
            self.assertEqual("NOT COMPARED: the merge base" in shown.getvalue(), first)
            return found

        check = self.root / CHECK["CHECK"]
        check.write_text('RULES = {\n    "comment": "a",\n    "excuse": "b",\n}\n')
        git("init", "-b", "main")
        git("add", ".")
        git("commit", "-m", "a")
        first = True
        self.assertEqual(raised({"a.py": {"comment": 9}}), [])
        first = False
        self.known.write_text('{"a.py": {"comment": 2}, "b.py": {"comment": 1}}')
        git("add", ".")
        git("commit", "-m", "b")
        for known in (
            {"a.py": {"comment": 2}, "b.py": {"comment": 1}},
            {"c.py": {"comment": 3}},
            {"a.py": {"comment": 1}},
            {"a.py": {"comment": 2, "new-rule": 4}},
        ):
            with self.subTest(known):
                self.assertEqual(raised(known), [])
        grown = {"a.py": {"comment": 3, "excuse": 1}, "b.py": {"comment": 1}}
        self.assertEqual(
            [line.partition(": ")[2].partition(".")[0] for line in raised(grown)],
            ["comment 4, 3 at the merge base", "excuse 1, 0 at the merge base"],
        )
        self.known.unlink()
        self.assertEqual(CHECK["raised"](self.root, "main"), [])

    def test_a_new_hit_makes_the_command_fail(self):
        replaced = {
            "source_files": lambda _: [],
            "source_hits": lambda *_: self.hits(1),
            "project_hits": lambda _: [],
            "related_checks": None,
            "relabelled_hits": lambda *_: [],
            "raised": lambda *_: ["comment 2, 1 at the merge base"],
        }
        main = CHECK["main"]
        saved = {name: main.__globals__[name] for name in replaced}
        self.addCleanup(main.__globals__.update, saved)
        self.addCleanup(setattr, sys, "argv", sys.argv)
        main.__globals__.update(replaced)
        sys.argv = ["check-code-rules.py"]
        listed = '{"a.py": {"comment": 1}}'
        for known, related, expected in (("{}", [], 1), (listed, [], 0), (listed, ["b"], 1)):
            self.known.write_text(known)
            main.__globals__["related_checks"] = lambda _, problems=related: problems
            with (
                contextlib.redirect_stderr(io.StringIO()),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                self.assertEqual(main(), expected)
        main.__globals__["related_checks"] = lambda _: []
        sys.argv = ["check-code-rules.py", "--base", "main"]
        self.known.write_text(listed)
        with contextlib.redirect_stderr(io.StringIO()) as shown:
            self.assertEqual(main(), 1)
        self.assertEqual(shown.getvalue(), "comment 2, 1 at the merge base\n")

    def test_new_files_count_before_they_are_added_to_git(self):
        subprocess.run(["git", "init", "--quiet"], cwd=self.root, check=True)
        (self.root / ".gitignore").write_text("ignored.py\n")
        (self.root / "ignored.py").write_text("")
        (self.root / "new.py").write_text("")
        self.assertEqual(CHECK["source_files"](self.root), [".gitignore", "new.py"])


if __name__ == "__main__":
    unittest.main()
