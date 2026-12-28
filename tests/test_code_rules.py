"""Test accepted and refused examples for each code rule."""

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
WITHDRAWALS = importlib.import_module("code_rules.withdrawn_rows")
REPLAY_WITHDRAWALS = importlib.import_module("code_rules.replay_withdrawals")
NATIVE_ROWS = importlib.import_module("code_rules.native_rows")
LEAN = importlib.import_module("code_rules.lean")
SOURCES = importlib.import_module("code_rules.sources")
SWITCH_OFF = "-".join(("ast-grep", "ignore"))

REPORT = '{"Noctium.a": {"axioms": ["propext"]}}'
CLAIM = '{"Noctium.a": {"axioms": "propext"}}'


def pin(text: str) -> str:
    """Write a script that pins the digest of a text."""
    return f'REPORT = "{hashlib.sha256(text.encode()).hexdigest()}"\n'


REFUSED = {
    "runtime/Cargo.toml": ('[dependencies]\nscale-value = { version = "0.18" }\n', {"scale-parser": 1}),
    "runtime/Cargo.lock": ('[[package]]\nname = "base58"\n', {"scale-parser": 1}),
    "generated.rs": (SOURCES.GENERATED_HEADERS[".rs"] + "\n", {"comment": 1}),
    "loader.rs": ('#[path = "generated.rs"]\nmod generated;', {"formatted-output": 1}),
    "runtime/src/untyped_input.rs": (
        "fn supply_inputs() { input_value(&input.ty, raw) }",
        {"plan-input-codec": 1},
    ),
    "runtime/src/localnet/bare_call.rs": (
        "async fn a() {\n    prepare_staged_transaction(&funded, own.native()).await?;\n"
        "    host.settle(migration, name, proved.native()).await?;\n"
        "    funded.finalize(proved()?.native()).await?;\n}\n",
        {"call-without-origin": 3},
    ),
    "runtime/tests/stale_plan.rs": (
        'fn plan() { json!({"schemaVersion":1,"entrypoint":"a","circuit":{"sharedBindings":[]},"operations":[]}) }',
        {"stale-impact-plan": 1},
    ),
    "runtime/tests/no_bindings.rs": (
        'fn plan() { json!({"schemaVersion":2,"entrypoint":"a","circuit":{},"operations":[]}) }',
        {"stale-impact-plan": 1},
    ),
    "proofs/PartialReset.lean": (
        "def start s := {s with unshieldedInputs := [], unshieldedOutputs := [], "
        "unshieldedSpendClaims := []}\n",
        {"partial-call-reset": 1},
    ),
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
    "Noctium/Frontend/Core.lean": (
        'def name := s!"${stem}{stx.raw.getPos?.getD 0}"\n',
        {"positioned-name": 1},
    ),
    "Noctium/IR.lean": (
        "def Effect.writeTarget : Effect → Option String\n  | .write a => some a\n  | _ => none\n",
        {"silent-default": 1},
    ),
    "proofs/Line.lean": ("import Lean\n-- why\ndef a := 1\n", {"comment": 1}),
    "proofs/Nested.lean": ("/- a /- b -/ -- c -/ def a := 1 -- d\n", {"comment": 2}),
    "proofs/Char.lean": ("def q := '\"' -- why\ndef r := '\"'\n", {"comment": 1}),
    "proofs/Prime.lean": ("def a' := b' -- why '\n", {"comment": 1}),
    "proofs/Raw.lean": ('def a := r"\\" -- why\ndef b := r#""--"# -- why\n', {"comment": 2}),
    "proofs/Late.lean": ("/-! A. -/\ndef a := 1\n/-! ## B -/\n", {"comment": 1}),
    "proofs/Second.lean": ("/-! A. -/\n/-! B. -/\ndef a := 1\n", {"comment": 1}),
    "proofs/PrivateDoc.lean": ("/-- A. -/\n@[simp] private def a := 1\n", {"private-doc": 1}),
    "proofs/Excuse.lean": ("/-- This does not\nyet hold. -/\ndef a := 1\n", {"excuse": 1}),
    "proofs/Claims.lean": (
        "axiom a : False\ntheorem b : c := by sorry\ntheorem d : c := by native_decide\n"
        "theorem e : c := by decide +native\ntheorem f : c := by admit\n"
        "theorem g : c := by\n  admit\ntheorem h : c := by bv_decide\n"
        "set_option debug.skipKernelTC true\n",
        {"unproved": 8},
    ),
    "tests/exercises/reference/Hole.lean": ("theorem a : b := sorry\n", {"unproved": 1}),
    "proofs/Kernel.lean": (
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
    "scripts/release/build.sh": (
        "#!/bin/sh\nA=0 cargo build --locked\ncargo  test\n",
        {"unpinned-rust": 2},
    ),
    "scripts/features.py": (
        'A = ["--features",\n     "gone"]\nFEATURES = "gone"\n',
        {"unknown-feature": 2},
    ),
    ".github/workflows/features.yml": (
        "on: push\njobs:\n  a:\n    steps:\n      - run: cargo build --features gone\n",
        {"unknown-feature": 1, "unpinned-rust": 1},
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
    "helper.rs": ("fn helper() {}"),
    "loader.rs": ('#[path = "helper.rs"]\nmod helper;\ninclude!("generated.rs");'),
    "runtime/src/localnet/whole_call.rs": (
        "async fn a() {\n    prepare_staged_transaction(&funded, &own).await?;\n"
        "    BoundTransaction::prepare_proved_call(own.native(), own.origin()).await?;\n"
        "    host.settle(migration, name, &retirement).await?;\n}\n"
    ),
    "runtime/src/typed_input.rs": "fn supply_inputs() { plan_input_value(plan, &input.ty, raw) }",
    "runtime/tests/plan.rs":
        'fn plan() { json!({"schemaVersion":2,"entrypoint":"a","circuit":{"sharedBindings":[]},"operations":[]}) }',
    "proofs/Strings.lean": (
        "-- SPDX-License-Identifier: MIT\nimport Lean\n/-! Module. -/\n"
        '/-- Public. A sorry for `partial def`. -/\ndef a := "-- no /- no \\" -- no"\n'
        'def b := r#"-- "no" \\"# ++ "/-"\ndef c := \'"\'\ndef «d--e» := \'-\'\n'
        "theorem f' : a = a := by simp [admit, g]\ndef h := !admit\n"
        "def i := f'\"' -- no\"\n#print axioms f'\n"
    ),
    "proofs/Guard.lean": "/-- error: this is not yet supported -/\n#guard_msgs in\ndef a := 1\n",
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
        'scale-value = { version = "0.18", default-features = false }\n'
    ),
    "scripts/features.sh": (
        '#!/bin/sh\ncargo build --features localnet,a\ncargo build --features "$features"\n'
        "features=localnet\necho $features\ncargo build --package other --features binary\n"
    ),
    "scripts/release/build.sh": (
        "#!/bin/sh\nA=0 cargo +1.100.0 build\nls ~/.cargo/registry\n./scripts/cargo-target.sh build\n"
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
OTHER_RULES = {
    *("internal-reach", "stale-internal-user", "oversized-file"),
    "relabelled-record", "unrun-test", "unrun-test-file", "unpublished-version",
}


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

    def test_public_core_docs(self):
        delta = """+++ b/Noctium/A.lean
@@ -1,0 +2,2 @@
+/-- Return zero. -/
+def answer := 0
+++ b/runtime/src/a.rs
@@ -4 +4,2 @@
-pub fn a() {}
+/// Return zero.
+pub fn a() -> u8 { 0 }
"""
        allowed = {("Noctium/A.lean", 2)}
        self.assertEqual(list(CHECK["new_docs"](delta, allowed)), [("runtime/src/a.rs", 4)])

    def test_only_unrestricted_pub_exempts_rust_docs(self):
        for visibility in ("", "pub(super)", "pub(crate)", "pub(self)", "pub(in crate::a)", "pub"):
            for item in ("fn a() {}", "struct A;", "const A: u8 = 0;"):
                with self.subTest(visibility=visibility, item=item):
                    source = f"/// A.\n#[inline]\n{visibility} {item}\n"
                    expected = {} if visibility == "pub" else {"a.rs": {"private-doc": 1}}
                    self.assertEqual(example_hits({"a.rs": source}), expected)

    def test_docs_in_restricted_traits_and_enums(self):
        for visibility in ("", "pub(super)", "pub(crate)", "pub"):
            source = f"{visibility} trait T {{\n/// A.\nfn a();\n}}\n{visibility} enum E {{\n/// B.\nB,\n}}"
            expected = {} if visibility == "pub" else {"a.rs": {"private-doc": 2}}
            self.assertEqual(example_hits({"a.rs": source}), expected)

    def test_listed_move_spends_its_removal_before_copies(self):
        for first, second in (("b", "c"), ("c", "b")):
            diff = "--- a/a\n+++ /dev/null\n@@ -1 +0,0 @@\n-/// A.\n"
            for name in (first, second):
                diff += f"diff --git a/{name} b/{name}\n+++ b/{name}\n@@ -0,0 +1 @@\n+/// A.\n"
            self.assertEqual(list(CHECK["new_docs"](diff, {("b", 1)})), [("c", 1)])

    def test_public_members_of_restricted_types(self):
        for visibility in ("pub(crate)", "pub(super)", "pub"):
            source = f"{visibility} struct A {{\n/// Field.\npub x: u8,\n}}\n"
            source += "impl A {\n/// Method.\npub fn f() {}\n}\n"
            source = "impl A {\n/// Earlier.\npub fn h() {}\n}\n" + source
            source += "pub struct B;\nimpl B {\n/// Public.\npub fn g() {}\n}\n"
            expected = {} if visibility == "pub" else {"a.rs": {"private-doc": 3}}
            with self.subTest(visibility=visibility):
                self.assertEqual(example_hits({"a.rs": source}), expected)

    def test_doc_moves_in_git(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()

            def write(name, text):
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text(text)

            def git(*args):
                subprocess.run(["git", *args], cwd=root, check=True, capture_output=True)

            write(CHECK["KNOWN"], "{}")
            write(CHECK["CHECK"], "")
            write(CHECK["LIST"], "Noctium/A.lean#a\n")
            write("Noctium/A.lean", "/-- A. -/\ndef a := 1\n")
            blocks = {"runtime/src/b.rs": "/**\nold\n*/\npub fn b() {}\n",
                      "Noctium/B.lean": "/--\nold\n-/\ndef b := 2\n"}
            for name, block in blocks.items():
                write(name, block)
            write("runtime/src/old name.rs", "/// Space.\npub fn f() {}\n")
            git("init", "-b", "main")
            git("add", ".")
            git("-c", "user.name=test", "-c", "user.email=test@example.com", "commit", "-m", "base")
            git("mv", "runtime/src/old name.rs", "runtime/src/new name.rs")
            with self.subTest(case="spaces"):
                self.assertEqual(CHECK["raised"](root, "main"), [])
            git("mv", "runtime/src/new name.rs", "runtime/src/old name.rs")
            for name, block in blocks.items():
                target = name.replace(".", "2.")
                git("mv", name, target)
                for body in ("old", "new", "old\nextra", ""):
                    with self.subTest(name=name, body=body):
                        write(target, block.replace("old", body))
                        expected = [] if body == "old" else [f"{target}:1: unlisted core documentation"]
                        self.assertEqual(CHECK["raised"](root, "main"), expected)
                write(target, block)
            write("runtime/src/café.rs", "++ b/other.rs\n/// New.\npub fn c() {}\n")
            git("add", ".")
            for prefix in ("false", "true"):
                git("config", "diff.noprefix", prefix)
                with self.subTest(prefix=prefix):
                    self.assertEqual(CHECK["raised"](root, "main"),
                                     ["runtime/src/café.rs:2: unlisted core documentation"])

    def test_moved_docs(self):
        for doc in ("/// A.", "/** A. */", "/-- A. -/"):
            for removed, added, dest, generated, expected in (
                ([], [doc], "b", None, [1]),
                ([doc], [doc], "b", None, []),
                ([doc], ["  " + doc], "b", None, []),
                ([doc], [doc + "x"], "b", None, [1]),
                ([doc], [doc, doc], "b", None, [2]),
                ([doc, doc], [doc, doc], "b", None, []),
                ([doc], [doc], "a", None, [1]),
                ([doc], [doc], "b", "a", [1]),
                ([doc], [doc], "b", "b", [1]),
            ):
                deletion = ["diff --git a/a b/a", "--- a/a", "+++ /dev/null", "@@ -1 +0,0 @@"]
                addition = ["diff --git a/b b/b", "--- /dev/null", "+++ b/" + dest, "@@ -0,0 +1 @@"]
                deletion += ["-" + line for line in removed]
                addition += ["+" + line for line in added]
                for rows in (deletion + addition, addition + deletion):
                    with self.subTest(rows=rows, generated=generated):
                        hits = CHECK["new_docs"]("\n".join(rows), set(), lambda path, old: path == generated)
                        self.assertEqual(list(hits), [(dest, line) for line in expected])

    def test_restricted_docs_at_the_merge_base_and_generated_moves(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()

            def write(path, text):
                (root / path).parent.mkdir(parents=True, exist_ok=True)
                (root / path).write_text(text)

            def git(*args):
                subprocess.run(["git", *args], cwd=root, check=True, capture_output=True)

            source = "runtime/src/a.rs"
            target = "runtime/src/b.rs"
            doc = "/// A.\npub(crate) fn a() {}\n"
            marker = "// Generated by Noctium\n"
            write(CHECK["KNOWN"], "{}")
            write(CHECK["CHECK"], '"private-doc": "private"')
            write(CHECK["LIST"], "Noctium/A.lean#a\n")
            write("Noctium/A.lean", "/-- A. -/\ndef a := 1\n")
            write("scripts/code_rules/rules/docs.yml", "has: {kind: visibility_modifier}")
            write(source, doc)
            git("init", "-b", "main")
            git("add", ".")
            git("-c", "user.name=test", "-c", "user.email=test@example.com", "commit", "-m", "base")
            git("mv", source, target)
            write(CHECK["KNOWN"], json.dumps({target: {"private-doc": 1}}))
            self.assertEqual(CHECK["raised"](root, "main"), [])
            write(target, marker + doc)
            self.assertEqual(CHECK["raised"](root, "main"), [f"{target}:2: unlisted core documentation"])
            write(target, doc + doc)
            write(CHECK["KNOWN"], json.dumps({target: {"private-doc": 2}}))
            self.assertEqual(CHECK["raised"](root, "main"), [
                f"{target}:3: unlisted core documentation",
                f'{CHECK["KNOWN"]}: private-doc 2, 1 at the merge base. The list may only shrink.',
            ])

    def test_core_promises(self):
        listing = "docs/review/core-promises.txt"
        lean = "Noctium/Core.lean"
        rust = "runtime/src/example.rs"
        sources = {
            listing: f"{lean}#answer\n{rust}#answer\n",
            lean: "/-- Return zero. -/\nprivate def answer := 0\n",
            rust: "/// Return zero.\nfn answer() -> u8 { 0 }\n",
        }
        self.assertEqual(example_hits(sources), {})
        scoped = sources[rust].replace("fn answer", "pub(super) fn answer")
        self.assertEqual(example_hits({**sources, rust: scoped}), {})
        for path, extra in [(lean, "/-- Return one. -/\nprivate def other := 1\n"),
                            (rust, "/// Return one.\nfn other() -> u8 { 1 }\n")]:
            self.assertEqual(example_hits({**sources, path: sources[path] + extra}),
                             {path: {"private-doc": 1}})
        missing = "missing one-line promise"
        declaration = "expected one declaration"
        for path, bad, reason in [
            (listing, sources[listing] * 2, "empty or repeated core promise entries"),
            (lean, sources[lean] * 2, declaration),
            (rust, sources[rust] + scoped, declaration),
            (rust, scoped.replace("zero.", "zero"), missing),
            (rust, "/// Another promise.\n" + sources[rust], missing),
            (lean, sources[lean].replace("zero.", "zero. TODO."), missing),
            (rust, sources[rust].replace("answer", "other"), declaration),
            (lean, sources[lean].replace("-/", "-/\n"), missing),
        ]:
            with self.subTest(path=path, bad=bad), self.assertRaisesRegex(TOOLS.ToolError, reason):
                example_hits({**sources, path: bad})

    def test_bad_examples_are_refused(self):
        found = example_hits({name: text for name, (text, _) in REFUSED.items()})
        for name, (_, expected) in REFUSED.items():
            with self.subTest(name):
                self.assertEqual(found.get(name, {}), expected)

    def test_good_examples_are_accepted(self):
        self.assertEqual(example_hits(ACCEPTED), {})

    def test_runtime_dependency_cycles(self):
        from code_rules.runtime_dependencies import cyclic_edges, dependencies, production

        retained = {
            "abi_guard": "native_ffi",
            "artifacts": "compiler_record proof",
            "assembly": "artifacts chain_parameters compiler_record unshielded_caller",
            "chain_parameters": "proof",
            "client": "assembly chain_parameters funding localnet native_ffi proof",
            "compiler_record": "artifacts",
            "composition_wire": "assembly",
            "control_ffi": "abi_guard native_ffi",
            "funding": "client proof unshielded_caller unshielded_mint",
            "localnet": "client funding localnet::shielded_call proof unshielded_caller unshielded_mint witness_execution",
            "localnet::journal": "client",
            "localnet::shielded_call": "client funding localnet proof",
            "native_client": "artifacts assembly client funding proof",
            "native_ffi": "abi_guard artifacts assembly chain_parameters client composition_wire control_ffi localnet::journal native_client proof witness_execution",
            "proof": "artifacts assembly client funding localnet native_ffi unshielded_caller",
            "unshielded_caller": "client proof",
            "unshielded_mint": "proof",
            "witness_execution": "artifacts assembly chain_parameters client funding native_client proof",
        }
        allowed = {(source, target) for source, targets in retained.items()
                   for target in targets.split()}
        graph = dependencies(production(ROOT / "runtime/src"))
        self.assertEqual(cyclic_edges(graph) - allowed, set())

    def test_missing_module_path_is_an_error(self):
        with self.assertRaisesRegex(TOOLS.ToolError, "missing.rs"):
            example_hits({"loader.rs": '#[path = "missing.rs"]\nmod helper;'})

    def test_every_rule_has_a_bad_example(self):
        shown = {rule for _, expected in REFUSED.values() for rule in expected}
        self.assertEqual(shown | OTHER_RULES | {*CHECK["COUPLING"]}, set(CHECK["RULES"]))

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

    def test_positions_belong_in_diagnostics_and_out_of_binders(self):
        path = "Noctium/Frontend/Core.lean"
        bad, _ = REFUSED[path]
        self.assertEqual([hit.rule for hit in LEAN.lean_hits(path, bad)], ["positioned-name"])
        good = 'def pos := fileMap.toPosition (stx.getPos?.getD 0)\ndef name := s!"${stem}_{index}"'
        self.assertEqual(list(LEAN.lean_hits(path, good)), [])

    def test_a_listed_function_names_every_form(self):
        path, before = "Noctium/IR.lean", "def other := match a with\n  | _ => none\n"
        named = before + "def Effect.writeTarget : Effect → Option String\n  | .write a | .put a => some a\n"
        good = named + "  | .read _ | .size (_ :: _) => none\n\n" + before.replace("other", "last")

        def texts(code):
            code = LEAN.blanked(code, list(LEAN.spans(code)))
            return [(hit.rule, hit.line, hit.text) for hit in LEAN.catch_all_hits(path, code)]

        self.assertEqual(texts(good), [])
        for pattern in (
            "_", "other", "(_)", "effect@_", ".read _ | _", "_other", "other'", "Other", "élse",
            "(_ : Effect)", "(_other : Effect)", "_ : Effect", "effect@(_)", "effect@same:_", "«else»",
        ):
            with self.subTest(pattern):
                hits = texts(named + f"  | {pattern} => none\n")
                self.assertEqual([(rule, line) for rule, line, _ in hits], [("silent-default", 5)])
        self.assertEqual(
            texts(before), [("silent-default", 1, "no definition of Effect.writeTarget")]
        )
        self.assertEqual(texts(named.replace("writeTarget", "writeTargets"))[0][1], 1)

    def test_a_returning_catch_all_fails_in_each_listed_function(self):
        for path, names in LEAN.COMPLETE_MATCHES.items():
            text = (ROOT / path).read_text()
            self.assertEqual(list(LEAN.catch_all_hits(path, text)), [])
            for name in names:
                with self.subTest(name), tempfile.TemporaryDirectory() as directory:
                    start = text.index(f"def {name}")
                    end = text.index("\n\n", start)
                    last = text.rindex("\n", 0, end)
                    broken = text[:last] + "\n    | _ => default" + text[last:]
                    target = Path(directory, path)
                    target.parent.mkdir(parents=True)
                    target.write_text(broken)
                    found = [hit for hit in LEAN.file_hits((Path(directory), path))
                             if hit.rule == "silent-default"]
                    self.assertEqual([hit.text for hit in found], [f"{name}: | _"])

    def test_partial_call_reset(self):
        fields = ["unshieldedInputs", "unshieldedOutputs", "unshieldedSpendClaims",
                  "shieldedClaims", "shieldedMints", "unshieldedMints"]

        def rules(code):
            return [hit.rule for hit in LEAN.lean_hits("proofs/Call.lean", code)]

        for separator in (", ", "\n  "):
            for size in range(3, 7):
                body = separator.join(name + " := []" for name in fields[:size])
                self.assertEqual(rules("{state with " + body + "}"),
                                 ["partial-call-reset"] if size < 6 else [])
        self.assertEqual(rules("state.resetCallEffects"), [])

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
        files = {f"a{end}": COMMENTS.get(end.removesuffix(".in"), "// why\n") for end in SOURCES.CODE}
        self.assertEqual(example_hits(files), {name: {"comment": 1} for name in sorted(files)})

    def test_a_file_that_is_no_utf_8_text_is_named(self):
        for end in (*SOURCES.CODE, *SOURCES.DATA):
            with self.subTest(end):
                found = self.refusal(f"a{end}", b"// why\n// \xff\n")
                self.assertEqual(found, f"a{end}: no UTF-8 text at byte 10")

    def test_release_inputs_are_read_as_text(self):
        for name in ("scripts/release/macos-target", "runtime/Cargo.lock"):
            (self.root / name).parent.mkdir(parents=True)
            self.assertIn("no UTF-8 text", self.refusal(name, b"\xff"))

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
            root = Path(directory)
            scripts = root / "scripts"
            scripts.mkdir()
            (scripts / "check-midnight-versions.py").write_text(versions)
            (scripts / "list-unrun-tests.py").write_text(unrun)
            (scripts / "check-runtime-suites.py").write_text(suites)
            manifest_path = ROOT / "scripts/code_rules/paused-workflow-gaps.json"
            manifest = json.loads(manifest_path.read_bytes())
            for name in [*manifest["files"], *(row["path"] for row in manifest["rustTests"])]:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.touch()
            destination = root / "scripts/code_rules/paused-workflow-gaps.json"
            destination.parent.mkdir(parents=True)
            destination.write_bytes(manifest_path.read_bytes())
            return [(hit.rule, hit.path) for hit in TOOLS.project_hits(root)]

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

    def test_coin_color_needs_a_fresh_call(self):
        coin = {"nonce": "1f" * 32, "color": "a9" * 32, "value": "5"}
        finality = {"blockHash": "aa" * 32, "transactionId": "bb" * 32}
        call = {"list": {"before": [coin]}, "finality": finality}
        changed = {**coin, "color": "96" * 32}
        recolored = {**call, "list": {"before": [changed]}}
        fresh = {**recolored, "finality": {"blockHash": "cc" * 32, "transactionId": "dd" * 32}}
        self.assertEqual(RUNS.relabelled([call], [fresh]), [])
        self.assertFalse(RUNS.has_mark(coin))
        for nonce in (coin["nonce"], "2f" * 32):
            edited = {**call, "list": {"before": [{**changed, "nonce": nonce}]}}
            self.assertIn("[].list.before[].color", RUNS.relabelled([call], [edited]))

    def test_nonce_outside_a_coin_marks_a_run(self):
        for other in ({}, {"color": "a9" * 32}, {"value": "5"}):
            record = {**other, "nonce": "1f" * 32, "command": "a"}
            self.assertTrue(RUNS.has_mark(record))
            self.assertEqual(RUNS.relabelled(record, {**record, "command": "b"}), ["command"])
            renewed = {**record, "command": "b", "nonce": "2f" * 32}
            self.assertEqual(RUNS.relabelled(record, renewed), [])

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
                     ("sdk-supplement", "confidential-token-mint-case", "sdk-initializer-deployment", "third")]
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
                    for path in paths[:-1]}
            table.write_text(json.dumps(rows))

            def hits():
                return [hit.path for hit in RUNS.relabelled_hits(root, "main")]

            for path in paths[:-1]:
                (root / path).write_bytes(new)
            self.assertEqual(hits(), [])
            table.write_text(json.dumps({k: v for k, v in rows.items() if k != paths[2]}))
            self.assertEqual(hits(), [paths[2]])
            table.write_text(json.dumps(rows))
            for path in paths[:-1]:
                (root / path).write_bytes(new + b" ")
                self.assertEqual(hits(), [path])
                (root / path).write_bytes(new)
            (root / paths[-1]).write_bytes(new)
            self.assertEqual(hits(), [paths[-1]])
            table.write_text(json.dumps({**rows, paths[-1]: rows[paths[2]]}))
            self.assertEqual(hits(), [paths[-1]])
            table.write_text(json.dumps(rows))
            (root / paths[-1]).write_bytes(old)
            for path in paths[:-1]:
                (root / path).write_bytes(old + b" ")
                git("commit", "-m", "changed base", "--", path)
                (root / path).write_bytes(new)
                self.assertEqual(hits(), [path])
                (root / path).write_bytes(old)
                git("commit", "-m", "restore base", "--", path)
                (root / path).write_bytes(new)

            git("commit", "-am", "reviewed files now on main")
            with contextlib.redirect_stdout(io.StringIO()) as messages:
                self.assertEqual(hits(), [])
            self.assertEqual(messages.getvalue().count("no longer needed"), 3)
            for path in paths[:-1]:
                (root / path).write_bytes(old)
                with contextlib.redirect_stdout(io.StringIO()):
                    self.assertEqual(hits(), [path])
                (root / path).write_bytes(new)

    def test_replacing_a_named_case_needs_a_run_outside_the_cases(self):
        passed = {"name": "a", "seconds": 1, "result": "passed"}
        failed = {"name": "b", "seconds": 2, "result": "failed"}
        for replacement in (passed, {**passed, "name": "c", "seconds": 3}):
            self.assertEqual(RUNS.relabelled({"cases": [passed, failed]},
                                             {"cases": [passed, replacement]}), ["cases[] is gone"])
        old = {"cases": {"a": passed, "b": failed}}
        for cases in ({"a": {**passed, "seconds": 3}}, {"a": passed, "c": {**failed, "seconds": 3}}):
            self.assertEqual(RUNS.relabelled(old, {"cases": cases}), ["cases.b is gone"])
            self.assertEqual(RUNS.relabelled(old, {"cases": cases, "recordedOn": "2026-12-25"}), [])
        self.assertEqual(RUNS.relabelled([passed, failed], [failed, {**passed, "seconds": 3}]), [])

    def test_each_native_row_needs_its_own_current_result(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            folder = root / "docs/compatibility"
            folder.mkdir(parents=True)
            def git(*args):
                return subprocess.check_output(["git", "-c", "user.name=Test", "-c",
                                                "user.email=test@example.org", *args],
                                               cwd=root, text=True).strip()

            git("init", "-q")
            record = "docs/compatibility/native-values.json"
            digest = hashlib.sha256(b"input").hexdigest()
            (root / "input").write_bytes(b"input")
            result = {"revision": "1" * 40, "files": {"input": digest}, "testFiles": {"input": digest},
                      "positive": "yes", "negative": "no", "record": record}
            row = {"id": "A", "success": "old", "status": "needs evidence", "result": result}
            seen = {"checks": ["check"], "positive": "yes", "negative": "no", "passed": False}
            commands = {"A": "run"}
            planned = {}

            def write():
                (folder / "native-220.json").write_text(json.dumps({"rows": [row]}))
                (folder / "native-220-recipes.json").write_text(json.dumps({"commands": commands, "replayChecks": planned}))
                (root / record).write_text(json.dumps({"revision": revision, "observations": {"A": seen}}))

            revision = result["revision"]
            write()
            git("add", ".")
            git("commit", "-qm", "base")
            base = git("rev-parse", "HEAD")
            row["success"] = "current"
            planned["A"] = ["replacement"]
            write()
            git("commit", "-qam", "review")
            revision = git("rev-parse", "HEAD")
            result["revision"] = revision
            row["status"], seen["passed"] = "accepted", True
            seen["checks"] = ["replacement"]
            write()
            def hits():
                return [hit.text for hit in RUNS.relabelled_hits(root, base) if hit.text.startswith("A:")]

            self.assertEqual(hits(), [])
            (root / record).unlink()
            missing = [(hit.path, hit.text) for hit in RUNS.relabelled_hits(root, base)]
            self.assertIn((record, f"still named by {RUNS.TABLE} A"), missing)
            self.assertIn((record, "required by the native row check"), missing)
            write()
            result["testFiles"]["absent"] = None
            write()
            self.assertEqual(hits(), [])
            (root / "absent").write_text("now present")
            self.assertTrue(hits())
            (root / "absent").unlink()
            for target, field, wrong in (
                (row, "success", "later"), (commands, "A", "other"), (seen, "positive", "later"),
                (seen, "checks", ["different"]), (result, "files", {"input": "0"}),
                (result, "testFiles", {"input": "0"}), (result, "testFiles", {"../outside": False}),
                (row, "result", None),
                (result, "revision", "1" * 40), (seen, "passed", False),
                (result, "negative", "changed"), (result, "revision", base),
            ):
                with self.subTest(field=field):
                    saved, target[field] = target[field], wrong
                    write()
                    self.assertTrue(hits())
                    target[field] = saved
            write()
            self.assertEqual(hits(), [])

    def test_deleted_record_names_each_remaining_owner(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)

            def git(*args):
                subprocess.run(["git", "-c", "user.name=a", "-c", "user.email=a@example.invalid",
                                *args], cwd=root, check=True, capture_output=True)

            git("init", "-b", "main")
            record = "docs/development/run.json"
            owners = {
                "docs/guide.md": "[result](development/run.json#proof)",
                "README.md": f"[result](/{record})",
                "docs/compatibility/rows.json": json.dumps({"rows": [{"id": "A", "evidence": [record]}]}),
                "tests/check.py": f'RECORD = "{record}"',
                "scripts/evidence-graph.json": json.dumps({"R8": {"outputs": [record]}}),
            }
            for name, content in {**owners, record: json.dumps(RECORD),
                                  "docs/development/unused.json": "{}",
                                  "docs/other.md": "[other](other/run.json) run.json.bak"}.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(content)
            git("add", ".")
            git("commit", "-m", "base")
            git("mv", record, "docs/development/moved.json")
            (root / "docs/development/unused.json").unlink()

            def findings():
                return [(hit.path, hit.text) for hit in RUNS.relabelled_hits(root, "main")]

            owners["sdk/typescript/test/receipt.ts"] = 'const file = "run.json"'
            extra = root / "sdk/typescript/test/receipt.ts"
            extra.parent.mkdir(parents=True)
            extra.write_text(owners["sdk/typescript/test/receipt.ts"])
            for operation in ("rename", "delete"):
                with self.subTest(operation=operation):
                    found = findings()
                    self.assertEqual(len(found), len(owners))
                    self.assertIn((record, "still named by docs/compatibility/rows.json A"), found)
                    self.assertIn((record, "still named by scripts/evidence-graph.json R8"), found)
                    for owner in owners:
                        self.assertTrue(any(path == record and owner in text for path, text in found))
                git("rm", "-f", "--ignore-unmatch", "docs/development/moved.json")
            for owner in owners:
                (root / owner).write_text(owners[owner].replace("run.json", "next.json"))
            self.assertEqual(findings(), [])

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


class NativeWithdrawals(unittest.TestCase):
    def test_previous_withdrawals_survive_exactly_in_rows_or_resolved(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            path = root / WITHDRAWALS.MANIFEST
            path.parent.mkdir(parents=True)
            table = root / RUNS.TABLE
            table.parent.mkdir(parents=True)
            table.write_text('{"rows":[]}')
            manifest = WITHDRAWALS.load(ROOT)
            entry = next(iter(manifest["rows"].values()))
            manifest.update(rows={"A": entry}, resolved={"B": entry}, corrections={}, domainWithdrawals={})
            path.write_text(json.dumps(manifest))
            for args in (["init", "-b", "main"], ["add", "."], ["commit", "-m", "base"]):
                subprocess.run(["git", "-c", "user.name=a", "-c", "user.email=a@example.invalid",
                                *args], cwd=root, check=True, capture_output=True)

            def findings():
                return [hit.text for hit in RUNS.relabelled_hits(root, "main")
                        if hit.path == WITHDRAWALS.MANIFEST]

            base = subprocess.check_output(["git", "rev-parse", "main"], cwd=root, text=True).strip()
            manifest["acceptedBaseRevisions"] = sorted([*manifest["acceptedBaseRevisions"], base])
            manifest["resolved"]["A"] = manifest["rows"].pop("A")
            path.write_text(json.dumps(manifest))
            self.assertEqual(list(RUNS.relabelled_hits(root, "main")), [])
            for key in ("A", "B"):
                for replacement in (None, dict(entry, baseResultSha256="0" * 64),
                                    dict(entry, baseSubjectSha256="1" * 64)):
                    with self.subTest(key=key, replacement=replacement):
                        current = manifest["resolved"].copy()
                        if replacement is None:
                            del current[key]
                        else:
                            current[key] = replacement
                        path.write_text(json.dumps(dict(manifest, resolved=current)))
                        self.assertEqual(findings(), [f"{key}: missing or changed withdrawal"])
            path.unlink()
            self.assertEqual(findings(), ["A: missing or changed withdrawal", "B: missing or changed withdrawal"])

    def test_domain_and_correction_keys_cannot_disappear(self):
        previous = WITHDRAWALS.load(ROOT)
        for section in ("corrections", "domainWithdrawals"):
            entries = previous[section].copy()
            key, _ = entries.popitem()
            current = {**previous, section: entries}
            self.assertEqual(list(WITHDRAWALS.history_problems(previous, current)),
                             [f"{key}: missing {section} entry"])

    def test_only_the_exact_open_correction_keeps_its_old_result(self):
        old = {"id": "A", "status": "accepted", "success": "old", "result": {"revision": "old"}}
        row = {**old, "status": "needs evidence", "success": "new"}
        observed = {"passed": True, "positive": "old"}
        seen = {"passed": False, "positive": "new"}
        recipes = {"commands": {"A": "run"}}
        digest = WITHDRAWALS.text_digest
        item = {"baseSha256": digest(old, observed, recipes), "correctedSha256": digest(row, seen, recipes)}
        manifest = {"baseRevision": "base", "corrections": {"A": item}}

        def matches(before=old, after=row, observation=seen, commands=recipes):
            return WITHDRAWALS.correction_matches(manifest, "base", before, observed, recipes,
                                                  after, observation, commands)

        self.assertTrue(matches())
        self.assertFalse(matches(before={**old, "success": "other"}))
        self.assertFalse(matches(before={k: v for k, v in old.items() if k != "result"}))
        self.assertFalse(matches(after={**row, "success": "other"}))
        self.assertFalse(matches(after={**row, "result": {"revision": "new"}}))
        self.assertFalse(matches(after={**row, "status": "accepted"}))
        self.assertFalse(matches(observation={**seen, "positive": "other"}))
        self.assertFalse(matches(observation={**seen, "passed": True}))
        self.assertFalse(matches(commands={"commands": {"A": "other"}}))
        self.assertFalse(matches(commands={**recipes, "replayChecks": {"A": ["other"]}}))

    def test_map_correction_requires_both_domain_pins(self):
        key = "C-ADT-MAP-INSERTCOIN"
        old = {"id": key, "status": "needs evidence", "domain": "old", "result": {"revision": "old"}}
        row = {**old, "domain": "current"}
        seen = {"passed": False}
        recipes = {"commands": {key: "run"}}
        digest = WITHDRAWALS.text_digest
        item = {"baseSha256": digest(old, seen, recipes), "correctedSha256": digest(row, seen, recipes)}
        pins = {"unverifiedRowSha256": WITHDRAWALS.result_digest(old),
                "correctedRowSha256": WITHDRAWALS.result_digest(row)}
        manifest = {"baseRevision": "base", "corrections": {key: item}, "domainWithdrawals": {key: pins}}

        def matches():
            return WITHDRAWALS.correction_matches(manifest, "base", old, seen, recipes, row, seen, recipes)

        self.assertTrue(matches())
        for field in pins:
            original = pins[field]
            pins[field] = "0" * 64
            self.assertFalse(matches())
            pins[field] = original

    def test_an_open_domain_only_changes_the_named_check(self):
        row = {"id": "C-ADT-MAP-INSERTCOIN", "status": "needs evidence", "domain": "old"}
        manifest = {"domainWithdrawals": {row["id"]: {"publishedRowSha256": WITHDRAWALS.result_digest(row)}}}
        def allowed(command):
            return WITHDRAWALS.domain_withdrawal(
                manifest, WITHDRAWALS.HOST_BASE, row, row,
                "test a_contract_with_an_opaque_byte_key_is_not_deployed", command)
        self.assertTrue(allowed("test binary_keys_use_the_exact_compact_atom"))
        self.assertFalse(allowed("test binary_keys_use_the_exact_compact_atom extra"))

    def test_withdrawal_list_names_the_exact_base_and_rows(self):
        manifest = WITHDRAWALS.load(ROOT)
        self.assertEqual(manifest["baseRevision"], "e0b05ec3f14a6146d2fbb1123acf2f2bcc82ec7b")
        self.assertEqual(manifest["acceptedBaseRevisions"],
                         ["b71952b888f4c54958cf90e662497869383a73ec",
                          "f06ae8c13d3495653ae08eeed4f8b4d13ddc1628"])
        original = manifest["rows"] | manifest.get("resolved", {})
        e0_rows = {key: row for key, row in original.items() if "baseRevision" not in row}
        b719_rows = {key: row for key, row in original.items() if "baseRevision" in row}
        self.assertEqual(len(e0_rows), 173)
        self.assertEqual({row["baseStatus"] for row in e0_rows.values()}, {"accepted"})
        self.assertEqual({row["withdrawnStatus"] for row in e0_rows.values()},
                         {"needs evidence"})
        self.assertEqual(set(b719_rows), {
            "C-ARTIFACT-HOST", "C-STDLIB-CONTRACTADDRESS", "C-STDLIB-PUBLICADDRESS",
            "C-STDLIB-SHIELDEDBURNADDRESS", "C-STDLIB-USERADDRESS",
        })
        self.assertEqual({row["baseRevision"] for row in b719_rows.values()},
                         {"b71952b888f4c54958cf90e662497869383a73ec"})
        self.assertEqual(
            {(row["baseStatus"], row["withdrawnStatus"]) for row in b719_rows.values()},
            {("accepted", "needs evidence"), ("needs evidence", "paused")},
        )

    def test_exact_historical_credit_losses_match_approved_bases(self):
        manifest = WITHDRAWALS.load(ROOT)
        current_rows = json.loads((ROOT / "docs/compatibility/native-220.json").read_bytes())["rows"]
        current_rows = {row["id"]: row for row in current_rows}
        for revision in (manifest["baseRevision"], *manifest["acceptedBaseRevisions"]):
            baseline = dict(current_rows)
            for key, entry in manifest["rows"].items():
                if revision != WITHDRAWALS.MERGED_BASE and entry.get("baseRevision", revision) == revision:
                    baseline[key] = {**current_rows[key], "status": entry["baseStatus"]}
            self.assertEqual(WITHDRAWALS.problems(revision, baseline, current_rows, manifest), [])

    def test_quick_checkout_includes_native_run_ancestors(self):
        workflow = (ROOT / ".github/workflows/ci.yml").read_text()
        checkout = workflow.split("  quick:\n", 1)[1].split("      - name:", 1)[0]
        self.assertIn("          fetch-depth: 0\n", checkout)

    def test_quick_rehearsal_uses_the_merged_base(self):
        quick = runpy.run_path(str(ROOT / "scripts/rehearse-quick.py"))
        self.assertEqual(quick["BASE"], WITHDRAWALS.MERGED_BASE)

    def test_merged_base_requires_a_new_withdrawal(self):
        manifest = WITHDRAWALS.load(ROOT)
        base = "f06ae8c13d3495653ae08eeed4f8b4d13ddc1628"
        manifest["rows"] = {}
        old = {"status": "accepted", "result": {"revision": "old"}}
        for current in ({}, {"A": {**old, "status": "needs evidence"}},
                        {"A": {"status": "needs evidence", "result": {"revision": "new"}}}):
            self.assertIn("A: credit loss has no withdrawal entry",
                          WITHDRAWALS.problems(base, {"A": old}, current, manifest))
        self.assertTrue(WITHDRAWALS.problems("f" * 40, {}, {}, manifest))

    def test_merged_correction_pins_the_previous_open_text(self):
        base = WITHDRAWALS.MERGED_BASE
        old = {"id": "A", "status": "needs evidence", "success": "before", "result": {"revision": "old"}}
        row = {**old, "success": "after"}
        seen, recipes = {"passed": False}, {"commands": {}}
        item = {"mergedSha256": WITHDRAWALS.text_digest(old, seen, recipes),
                "correctedSha256": WITHDRAWALS.text_digest(row, seen, recipes)}
        manifest = {"baseRevision": "original", "acceptedBaseRevisions": [base], "corrections": {"A": item}}
        matches = WITHDRAWALS.correction_matches
        self.assertTrue(matches(manifest, base, old, seen, recipes, row, seen, recipes))
        self.assertFalse(matches(manifest, base, row, seen, recipes, row, seen, recipes))
        self.assertFalse(matches(manifest, base, old, seen, recipes, row, {**seen, "passed": True}, recipes))

    def test_merged_replay_does_not_repeat_a_stale_reason(self):
        manifest = WITHDRAWALS.load(ROOT)
        rows = {key: {"needs": [REPLAY_WITHDRAWALS.STALE_REASON]} for key in manifest["rows"]}
        mask = REPLAY_WITHDRAWALS.mask_approved_replay_withdrawals
        self.assertEqual(mask(WITHDRAWALS.MERGED_BASE, rows, rows, manifest), (rows, []))

    def test_host_split_preserves_the_old_result_and_replay(self):
        base = WITHDRAWALS.HOST_BASE
        rows = json.loads((ROOT / "docs/compatibility/native-220.json").read_bytes())["rows"]
        report = json.loads((ROOT / "docs/compatibility/native-220-replay.json").read_bytes())
        replay = report["rows"]
        previous = "4cac5a9a2ce1a6e9a1902846b63cc2e3f0c5e5ee"
        reviewed = REPLAY_WITHDRAWALS.reviewed_replays(rows, report["revision"], previous)
        still_open = REPLAY_WITHDRAWALS.open_replays(rows, report, previous)
        old = {}
        for row in rows:
            key = row["id"]
            if key not in WITHDRAWALS.HOST_SPLITS:
                continue
            if key in reviewed:
                self.assertNotIn("blockedBy", replay[key])
                self.assertNotIn("awaitsReader", replay[key])
                if key != "C-STDLIB-SHIELDEDBURNADDRESS":
                    self.assertIn("history", replay[key])
                old[key] = replay[key].get("history", {})
                continue
            paused = row.get("pausedHosts", {})
            files = {**row["result"]["files"], **paused.get("files", {})}
            previous = {**row, "result": {**row["result"], "files": files},
                        "evidence": row["evidence"] + paused.get("evidence", [])}
            self.assertTrue(WITHDRAWALS.host_split(base, previous, row))
            self.assertFalse(WITHDRAWALS.host_split(base, previous, {**row, "domain": "changed"}))
            self.assertFalse(WITHDRAWALS.host_split(base, {**previous, "result": {}}, row))
            old[key] = replay[key].get("history", {k: v for k, v in replay[key].items() if k != "blockedBy"})
        self.assertEqual(len(old), 8)
        manifest = {"baseRevision": base, "acceptedBaseRevisions": [], "rows": {}}
        mask = REPLAY_WITHDRAWALS.mask_approved_replay_withdrawals
        self.assertEqual(mask(base, old, replay, manifest, reviewed, still_open)[1], [])
        for key in old.keys() - (reviewed & {"C-STDLIB-SHIELDEDBURNADDRESS"}):
            edited = {**replay, key: {**replay[key], "history": {"steps": -1}}}
            self.assertEqual(len(mask(base, old, edited, manifest, reviewed, still_open)[1]), 1)

    def test_an_open_row_may_only_lose_its_pass_and_move_to_the_repeated_coin_record(self):
        folder, record = "docs/compatibility", "docs/compatibility/native-values.json"
        published, repeated = WITHDRAWALS.PUBLISHED_COINS, WITHDRAWALS.REPEATED_COINS
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / folder).mkdir(parents=True)

            def git(*words):
                command = ["git", "-c", "user.name=a", "-c", "user.email=a@example.invalid", *words]
                return subprocess.run(command, cwd=root, check=True, capture_output=True,
                                      text=True).stdout.strip()

            def hits(row, seen, base):
                (root / folder / "native-220.json").write_text(json.dumps({"rows": [row]}))
                (root / folder / "native-220-recipes.json").write_text(json.dumps({"commands": {"A": "run"}}))
                (root / record).write_text(json.dumps({"revision": "2" * 40, "observations": {"A": seen}}))
                return [hit.text for hit in NATIVE_ROWS.native_row_hits(root, base)] if base else []

            result = {"revision": "1" * 40, "record": record, "positive": "yes", "negative": "no"}
            row = {"id": "A", "status": "needs evidence", "evidence": [published], "result": result}
            seen = {"checks": ["check"], "positive": "yes", "negative": "no", "passed": True}
            hits(row, seen, None)
            git("init", "-q")
            git("add", ".")
            git("commit", "-qm", "base")
            base = git("rev-parse", "HEAD")
            moved, failed = {**row, "evidence": [repeated]}, {**seen, "passed": False}
            for new_row, new_seen in ((row, failed), (moved, seen), (moved, failed)):
                self.assertEqual(hits(new_row, new_seen, base), [])
            for new_row, new_seen in ((row, {**failed, "positive": "more"}), ({**moved, "domain": "more"}, failed),
                                      ({**row, "evidence": ["other"]}, failed), ({**moved, "status": "accepted"}, seen),
                                      (moved, {**failed, "checks": ["other"]})):
                self.assertTrue(hits(new_row, new_seen, base))
            hits(row, failed, base)
            git("commit", "-qam", "open")
            self.assertTrue(hits(row, seen, git("rev-parse", "HEAD")))

    def test_an_open_row_shows_its_new_replay_without_credit(self):
        rows = [{"id": "A", "status": "needs evidence"}]
        select, mask = REPLAY_WITHDRAWALS.open_replays, REPLAY_WITHDRAWALS.mask_approved_replay_withdrawals
        fresh = {"state": "replayed on current source", "steps": 3, "receipts": {}, "awaitsReader": True}
        replay = {"revision": "new", "rows": {"A": fresh}}
        self.assertEqual(select(rows, replay, "old"), {"A"})
        self.assertEqual(select(rows, replay, "new"), set())
        self.assertEqual(select([{**rows[0], "status": "accepted"}], replay, "old"), set())
        for change in ({"steps": 0}, {"awaitsReader": None}):
            row = {k: v for k, v in (fresh | change).items() if v is not None}
            self.assertEqual(select(rows, {**replay, "rows": {"A": row}}, "old"), set())
        base = "a" * 40
        manifest = {"baseRevision": base, "acceptedBaseRevisions": [], "rows": {"A": {}}}
        old = {"A": {"state": "replayed on current source", "steps": 1, "receipts": {}}}
        self.assertEqual(mask(base, old, replay["rows"], manifest, set(), {"A"}), (old, []))
        self.assertEqual(len(mask(base, old, replay["rows"], manifest)[1]), 1)
        host = "C-ADT-LIST-ITERATOR"
        manifest = {"baseRevision": WITHDRAWALS.HOST_BASE, "acceptedBaseRevisions": [], "rows": {}}
        kept, lost = fresh | {"history": old["A"]}, fresh
        for row, found in ((kept, 7), (lost, 8)):
            self.assertEqual(len(mask(WITHDRAWALS.HOST_BASE, {host: old["A"]}, {host: row},
                                      manifest, set(), {host})[1]), found)

    def test_a_coin_row_may_name_the_repeated_record_only_while_open(self):
        old, new = WITHDRAWALS.PUBLISHED_COINS, WITHDRAWALS.REPEATED_COINS
        row = {"id": "A", "status": "needs evidence", "domain": "old", "evidence": ["x", new]}
        self.assertEqual(WITHDRAWALS.published_row(row), {**row, "evidence": ["x", old]})
        accepted = {**row, "status": "accepted"}
        self.assertEqual(WITHDRAWALS.published_row(accepted), accepted)

    def test_a_replayed_host_keeps_its_history_and_needs_new_review(self):
        key = "C-ADT-COUNTER-READ"
        result = {"revision": "now", "acceptance": {"commit": "now"}}
        rows = [{"id": key, "status": "accepted", "result": result}]
        select = REPLAY_WITHDRAWALS.reviewed_replays
        self.assertEqual(select(rows, "now", "now"), set())
        self.assertEqual(select(rows, "now", "old"), {key})
        result["acceptance"]["commit"] = "old"
        self.assertEqual(select(rows, "now", "old"), set())

    def test_only_a_listed_unchanged_result_can_lose_credit(self):
        base = "a" * 40
        result = {"subjectSha256": "b" * 64, "revision": "c" * 40}
        old = {"status": "accepted", "result": result}
        withdrawn = {"status": "needs evidence", "result": result}
        entry = {
            "baseStatus": "accepted",
            "withdrawnStatus": "needs evidence",
            "baseSubjectSha256": result["subjectSha256"],
            "baseResultSha256": WITHDRAWALS.result_digest(result),
        }
        published = "b71952b888f4c54958cf90e662497869383a73ec"
        manifest = {"baseRevision": base, "acceptedBaseRevisions": [published], "rows": {"A": entry}}
        self.assertEqual(WITHDRAWALS.problems(base, {"A": old}, {"A": withdrawn}, manifest), [])

        self.assertEqual(
            WITHDRAWALS.problems(base, {"A": old}, {"A": withdrawn},
                                 {"baseRevision": base, "acceptedBaseRevisions": [], "rows": {}}),
            ["A: credit loss has no withdrawal entry"],
        )
        changed = {"status": "needs evidence", "result": {**result, "negative": "changed"}}
        self.assertIn("A: withdrawal requires its old result to stay unchanged",
                      WITHDRAWALS.problems(base, {"A": old}, {"A": changed}, manifest))
        gained = {"status": "accepted", "result": result}
        self.assertEqual(
            WITHDRAWALS.problems(base, {"A": withdrawn}, {"A": gained},
                                 {"baseRevision": base, "acceptedBaseRevisions": [], "rows": {}}),
            ["A: status gains credit without a new result"],
        )
        new_result = {**result, "revision": "d" * 40}
        rerun = {"status": "accepted", "result": new_result}
        self.assertEqual(
            WITHDRAWALS.problems(base, {"A": withdrawn}, {"A": rerun},
                                 {"baseRevision": base, "acceptedBaseRevisions": [], "rows": {}}),
            [],
        )
        self.assertEqual(WITHDRAWALS.problems(published, {"A": old}, {"A": withdrawn}, manifest), [])
        self.assertEqual(WITHDRAWALS.problems("e" * 40, {"A": old}, {"A": withdrawn}, manifest),
                         [f"withdrawn rows require an approved base, found {'e' * 40}"])

    def test_historical_entry_does_not_authorize_a_loss_on_another_base(self):
        base = "a" * 40
        other = "d" * 40
        result = {"subjectSha256": "b" * 64, "revision": "c" * 40}
        old = {"status": "accepted", "result": result}
        withdrawn = {"status": "needs evidence", "result": result}
        entry = {
            "baseRevision": other,
            "baseStatus": "accepted",
            "withdrawnStatus": "needs evidence",
            "baseSubjectSha256": result["subjectSha256"],
            "baseResultSha256": WITHDRAWALS.result_digest(result),
        }
        manifest = {"baseRevision": base, "acceptedBaseRevisions": [other], "rows": {"A": entry}}
        self.assertEqual(
            WITHDRAWALS.problems(base, {"A": old}, {"A": withdrawn}, manifest),
            ["A: credit loss has no withdrawal entry"],
        )


class ReplayWithdrawals(unittest.TestCase):
    def test_default_withdrawal_changes_only_state_and_exact_stale_reason(self):
        base = "a" * 40
        old = {"state": "replayed on current source", "receipts": {"x": {"live": True}}}
        current = {
            **old,
            "state": REPLAY_WITHDRAWALS.STALE_STATE,
            "needs": [REPLAY_WITHDRAWALS.STALE_REASON],
        }
        entry = {
            "baseStatus": "accepted",
            "withdrawnStatus": "needs evidence",
            "baseSubjectSha256": "b" * 64,
            "baseResultSha256": "c" * 64,
        }
        manifest = {"baseRevision": base, "acceptedBaseRevisions": [], "rows": {"A": entry}}
        masked, hits = REPLAY_WITHDRAWALS.mask_approved_replay_withdrawals(
            base, {"A": old}, {"A": current}, manifest)
        self.assertEqual(masked, {"A": old})
        self.assertEqual(hits, [])
        for field, changed in (
            ("needs", {**current, "needs": ["different reason"]}),
            ("receipts", {**current, "receipts": {"x": {"live": False}}}),
            ("history", {**current, "history": ["new fact"]}),
            ("revision", {**current, "revision": "d" * 40}),
        ):
            with self.subTest(field=field):
                masked, hits = REPLAY_WITHDRAWALS.mask_approved_replay_withdrawals(
                    base, {"A": old}, {"A": changed}, manifest)
                self.assertEqual(len(hits), 1)
                self.assertIn(field, hits[0].text.split(" changed ", 1)[1].split(", "))
                self.assertEqual(masked["A"], changed)

    def test_historical_losses_lower_only_the_exact_replay_state(self):
        base = "a" * 40
        old = {"state": "replayed on current source", "steps": 4, "receipts": {"x": True}}
        entry = {
            "baseRevision": base,
            "baseStatus": "accepted",
            "withdrawnStatus": "needs evidence",
            "baseSubjectSha256": "b" * 64,
            "baseResultSha256": "c" * 64,
        }
        manifest = {"baseRevision": "d" * 40, "acceptedBaseRevisions": [base], "rows": {"A": entry}}
        lowered = {**old, "state": "needs replay"}
        masked, hits = REPLAY_WITHDRAWALS.mask_approved_replay_withdrawals(
            base, {"A": old}, {"A": lowered}, manifest)
        self.assertEqual(masked, {"A": old})
        self.assertEqual(hits, [])
        changed = {**lowered, "steps": 5}
        masked, hits = REPLAY_WITHDRAWALS.mask_approved_replay_withdrawals(
            base, {"A": old}, {"A": changed}, manifest)
        self.assertEqual(len(hits), 1)
        self.assertIn("steps", hits[0].text.split(" changed ", 1)[1].split(", "))
        self.assertEqual(masked["A"], changed)

    def test_unlisted_rows_and_top_level_values_remain_visible(self):
        base = "a" * 40
        before = {"revision": "b" * 40, "rows": {"A": {"state": "accepted"},
                                                    "B": {"receipts": {"x": True}}}}
        current = {"revision": "b" * 40, "rows": {"A": {"state": "accepted"},
                                                    "B": {"receipts": {"x": False}}}}
        manifest = {"baseRevision": base, "acceptedBaseRevisions": [], "rows": {}}
        masked, hits = REPLAY_WITHDRAWALS.mask_approved_replay_withdrawals(
            base, before["rows"], current["rows"], manifest)
        self.assertEqual(hits, [])
        self.assertEqual(masked, current["rows"])
        self.assertIn("rows.B.receipts.x", RUNS.relabelled(before, {**current, "rows": masked}))

    def test_an_unapproved_future_base_does_not_add_a_withdrawal_error(self):
        manifest = {"baseRevision": "a" * 40, "acceptedBaseRevisions": [], "rows": {}}
        old = {"revision": "b" * 40, "rows": {"A": {"receipts": {"old": True}}}}
        current = {"revision": "c" * 40, "rows": {"A": {"receipts": {"new": True}}}}
        masked, hits = REPLAY_WITHDRAWALS.mask_approved_replay_withdrawals(
            "d" * 40, old["rows"], current["rows"], manifest)
        self.assertEqual(hits, [])
        self.assertEqual(masked, current["rows"])
        self.assertEqual(RUNS.relabelled(old, {**current, "rows": masked}), [])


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
        rust = self.root / "scripts/bare-refusals.json"
        rust.write_text('{"a.rs": {"count": 2, "reason": "needs keys"}}')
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
        self.known.write_text("{}")
        rust.write_text('{"a.rs": {"count": 1}, "b.rs": {"count": 1}}')
        self.assertEqual(CHECK["raised"](self.root, "main"), [
            "b.rs: 1 bare Rust refusals, 0 at the merge base."
        ])
        rust.write_text('{"a.rs": {"count": 3}}')
        self.assertEqual(CHECK["raised"](self.root, "main"), [
            "a.rs: 3 bare Rust refusals, 2 at the merge base."
        ])
        rust.write_text('{"a.rs": {"count": 1}}')
        self.assertEqual(CHECK["raised"](self.root, "main"), [])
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
