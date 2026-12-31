def accepted_examples(pin, report):
    return {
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
            '/-- Public sorry for `partial def`. -/\ndef a := "-- no /- no \\" -- no"\n'
            'def b := r#"-- "no" \\"# ++ "/-"\ndef c := \'"\'\ndef «d--e» := \'-\'\n'
            "theorem f' : a = a := by simp [admit, g]\ndef h := !admit\n"
            "def i := f'\"' -- no\"\n#print axioms f'\n"
        ),
        "proofs/Guard.lean": "/-- error: unsupported input -/\n#guard_msgs in\ndef a := 1\n",
        "tests/Partial.lean": "partial def a := a\n",
        "tests/exercises/start/Hole.lean": "theorem a : b := sorry\n",
        "tests/proof-corpus/negatives/Claim.lean": "axiom a : False\n",
        "proofs/Option.lean": "set_option linter.unusedVariables true\nset_option maxRecDepth 900\n",
        "runtime/src/inclusion.rs": 'fn report() { json!({"finalizedHeight": r.height, "finalizedHash": r.block_hash}); }',
        "runtime/src/good.rs": (
            "//! Module.\n//! More.\n#![forbid(unsafe_code)]\n#[inline]\n/// Public.\n"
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
        "docs/development/report.json": f"[{report}]",
        "scripts/proofs/check-report.py": pin(f"[{report}]"),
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
            '\nif __name__ == "__main__":\n    unittest.main()\n'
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
