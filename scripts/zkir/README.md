# ZKIR conformance tools

The compiler remains Lean. These JavaScript tools call exact official release libraries to qualify compiler output.

Run `npm ci --prefix scripts/zkir --ignore-scripts`, then `node scripts/zkir/verify.mjs INPUT.zkir [OUTPUT.bzkir]` for parse, circuit sizing, and binary roundtrip checks. This command does not prove or deploy a contract.

Build the pinned independent CLI with `node scripts/zkir/bootstrap-native.mjs /private/tmp/noctium-native-zkir`, then generate keys with `/private/tmp/noctium-native-zkir/bin/zkir compile INPUT.zkir KEY.prover KEY.verifier`. Rust 1.100.0 and a native C toolchain are required. `python3 scripts/zkir/native_tool.py DIRECTORY` checks a build: on the host of the [reviewed build](../../tests/fixtures/caller-artifact/native-zkir.json) the program must have the reviewed digest. On another host it prints a notice, because no digest was reviewed there. See [toolchain provenance](../../docs/development/native-toolchain.md).

For the complete source-driven native deployment and claim, follow [the native workflow](../../docs/development/native-contract.md). It consumes the CLI's emitted `.impact.json` runtime plan and actual ledger parameters.
