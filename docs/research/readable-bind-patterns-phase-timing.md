# ReadableBindPatterns native check phase timing

This experiment splits the existing CI check into fixture emission, Cargo test
compilation and native test execution. The comparison uses the unchanged Cargo
test invocation with the same fixture and test filter.

## Revisions and host

- Noctium main at `50a8401061a53c1dfcb5091e6ffbf0f0d8524404`. The workflow,
  fixture, Rust test, lockfile and target profile match the inputs linked from
  [#2287](https://github.com/awjreynolds/noctium/issues/2287).
- Apple M3 Max, Mac15,9, 12 performance and 4 efficiency cores, 48 GiB RAM,
  arm64 macOS 26.7.3 build 25G342. The runs used the host's default native
  Cargo target `aarch64-apple-darwin`.
- Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
  Rust 1.100.0 at `0ef1bc386059596dada8fb65b50425aab2ea637a` and Cargo 1.100.0
  at `3acc79c0c841844675bc53a605922dbfc441e750`.
- Target profile `midnight-ledger-9-zkir-3.2.1`. Ledger 9.1.0.1 at
  `a2b30128ca4b660b73a068e29b56b48ede8c9a74` and ZKIR 3.2.1 at
  `7a51b3385bbf4bce3604df87a7c70867c9ab43c0`. Profile SHA-256
  `02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093`.
- Fixture SHA-256 `3082ef19759d6a3d16401d07cc5b57ff50bebedfaf8470d7d51357e6541b8894`.
  Rust test SHA-256 `fd3c0090a2194337ed412067c9f58608f6a49bf4342df739f8915bf686e32ccd`.
  Lockfile SHA-256 `dacd00d473fb3aa37eb3a69ebe0cd725e3c123f337a7cdfe584b973f14861244`.
  The rebuilt CLI SHA-256 was
  `651ecb0751ce4d7f4f8207dea30f231f23dc3572a2886b6571366289fbc91434`.

## Method

Build `noctium` once with Lake's shared artifact cache. Use cached Cargo sources
in offline mode and seed a temporary Cargo target with the locked test
compilation. Exclude both setup builds from phase timings. Keep the target on the
same host and use a fresh artifact directory for each arm.

For the dependency-warm pair, run the split arm first and the combined arm
second. Before each arm, remove the workspace package's build outputs from the
temporary target with
`cargo +1.100.0 clean --manifest-path runtime/Cargo.toml -p noctium-runtime`.
Retain the compiled dependencies. For the fully warm pair, run combined first
and split second without cleaning. Keep the commands serial.

```sh
.lake/build/bin/noctium compile tests/ReadableBindPatterns.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --output "$artifact_dir"
export NOCTIUM_BIND_PATTERNS_DIR="$artifact_dir"

# Split arm. Capture the readable_bind_patterns test executable from Cargo JSON.
cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked \
  --no-default-features --features zkir-321 --test readable_bind_patterns \
  --no-run --message-format=json
(cd runtime && "$test_executable" --ignored)

# Combined arm, after its own fixture emission.
cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked \
  --no-default-features --features zkir-321 --test readable_bind_patterns -- --ignored
```

Measure each process from launch to exit with a monotonic wall clock. Compare
every emitted file by relative name and SHA-256, then compare test identities,
counts and process exits. Check Cargo's JSON artifact freshness in the split arm
and its compilation output in the combined arm.

## Observations

Wall seconds on 2026-12-07 UTC. Totals sum the measured phase wall times.

| Target cache | Arm | Fixture | Cargo compile | Direct execution | Cargo compile and run | Total |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Dependencies warm, workspace clean | Split | 8.852 | 30.908 | 0.383 | | 40.142 |
| Dependencies warm, workspace clean | Combined | 7.412 | | | 32.077 | 39.488 |
| Fully warm | Split | 1.554 | 0.175 | 0.016 | | 1.745 |
| Fully warm | Combined | 7.318 | | | 0.448 | 7.766 |

Both workspace-clean arms rebuilt only `noctium-runtime`. The compiled
dependencies stayed fresh. Both fully warm arms reused the built test.
Compilation took the largest share of the workspace-clean split run.
Fixture emission took the largest share of both fully warm runs.

Every measured command exited 0. Both test invocations in each pair reported
two passes, zero failures, zero ignores and zero filtered cases.

- `readable_bind_patterns_summarize_typed_packet_without_a_provider`
- `readable_bind_patterns_unpack_one_packet_and_check_the_native_returns`

All four fixture directories had the same 13 files and SHA-256 values.
Both split arms also reported the same test executable SHA-256,
`ef94ab7ba08a4078c583677f2590665ba667b831cf1f05428d0412fa92fa83d4`.

```text
1102951340684fa4dbbdecd34e9a186b0351806cdc2ccd7beee53d48c9dcec23  ReadableBindPatterns.summarize.impact.json
ecf1be9525071e99cc24f437a0347ec572c6857fed5c36e44e1a95a2e94f5878  ReadableBindPatterns.summarize.witness.control.json
5733019bc65442ef4446233a570ec37231951cba16fb9ceb6c5a1ed535f3a7f4  ReadableBindPatterns.summarize.witness.json
bab8005f2def61fcbfabb409bd02f215f46cf07a2aa93df7d442b44b8ce80e2c  ReadableBindPatterns.summarize.zkir
20911f800db8d1f3c31ebccfb7d7c3f6898ab9c703028fc05ca1ae1c63587423  ReadableBindPatterns.unpack.impact.json
e63614e3c321b8e934223fcd8291712d8aa53b4a7deb8ee9fb5ffa8ef793e4df  ReadableBindPatterns.unpack.witness.control.json
81a68f765a4fa7e6644977fb2a80827a388ff10fa1d47b86cbcd7966ecd39e24  ReadableBindPatterns.unpack.witness.json
1fadd92429259d643609cc29a48f5b4fe9d686a4884d7ef1baeff000ca0f7dce  ReadableBindPatterns.unpack.zkir
0b4c393feaef8f47a95be2f3458e70b05ef7ddb2e5fcdfdddcc046177062c085  ReadableBindPatterns.unpackViews.impact.json
ea4315635916eabb77bab99f9d7e3d73bb258097ead81042a9c579fa0c52472a  ReadableBindPatterns.unpackViews.witness.control.json
2b0e73a8d8978cdef83ba9a4af0f3d5710b57f3df08e085d6213fd3d3536180a  ReadableBindPatterns.unpackViews.witness.json
79c50340da0afa223643b9c0735fa6fa0bea02589b6d3f0d8b37b53812d2b389  ReadableBindPatterns.unpackViews.zkir
ed0bfa9debac1efdd5786ddbee95bc7fb14552b39810f3d78d8c8b221048c9d1  noctium.json
```

## Limits

Each cache state has one pair on a shared macOS host. Fixture emission
varied from 1.554 to 8.852 seconds despite identical output, so the
paired total differences do not establish a speedup. The existing Ubuntu
CI step includes additional checks. [#2184](https://github.com/awjreynolds/noctium/issues/2184)
covers the enclosing Actions steps. This experiment measures only the
ReadableBindPatterns portion and leaves the CI gate intact.

The temporary fixture, logs and isolated Cargo build outputs were removed after collecting the measurements.
