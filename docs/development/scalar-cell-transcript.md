# Scalar cell transcript qualification

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.
Steps that run a ZKIR 3.2 tool or checker do not accept current output.

[ScalarCellTranscript](../../examples/ScalarCellTranscript.lean) reads a UInt16
cell, adds a public UInt8 delta, writes the result, reads it back, and returns
the second read. The call has three source effects and 11 native Impact
operations.

The [Lean artifact proof](../../Noctium/Verification/ScalarCellArtifactExecution.lean)
connects checked artifact bytes to the source execution for the admitted
unguarded scalar-cell fragment. The following exercise separately checks
an emitted circuit with Midnight's official checker.

## Run the checker

Build the compiler, then emit a standalone set of ledger artifacts into a
disposable directory. The [conformance lockfile](../../scripts/zkir/package-lock.json)
pins the ZKIR checker and the Ledger API.

```sh
lake build noctium
npm ci --prefix scripts/zkir --ignore-scripts
scratch="$(mktemp -d)"
out="$scratch/ledger"
.lake/build/bin/noctium compile examples/ScalarCellTranscript.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output "$out"
node tests/scalars/check-scalar-cell-transcript.mjs "$out/ScalarCellTranscript.apply.zkir"
```

The harness uses the Ledger API to construct a commitment to the return value.
The official checker accepts total 10 plus delta 3 with an observed return of
13. Changing only the first read from 10 to 11 fails public transcript input
binding. Changing only the second read from 13 to 14 fails the return
commitment. These cases exercise the emitted relation directly.

## Funded development ledger

Use the [native Rust assembler](native-assembler.md) and the
[isolated localnet runner](../../scripts/localnet10/README.md). The funded fixture
uses initial total 65,522 and delta 13. Include a negative input with delta 256.

A finalized call needs evidence on Ledger 10.
