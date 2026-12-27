# Bounded unsigned source to accepted ledger state

The actual [BoundedScalars source](../../examples/BoundedScalars.lean) compiles in Lean to native ZKIR and a symbolic Impact plan. The native Rust assembler builds its deployment and call intents without Node. A finalized deployment and call need evidence on Ledger 10. This is one bounded scalar slice, not full unsigned-language or native capability equivalence.

## Pipeline and representation

`UInt 8` denotes values zero through 255. `UIntRange 511` denotes zero through 510. Arithmetic uses inclusive maxima, so adding two eight-bit operands infers maximum 510. The runtime schema normalizes the result to `UIntRange<511>`, with canonical decimal string values. The ledger stores the scalar in its native field encoding.

The source requires the initial cell to equal zero, proves that the two private inputs add to the public result, and writes that result. Lean emits range constraints for inputs, the arithmetic result and the ledger read. Subtraction rejects underflow. Narrowing casts add range checks. The [scalar design](../designs/scalar-types.md) and [runtime schema](native-unsigned-scalars.md) define the supported rules.

A wrong public sum and an out-of-range private input reject before submission. The initially-zero guard rejects reuse against the state after an accepted call.

## Adversarial circuit checks

The [34 raw-witness cases](../../tests/scalars/constraint-cases.json) run against actual source-generated circuits with the official ZKIR 4.0.0-rc.2 checker. They bypass the Noctium evaluator and ABI, so host input checks do not mask missing circuit constraints. Cases cover zero and 248-bit bounds, non-power-of-two ranges, addition/multiplication, wrong public statements, field-wrapped subtraction underflow, casts and malformed Boolean values.

Unused partial expressions retain their rejection behavior. Independent review found an underflow inside an unused Boolean wrapper disappearing from the relation. The fix conservatively retains nested subtraction and casts through Boolean, Native, hash and eager-selection wrappers. Each wrapper now has a positive and direct invalid-witness circuit case. A later optimizer must prove totality before removing such evaluation.

Lean also checks unsigned addition/multiplication no-wrap lemmas and proves that field-wrapped underflow exceeds every supported unsigned bound. These are scoped internal facts. Full lowering correctness remains an open assurance obligation.

Reproduce the source/checker cases after building Noctium and installing the pinned conformance libraries:

```sh
lake build
lake env lean tests/BoundedScalars.lean
bash tests/uint-cli.sh
.lake/build/bin/noctium compile tests/BoundedScalars.lean --output /tmp/noctium-scalar-cases
node scripts/zkir/check-scalar-cases.mjs /tmp/noctium-scalar-cases
```

Native assembly and its private output layout are documented in [native-assembler.md](native-assembler.md).

The repository declares nominal UInt types with `noctium_uint_type` and has
source or native paths for composites, guarded branches, disclosure analysis,
multi-contract calls, assets and events. Their supported cases and evidence
remain scoped. General operators and the remaining native types and
instructions still need implementation or evidence for the broader unsigned
language and ledger path.
