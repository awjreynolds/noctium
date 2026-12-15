# Mint native release policy

The accepted native mint observer exposes one authorized decision signal and
three release fields:

- whether the mint succeeded;
- the recipient address;
- whether the recipient already had a memo child;
- whether the recipient already had a credit-epoch child.

The Lean proof defines the success bit as part of the observer. For an accepted
trace, it proves that `mintEntry.run` succeeds and that the output-only observer
returns the source policy release. The release decoder reads the final modeled
Rust Impact `pis` fields. It skips the binding and communication-commitment
header, splits the remaining fields using the fixed widths in the checked mint
Impact plan, then recovers the address and both presence bits from the selected
membership and initialization groups. The checked preimage theorem proves the
group widths and ordering. The Rust Impact refinement ties modeled native
`pis` and `piSkips` to that checked output.

Two accepted runs with the same source release therefore produce the same
authorized observer. The theorem compares the modeled Rust Impact run with the
source release policy. It does not assume native observer equality.

The decision signal leaks information. The separate overflow counterexample
holds entering state and all other source inputs fixed, then changes private
`value` from 1 to 2 at supply `uint128Max - 1`. The first run succeeds and the
second refuses with an overflow error, so the authorized success bit changes.
This policy accepts that decision leak. The refusal reason remains outside the
source refusal observer. The existing source failure-policy theorem proves
distinct refusal reasons produce the same source refusal view.

This result does not prove noninterference for every public field. It omits the
other Impact fields, `piSkips`, timing, fees, proof metadata, host or provider
traffic, and ledger finality from the selected observer. The checked-output
refinement still verifies `piSkips`, but the release observer does not expose
them as release fields. The source trace assumes the checked artifact, witness,
and matched ledger transition represented by `NativeTrace`.

The native execution premise is the handwritten Rust Impact and transcript
model. This theorem does not execute or qualify compiled Rust, prove native
hash, arithmetic, or curve implementations, or establish runtime acceptance by
a Midnight ledger. It proves only the named mint release channel under the
modeled run and checked-plan assumptions.
