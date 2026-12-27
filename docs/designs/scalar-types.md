# Bounded scalar semantics

The feature reference is Compact 0.38.0 at `d542da7d7b9ea109ecf73f44eca43e7bdeedcc56`. Noctium uses its observed scalar semantics as a comparison contract. The source syntax, typed representation and backend remain Noctium's own.

`Noctium/ScalarPolicy.lean` is the executable policy foundation. The bounded scalar slice now extends this policy through the circuit DSL, native lowering and runtime ABI. The [bounded scalar page](../development/unsigned-localnet.md) describes a selected source program. The feature matrix remains unverified for full equivalence.

## Bounds

Normalize unsigned types to an inclusive maximum. A width of `bits` permits values from zero through `2^bits - 1`. An exclusive bound of `limit` permits zero through `limit - 1`, with positive `limit`. The reference accepts widths through 248 and requires every normalized maximum to be at most `2^248 - 1`. Width zero represents the single value zero.

Arithmetic inference uses operand maxima, not the bit lengths or the values supplied at runtime. Addition produces maximum `m + n`, multiplication produces `m * n`, and subtraction preserves the left maximum `m`. Inference rejects a result maximum outside the supported range. Unsigned subtraction rejects a negative result. Native field subtraction wraps modulo the field order.

For two eight-bit unsigned inputs, addition therefore produces maximum 510 and multiplication maximum 65025. Their exclusive bounds are 511 and 65026. The reference prose gives looser bounds of 512 and 65536. The pinned compiler implementation supplies the comparison rule. The [baseline report](../research/compact-equivalence-baseline.md) records the source trace and ten parameter-based conformance cases.

## Conversions and literals

All supported unsigned values embed in the native field without reduction. A narrowing conversion checks the destination range. Conversion to Boolean maps zero to false and every other valid scalar to true. Boolean-to-numeric conversion uses zero or one and still checks the destination range, including a destination permitting only zero.

Boolean arithmetic requires an explicit conversion. A mixed field/unsigned operation produces a field result. Small numeric literals infer an unsigned prefix range ending at the literal value, rather than a singleton refinement type. Larger literals require canonical field values. Named unsigned aliases have a source declaration form. Composite values, contextual literal elaboration and subtyping across declarations have separate compiler rules.

## Evidence and remaining implementation

`tests/ScalarPolicy.lean` has 32 guards for boundary, arithmetic, conversion, literal and invalid-value cases. Lean checks proofs of range preservation for addition, multiplication, subtraction and widening, plus normalization of the exclusive addition bound. The policy also proves the maximum unsigned value is smaller than the native field order.

The compiler implements typed expressions, source elaboration/coercion, checked inputs and ledger reads, circuit range constraints, canonical runtime encodings and matching scalar evaluation. Lean proves addition/multiplication do not wrap within accepted result bounds and field-wrapped underflow fails every supported unsigned range. Thirty-four direct circuit cases bypass runtime validation, and the selected integer state round trip has finalized local receipts.

This is not a proof of compiler correctness or complete scalar feature equivalence. Composite subtyping, additional operators and guarded execution remain separate packages. Ordinary source numbers retain their existing Native interpretation except at an explicitly expected UInt declaration. `uint(n)` exposes a prefix-range literal. This Noctium syntax distinction is deliberate and does not duplicate Compact's syntax.

The policy has no Compact runtime or compiler dependency. No reference compiler was executed to obtain these results.
