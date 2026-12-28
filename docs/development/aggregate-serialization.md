# Wire codecs in helpers

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.

Use `serialize(value, width)` and `deserialize(Type, frame)` for scalar values in ordinary circuits and readable witness helpers. Both lower through the same Lean codec. The hosted Rust evaluator checks the same version bytes, boolean and unsigned bounds and canonical Native encoding before returning a witness result. [Scalar formats](scalar-serialization.md)

For a typed aggregate, define a Lean `Helpers.Wire.Codec` with the payload type, its declarations and a fixed frame width. Import the codec into a readable circuit with `using`. `decode` expects exactly that frame width. `encode` expects the codec's payload type and returns its declared frame width. A local `let` holds the decoded aggregate.

```lean
noctium_witness_circuit transcode using paymentWire where
  private frame : Bytes 10
  output encoded : Bytes 10 :=
    let payment := decode(paymentWire, frame) in
    disclose(encode(paymentWire, payment))
end
```

`encode` and `decode` work on the encoding without version bytes. For the bytes of Compact's `serialize`, wrap them, with two bytes more than the frame width of the codec:

```lean
let payment := decode(paymentWire, deserialize(Bytes 10, frame)) in
disclose(serialize(encode(paymentWire, payment), 12))
```

`deserialize(Payload paymentWire, frame)` is the short form of the first line. It expects `Bytes 12`.

The compiler generates one pair of checked helpers per selected codec. Programs composed directly in Lean continue to use `Noctium.Helpers.Wire.declarations` with a checked `Types.CompiledType`. [Complete payment example](../../examples/AggregateSerialization.lean)

The codec walks record fields in declaration order, tuples and vectors in index order, and fixed bytes in byte order. An enum with fieldless variants uses its bounded ordinal. Unit fields occupy zero bytes. Each scalar uses its own encoded width. The encoder pads the end with zeros. Noctium refuses a frame with nonzero padding. Compact accepts it. Values and derived results retain their privacy origins. Disclose the result explicitly before making it public. [Pinned Compact format](https://github.com/LFDT-Minokawa/compact/blob/7fa3a117c5e7efe9d2c51da04263e5f0b3509144/compiler/analysis-passes/expand-serialize.ss)

## Use decoded values in a proof

A circuit-level `let` binds the record once. `field` selects a record field. `elementAt` selects a zero-based literal index in an aggregate tuple, vector or byte string. `enumTag` reads the variant ordinal as Native. The compiler checks names and fixed indices and retains private origins through each projection.

```lean
noctium_witness_circuit authorize using paymentWire where
  private frame : Bytes 10
  let payment := decode(paymentWire, frame)
  assert elementAt(field(payment, info), 1), "payment is inactive"
  assert elementAt(field(payment, flags), 1), "payment flag is unset"
  assert eq(enumTag(field(payment, side)), 0), "unexpected payment side"
  output code : UInt 8 := disclose(elementAt(field(payment, memo), 1))
end
```

A successful call establishes the three predicates and returns one memo byte. The other decoded fields stay out of the return value. The fixed-index form uses the checked projection and adds no dynamic selection.

For a fixed vector, `elementAt` also accepts a Native or UInt expression. The `choose` example reads a public vector of three options and uses a private position. `disclose(position)` authorizes the position's influence on the released result. The position stays a private circuit input. When option values are distinguishable, the result still reveals which position was selected. [Complete example](../../examples/AggregateSerialization.lean)

## Focused qualification

The Compact 0.36.1 results below are for frames without version bytes, which `encode` and `decode` still use. The [published cases](scalar-serialization.md#published-cases) compare aggregates with Compact 0.38.0.

The payment example contains a tuple, a fixed vector, a fieldless enum and a two-byte memo. Noctium decodes `[44, 1, 1, 0, 1, 1, 12, 42, 0, 0]` and encodes the same bytes. Compact 0.36.1 also accepts a frame that ends in `[200, 255]` and returns zeros there. Noctium refuses that frame on the host and in the circuit. Both reject a wrong UInt, Bool or ordinal in the prefix. [Shared frames](../../tests/wire-frames.json) · [Lean check](../../tests/WireFrames.lean) The hosted helper and native checker agreed on the Native frame, and the host rejected the modulus encoding.

The readable payment circuit and native checker exercise the payment result and reject malformed frames. Authoring also rejects an incorrect frame width and an output lacking explicit disclosure. [Focused Rust test](../../runtime/tests/aggregate_serialization.rs)

For the approval entrypoint, Compact 0.36.1's pure evaluator returned 42 from `[44, 1, 1, 0, 1, 0, 12, 42, 200, 255]`. Noctium's authenticated host returns 42 from the same prefix with zero padding. Both rejected changes at offsets 2, 4 and 5 to 0, 0 and 1 respectively. The pinned checker accepted the matching statement and rejected the same changes in the private preimage. It also rejected changing 42 to 43 while keeping the committed return. These results qualify the new entrypoint at the source and native checker boundaries. [Compact 0.36.1 release](https://github.com/LFDT-Minokawa/compact/releases/tag/compactc-v0.36.1) · [Focused Rust test](../../runtime/tests/aggregate_serialization.rs)

The vector lookup returns 12, 42 and 88 for positions 0, 1 and 2. The Rust host and native circuit reject 3 and 255. The native checker also rejects replacing the selected position while keeping the original return commitment. The final checked vector element serves as the fallback in the circuit, saving two selectors and one comparison. The three other circuit relations match byte for byte. Raw Impact preparation builds a candidate preimage and the native checker enforces its bounds. [Focused Rust test](../../runtime/tests/aggregate_serialization.rs)

Compact 0.36.1 rejected direct `options[position]` with a runtime index. Its explicit three-case implementation with a bound assertion returned the same three values and rejected the same two invalid positions. This comparison covers behavior with the fixed vector and public frame used above. [Compact sequence reference rules](https://docs.midnight.network/compact/reference/compact-reference#tuple-vector-and-byte-vector-references)

The `readPayment` entrypoint returns the decoded record through `return payment`. The native test checks the decoded record and its committed return. [Focused Rust test](../../runtime/tests/aggregate_serialization.rs) · [Named aggregate returns](committed-returns.md)

The `inspectPayment` circuit emits a record, a vector, a Bool and a fixed byte string. Its entrypoint commits them in a different order and the Rust SDK returns each value by name. The native checker rejects changing the private frame under the original commitment. Payload-carrying wire enum variants and wider host qualification remain open.

```sh
lake build noctium Noctium.Helpers.Wire
.lake/build/bin/noctium compile examples/AggregateSerialization.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --output build/experiments/aggregate-wire
NOCTIUM_AGGREGATE_WIRE_ARTIFACTS="$PWD/build/experiments/aggregate-wire" \
  cargo test --manifest-path runtime/Cargo.toml --locked --test aggregate_serialization -- --ignored
```
