# Typed signature verification

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.

Noctium exposes five Lean DSL helpers, implemented as typed `Expr` combinators in [Signatures.lean](../../Noctium/Crypto/Signatures.lean). They expand into the existing field, point, byte and hash operations. Compilation and Rust execution require neither Compact nor Node.

```lean
import Noctium.Frontend
open scoped Noctium

noctium_circuit verifyAuthorization where
  public digest : Bytes 32
  public key : Secp256k1Point
  private r : Secp256k1Scalar
  private s : Secp256k1Scalar
  output valid : Bool := disclose(secp256k1EcdsaVerify(digest, r, s, key))
end
```

Publishing a verification result derived from private data requires explicit disclosure. A successful verification result does not disclose the entire signature, but does release the declared predicate. Message binding, authorization, replay protection and the application's release policy remain contract obligations. Verification returns a Bool. Use a circuit assertion when acceptance must require a valid signature.

| Helper | Arguments | Result |
| --- | --- | --- |
| `secp256k1EcdsaVerify` | Bytes32 digest, Secp256k1Scalar r and s, Secp256k1Point key | Bool |
| `secp256r1EcdsaVerify` | Bytes32 digest, Secp256r1Scalar r and s, Secp256r1Point key | Bool |
| `jubjubSchnorrVerify` | Native message vector, JubjubPoint announcement, JubjubScalar response, JubjubPoint key | Bool |
| `ed25519Verify` | Bytes message, Curve25519Point R, Curve25519Scalar S, Curve25519Point key | Bool |
| `secp256k1EthereumAddress` | Secp256k1Point key | Bytes20 |

## Portable signature records

Each signature type exposes a `codec`. Use the codec in the readable circuit's
`using` clause and declare the argument as `Payload codecName`. The checked
record keeps its nominal identity and curve-specific fields through the host
witness plan and native return views. Its Noctium wire frame holds two 32-byte
fields. The field names and order match the pinned Compact signature types.

The focused case echoes all four records through the Rust witness session and
ZKIR 3.2.1 native checker. It rejects a different signature identity, a scalar
from a different curve, and a changed native return commitment. Returning a
private input in the fixture requires explicit disclosure.
[Lean fixture](../../tests/SignaturePayloads.lean) · [Compact reference](../../tests/compact/SignaturePayloads.compact) · [Native check](../../runtime/tests/signature_helpers.rs)

Readable witness circuits also support the secp256k1 and P-256 verification
helpers. Read one checked signature record from the provider, then pass its
`r` and `s` fields to the same verification equations used by ordinary
circuits. The paired vectors cover a valid signature and a changed digest for
each curve. Releasing the verification result requires explicit disclosure
when the signature comes from a private witness.
[Readable source](../../tests/ReadableECDSA.lean) · [Compact comparison](../../tests/compact/readable-ecdsa.mjs) · [Native check](../../runtime/tests/signature_helpers.rs)

A paired named ECDSA corpus carries the same public k1 and r1 vectors through
an ordered `r`, `s` payload echo and readable typed verification. For each
curve, the recorded S and its canonical alternate both return true on the
original digest. Changing the first digest byte returns false and zero R returns
false. Zero S returns false in the fresh native relation and fails at inversion in
Compact 0.38.0. The provider rejects swapped nominal identity and wrong-curve
scalar fields. The native checker binds each returned Bool to its
communication commitment. The Compact pure circuit receives structural
`r`, `s` objects, so nominal identity admission belongs to the typed host.
[Paired source](../../tests/NamedECDSACorpus.lean) · [Compact reference](../../tests/compact/NamedECDSACorpus.compact) · [Comparator](../../tests/compact/named-ecdsa-corpus.mjs) · [Native check](../../runtime/tests/named_ecdsa_corpus.rs)

For the one pinned P-256 vector, the original high S and canonical low S
both verify against the same digest. Changing its first byte from `0x44` to
`0x45` yields false for both signatures in Compact 0.38.0 with Runtime 0.23.0
and in the hosted Rust witness session checked against fresh ZKIR 3.2.1.
Zero S raises the Compact 0.38.0 inversion error. The hosted session completes with
false. These results cover this vector and the readable route.

Readable circuits also share the ordinary Jubjub Schnorr and Ed25519
equations. The fixture destructures each checked provider record once and
checks a valid signature and a changed message. The Rust witness session,
native ZKIR 3.2.1 checker and pinned Compact reference agree on those cases.
[Readable source](../../tests/ReadableSignatures.lean) · [Compact comparison](../../tests/compact/readable-signatures.mjs) · [Native check](../../runtime/tests/signature_helpers.rs)

A dedicated Schnorr comparison fixes the signing key at 3, the message at
`[11, 22]`, and the nonce at 5 or 0. Nonce 0 gives an identity announcement
with a valid response. The pinned Compact oracle and fresh native relation
agree on the exact key, announcement and response fields. Both return true
for the original message and false for `[12, 22]`. An identity public key
rejects separately. The named provider rejects a wrong nominal record, and
the native checker rejects a flipped public Boolean.
[Source](../../tests/JubjubSchnorrIdentity.lean) · [Compact reference](../../tests/compact/JubjubSchnorrIdentity.compact) · [Comparator](../../tests/compact/jubjub-schnorr-identity.mjs) · [Native check](../../runtime/tests/jubjub_schnorr_identity.rs)

## Signature message limits

Both authoring paths accept up to 1024 Native fields for Jubjub Schnorr
and 1024 bytes for Ed25519. These are local limits for the selected target.
The generic vector and byte operations retain their existing limits.

The [Schnorr comparison](../../tests/compact/jubjub-schnorr-1020.mjs)
uses fields 1 through 1020, signing key 3 and nonce 5. The pinned Compact
compiler also admits 1021 message fields with `--skip-zk`. The
[native test](../../runtime/tests/jubjub_schnorr_1020.rs) reads the output of
that comparison. Another native test derives the response
independently for 1020, 1021 and 1024 fields. Changing the last field
invalidates each signature. The readable fixture fixes the ordered prefix
and takes the last field as an input. The separate helper limits of 64
parameters and 256 levels of expanded depth still apply.

The [Ed25519 vectors](../../tests/fixtures/ed25519-maximum-message.json)
supply exact signatures for 960 and 961 bytes. The 1024-byte case uses
a synthetic signature with the Ed25519 base point as both R and A.
Changing one bit of the last byte invalidates each signature.

[SignatureBounds.lean](../../tests/SignatureBounds.lean) checks both
frontends and rejects messages of 1025 fields or bytes. The
[native tests](../../runtime/tests/signature_bounds.rs) execute the
readable control plans and check both routes against fresh ZKIR.
They also reject invalid representations, identity keys and a substituted
Boolean result. Run the focused checks from the repository root.

```sh
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
mkdir -p build/experiments
out=$(mktemp -d "$PWD/build/experiments/signature-bounds.XXXXXXXX")
lake env lean --run NoctiumMain.lean compile tests/SignatureBounds.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --output "$out/native"
NOCTIUM_SIGNATURE_BOUNDS_DIR="$out/native" cargo +1.100.0 test --locked \
  --manifest-path runtime/Cargo.toml \
  --test signature_bounds -- --ignored
```

The dedicated RFC 8032 test 2 compares the one-byte message `0x72`, exact
compressed R and canonical S with Compact 0.38.0. A one-bit message change to
`0x73` returns false with the same named provider. The existing empty-message
test 1 remains a Compact control. The selected-profile native check verifies
both returns, rejects a noncanonical S at typed admission and rejects an
altered public return.
[One-byte source](../../tests/Ed25519OneByte.lean) · [Compact reference](../../tests/compact/Ed25519OneByte.compact) · [Comparator](../../tests/compact/ed25519-one-byte.mjs) · [Native check](../../runtime/tests/ed25519_one_byte.rs)

## Protocol and failure rules

ECDSA interprets the supplied 32-byte digest as a big-endian integer and reduces it into the curve's scalar field. The equation checks the x-coordinate of `[digest/s]G + [r/s]key`, reduced modulo the scalar order, against r. Both high-s and low-s signatures are accepted. A low-s rule needs an additional application policy. Anyone can change a valid signature (r, s) into the second valid form (r, n - s), where n is the scalar order. A signature is therefore not a unique "already used" key. To accept each authorization only once, record a nonce that the signed message contains. The helper does not hash a message or establish a relationship between the digest and another contract value.

Noctium aborts for identity public keys. A zero `r`, a zero `s` and an identity point at coordinate extraction return false, so a contract can handle the invalid signature itself. The two pinned Compact 0.38.0 vectors return false for zero `r` and abort for zero `s`.

Jubjub Schnorr hashes exactly `[R.x, R.y, key.x, key.y] ++ messageFields`. It reduces the resulting Native challenge modulo the Jubjub scalar order, then checks `[response]G = R + [challenge]key`. The response is a JubjubScalar and is not reduced: a value at or above the order is refused, so one signature has one encoding. Compact 0.38.0 reduces a Field response and accepts up to eight encodings. The 1024-field message vector and the four affine coordinates share one native hash instruction with up to 1028 operands. Identity public keys abort. Identity announcements are permitted. A mismatched equation returns false. A pairwise hash chain or byte-message encoding defines a different protocol.

Ed25519 checks `[S]G = R + [SHA512(encode(R) || encode(key) || message)]key`, reducing the SHA-512 output into the scalar field. The point encodings are canonical compressed Edwards encodings. The target accepts messages of zero through 1024 bytes. Above 960 bytes the compiler gives one SHA-512 instruction three ordered fixed-byte atoms for R, the key and the message. Their binary encoding concatenates the bytes directly without padding, length tags or a message prehash. Typed points require prime-subgroup validity and typed S requires canonical scalar encoding. Identity public keys abort. An ordinary equation mismatch returns false. Import a signature's S through canonical typed input decoding. Reducing arbitrary signature bytes modulo the order loses the original encoding check.

Ethereum address derivation applies Keccak-256 to the two 32-byte big-endian affine coordinates `x || y`, without a SEC1 prefix, then returns the final 20 bytes. Identity keys abort.

Readable witness circuits also accept `secp256k1EthereumAddress(point)`. A
provider expression supplies one checked `Secp256k1Point`, and the circuit
rejects identity before encoding either coordinate. A result derived
from a private witness requires `disclose` at a public return. The ordinary
SignatureChecks route and readable route match pinned Compact 0.38.0/runtime
0.23.0 outputs for the generator, 2G and -2G. Checks compare 64-byte
big-endian coordinate preimages and exact 20-byte results. The selected-profile
native checker rejects identity and malformed SEC1 input. A native proof for
the readable route verifies the disclosed return and rejects an altered return
commitment.
[Lean source](../../tests/ReadableEthereumAddress.lean) · [Compact reference](../../tests/compact/readable-ethereum-address.mjs) · [Rust integration](../../runtime/tests/witness_control.rs)

A separate 122G case has a leading zero in its affine y coordinate. The
pinned Compact oracle keeps both coordinates at 32 big-endian bytes before
Keccak-256 and returns address `872917cec8992487651ee633dba73bd3a9dca309`.
Dropping the zero changes the address. Fresh ordinary and readable relations
match the oracle on Ledger 9 / ZKIR 3.2.1. The native check rejects a
noncanonical x coordinate and an invalid SEC1 prefix, keeps identity
rejection as a control and rejects altered transcript data.
[Ordinary source](../../tests/EthereumAddressZeroPrefix.lean) · [Native check](../../runtime/tests/ethereum_address_zero_prefix.rs)

The [pinned standard library](https://github.com/LFDT-Minokawa/compact/blob/d542da7d7b9ea109ecf73f44eca43e7bdeedcc56/compiler/ledger-10/standard-library.compact#L324) serves as the semantic reference. The MIT implementation does not copy their Apache-2.0 source. Ed25519's published vector and encoding rules come from [RFC 8032](https://www.rfc-editor.org/rfc/rfc8032.html#section-7.1).

## Focused evidence

[Source fixture](../../tests/SignatureChecks.lean), [native runtime case](../../runtime/tests/signature_helpers.rs), [retained artifacts](../../runtime/tests/fixtures/signature-helpers/321), [issue 82](https://github.com/awjreynolds/noctium/issues/82).

The Source fixture exercises every helper, explicit disclosure, wrong-curve rejection and the Ed25519 message cap. The native case uses RustCrypto's secp256k1 prehash fixture, its P-256 FIPS 186-4 CAVP fixture, RFC 8032's empty-message Ed25519 vector and the Ethereum address for private key 1. The Jubjub case independently constructs a signature with native group arithmetic and the pinned native transient hash. Altered digest/message values, precondition failures and tampered native witness values receive focused checks through the same Rust `prepare` and native `check` route. Issue 982 adds Compact-matched Ethereum address vectors for the generator, 2G and -2G in both the ordinary SignatureChecks relation and the readable witness route. The readable k14 native proof binds the public address return and rejects an altered return commitment.

These checks establish the listed vectors, routes and selected-profile proof binding. They do not establish cryptographic security, complete Compact equivalence or compiler preservation. Broader assurance remains tracked in issues [21](https://github.com/awjreynolds/noctium/issues/21) and [23](https://github.com/awjreynolds/noctium/issues/23).

The focused native cases cover a valid identity-announcement Schnorr signature, and the false result of ECDSA for a computed identity, zero `r` and zero `s`. The ordinary fixture uses re-exported Source artifacts.

Set `NOCTIUM_COMPACTC` to Compact 0.38.0, `NOCTIUM_COMPACT_RUNTIME` to the installed Compact runtime 0.23.0 package directory, and `NOCTIUM_SRS_DIRECTORY` to the directory containing the selected-profile k14 SRS. Then run:

```sh
mkdir -p build/experiments
SCRATCH=$(mktemp -d "$PWD/build/experiments/982-address.XXXXXX")
trap 'rm -rf "$SCRATCH"' EXIT
ARTIFACTS="$SCRATCH/noctium"
COMPACT_RESULTS="$SCRATCH/compact.json"
lake exe noctium compile tests/ReadableEthereumAddress.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json --output "$ARTIFACTS"
node tests/compact/readable-ethereum-address.mjs \
  "$NOCTIUM_COMPACTC" "$NOCTIUM_COMPACT_RUNTIME" "$COMPACT_RESULTS"
NOCTIUM_ETHEREUM_ADDRESS_COMPACT_RESULTS="$COMPACT_RESULTS" \
  cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
  --test signature_helpers \
  ordinary_ethereum_address_matches_pinned_compact_and_checks_typed_boundary -- --ignored
NOCTIUM_ETHEREUM_ADDRESS_DIR="$ARTIFACTS" \
NOCTIUM_ETHEREUM_ADDRESS_COMPACT_RESULTS="$COMPACT_RESULTS" \
NOCTIUM_ETHEREUM_ADDRESS_PROOF_PARAMETERS="$NOCTIUM_SRS_DIRECTORY/bls_midnight_2p14" \
NOCTIUM_ETHEREUM_ADDRESS_PROOF_PARAMETERS_SHA256=fc253016885ec830e97808c9ec920bb5cab5c21af590380a6cb5eb0538e2b244 \
  cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
  --test witness_control \
  readable_ethereum_address_matches_compact_and_binds_a_native_proof -- --ignored
```
