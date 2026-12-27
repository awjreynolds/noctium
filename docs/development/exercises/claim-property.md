# Engineer A: a property of the private claim

Exercise name: `claim-property`. Read the [session rules](README.md) first.

[`PrivateClaim.claim`](../../../examples/PrivateClaim.lean) lets the holder of
a secret claim once per campaign and records a public nullifier in the `spent`
map. Its existing [specification](../../../proofs/PrivateClaimVerification.lean)
describes one call. You add a property about earlier claims.

## 1. State the property

In `ClaimProperty.lean`, replace `True` in `postcondition` with this property:

> After a successful claim, every nullifier recorded before is still recorded
> with the same value. The accepted root and the campaign have not changed.

The three theorems below `policy` are examples your definition must satisfy. One
of them swaps the order of the stored entries.

## 2. Prove it

Prove the three examples, then `functional`. The existing theorem
`PrivateClaimVerification.functional` covers the same operation, and you may use it.
No theorem covers the constructor.

## 3. Diagnose a failed obligation

`eagerPolicy` is a colleague's proposal for the same operation. The existing
proof does not fit it. Run `compile`, load the search path as
[described](README.md#commands), then ask why:

```sh
noctium proof check ClaimProperty PrivateClaim.claim \
  ClaimProperty.eagerPolicy functional \
  Noctium.PrivateClaimVerification.functional
noctium proof scaffold ClaimProperty PrivateClaim.claim \
  ClaimProperty.eagerPolicy functional
```

The first command must fail. Its output prints two propositions. The second
command prints the obligation with one bullet per clause. Find the clause which is
false. In your record, name it, describe a state which breaks it, and say which
part of the output helped. Then prove `eager_refuted`.

## Finish

Run `check` and complete your [record](README.md#what-to-record).
