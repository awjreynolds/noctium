# Engineer B: a property of the eligibility registry

Exercise name: `registry-property`. Read the [session rules](README.md) first.

[`EligibilityRegistry.authorize`](../../../examples/EligibilityEscrowComposition.lean)
accepts one private credential for one beneficiary and marks the registry used.
Its existing [specification](../../../proofs/EligibilityRegistryVerification.lean)
describes one call. You add a property about every later call.

## 1. State the property

In `RegistryProperty.lean`, replace `True` in `postcondition` with this property:

> After a successful authorization, no later request can succeed from the
> resulting state. This holds for every well-formed beneficiary, tag and
> credential, not only the ones just used.

"Well-formed" is `Canonical` in the existing specification. The two theorems
below `policy` are examples your definition must satisfy.

## 2. Prove it

Prove both examples, then `functional`. The existing theorems
`EligibilityRegistryVerification.functional` and `authorize_iff` cover the same
operation, and you may use them.

## 3. Diagnose a failed obligation

`frozenPolicy` is a colleague's proposal for the same operation. The existing
proof does not fit it. Run `compile`, load the search path as
[described](README.md#commands), then ask why:

```sh
noctium proof check RegistryProperty EligibilityRegistry.authorize \
  RegistryProperty.frozenPolicy functional \
  Noctium.EligibilityRegistryVerification.functional
noctium proof scaffold RegistryProperty EligibilityRegistry.authorize \
  RegistryProperty.frozenPolicy functional
```

The first command must fail. Its output prints two propositions. The second
command prints the obligation with one bullet per clause. Find the clause which is
false. In your record, name it, describe a call which breaks it, and say which
part of the output helped. Then prove `frozen_refuted`.

## Finish

Run `check` and complete your [record](README.md#what-to-record).
