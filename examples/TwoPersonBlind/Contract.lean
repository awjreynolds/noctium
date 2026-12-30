import Noctium
open scoped Noctium

/-!
# Two-code release

A demonstration contract. It counts as released once two different secret codes, code A and code B,
have both been used to approve. The plan is that two people hold one code each.

## What the contract promises

1. It stores the fingerprints of code A and code B and, for each, whether it is approved. Nothing is
   approved at the start. The fingerprints never change: their cells are sealed.
2. The two fingerprints differ. Installation with two equal fingerprints is refused.
3. `approve` succeeds exactly when the fingerprint of the given code is one of the two and that one
   is not approved yet. The sender does not matter.
4. A successful `approve` marks that one fingerprint and changes nothing else. It returns `true` if
   both are now approved and `false` if the other one is missing.
5. The contract is released exactly when `approvedA` and `approvedB` are both true. One code alone,
   in any order and any number of calls, never releases it.
6. No call takes an approval back. A refused call changes nothing.

A fingerprint is Midnight's `persistentHash32` (SHA-256) of the 32 code bytes in their given order.

## What the person who installs it must do

- Choose each code as 32 random bytes and give each to one person. Pass only the fingerprints.
- Install with a locked maintenance authority. The rule that nobody can replace the contract depends
  on this step. It is a property of the installation, and this file cannot state or enforce it.
- Read the four cells after installation: the two intended fingerprints, which differ, and two
  `false` approvals. The refusal of equal fingerprints belongs to installation. No later call checks
  it again, and with two equal fingerprints one code would release alone.

## What it does not promise

- That two people approved. Whoever holds both codes can release alone.
- Secrecy about progress. Everybody sees which fingerprint is approved.
- Protection of a short or stolen code. A short code can be guessed from its fingerprint.
- Recovery. If a code is lost before its use, the contract can never be released.
- That a proof hides the code. This is trust in Midnight's proof system.
- Any effect elsewhere. It moves no money and controls no other contract.
-/

/-! The input of one approval. `code` holds the 32 secret bytes. It stays with the prover: the
transaction shows which fingerprint was approved, not the code. -/
noctium_circuit approvalInputs where
  private code : Bytes32
end

/-! The release contract. All four cells are public.

**State.** `fingerprintA` and `fingerprintB` are fixed at installation. `approvedA` and `approvedB`
start as `false` and can only become `true`. The contract is released when both are `true`.

**Installation.** Takes the two fingerprints, A first. Refuses two equal fingerprints.

**`approve`.** Takes one private code. Returns `released`, which is `true` when both fingerprints
are approved after this call. It refuses, without any change:
- `"unknown code"`: the fingerprint of the code is neither A nor B;
- `"already approved"`: the fingerprint is A or B, and it was approved before.

Every successful call reads all four cells and writes both approval cells, so the public record of a
call depends only on the earlier state and on which fingerprint was approved. -/
noctium_contract TwoCodeRelease where
  sealed cell fingerprintA : Bytes32
  sealed cell fingerprintB : Bytes32
  cell approvedA : Bool
  cell approvedB : Bool
  constructor(codeHashA : Bytes32, codeHashB : Bytes32) where
    assert boolNot(eq(codeHashA, codeHashB)), "fingerprints are equal"
    initialize fingerprintA := codeHashA
    initialize fingerprintB := codeHashB
    initialize approvedA := false
    initialize approvedB := false
  end
  entry approve uses approvalInputs where
    read fingerprintA as expectedA
    read fingerprintB as expectedB
    read approvedA as earlierA
    read approvedB as earlierB
    let digest := persistentHash32(code)
    let isA := eq(digest, expectedA)
    let isB := eq(digest, expectedB)
    assert boolOr(isA, isB), "unknown code"
    let approvesA := boolAnd(isA, boolNot(earlierA))
    let approvesB := boolAnd(isB, boolNot(earlierB))
    assert boolOr(approvesA, approvesB), "already approved"
    let nowA := boolOr(earlierA, disclose(approvesA))
    let nowB := boolOr(earlierB, disclose(approvesB))
    write approvedA := nowA
    write approvedB := nowB
    return released : Bool := boolAnd(nowA, nowB)
  end
end

noctium_require_source_api "0.1.0"
noctium_require_target "midnight-ledger-10-zkir-4.0.0-rc.2"
