# Two-code release: what we claim
AI drafted the rules below. The maintainer accepted them on 29 December 2026, before the contract was written. AI then wrote the contract, the formal rules and the proofs. Only the rules are accepted. The rest of this page has the form of the [claim of the emergency stop](../EitherKey/CLAIM.md), as the maintainer asked on 30 December 2026.

Something is released only when two different secret codes have both been used to approve it. One exact file: `TwoCodeRelease.approve.zkir`, 16,173 bytes, SHA-256 846727d8bd91d9b7001d09ac8e0ce1b911a5060ae98a03faca55165fdb7499e1, for Ledger 10.1.0.0-rc.2. Noctium commit 350aa072b.

The plan is that two people each hold one code. The contract sees codes, not people: one person who holds both codes can release alone.

## The rules, as accepted on 29 December 2026
1. The contract stores only the fingerprints (hashes) of code A and code B, and for each of the two whether it is approved. At the start neither is approved. The two fingerprints never change.
2. The two fingerprints must be different. Installing the contract with two equal fingerprints is refused.
3. There is one action: approve. It is allowed exactly when the fingerprint of the code given equals A and A is not approved yet, or equals B and B is not approved yet. Who sends it does not matter.
4. A successful approval marks only that code's fingerprint as approved and changes nothing else. It answers "true" if both are now approved, and "false" if the other one is still missing.
5. The contract counts as released exactly when both fingerprints are approved. So it is never released with only one of the two codes, in whatever order and however often people call it.
6. An approval cannot be taken back. A refused call changes nothing.
7. Nobody can change or replace the installed contract. There is no key for it.

## What carries each sentence
"Source" is the contract as written. "Circuit" is the exact file above. "History" is a proof about every series of successful and refused calls, one after another, that starts from the state a successful constructor makes. All three are proofs in our model of Midnight. The proofs about calls use one fixed setting: Midnight's field and a hash, without a sender, a time or balances. The proof about the constructor holds in every setting. "Nothing yet" means that we have not checked it.

| Sentence | Carried by |
| --- | --- |
| 1. Stores only these four | source |
| 1. Neither is approved at the start | source, for the constructor; nothing yet, for an installed contract |
| 1. Fingerprints never change | source and circuit: no successful approval changes them, when they differ |
| 2. Equal fingerprints are refused | source, for the constructor; nothing yet, for what a ledger accepts |
| 3. One action | source; nothing yet, for what is installed |
| 3. Allowed exactly when; no matter who | source and circuit, when the fingerprints differ, in the fixed setting. The contract reads no sender; that every other setting gives the same result is not proved yet ([#2816](https://github.com/awjreynolds/noctium/issues/2816)) |
| 4. What a successful approval does, and its answer | source and circuit, when the fingerprints differ |
| 5. Released only after two different codes | history |
| 6. An approval stays | source, circuit and history |
| 6. A refused call changes nothing | source only |
| 7. Nobody can replace it | nothing yet: it depends on an installation without a key |

The formal rules do not themselves tie the circuit file to this contract: they say something about the source and something about the file. A separate theorem does it, `TwoPersonBlind.checked` in [TwoPersonBlindCircuit.lean](../../proofs/TwoPersonBlindCircuit.lean). There Lean's kernel compares our file with this contract, and `TwoPersonBlind.exactCall` follows from it. [#2816](https://github.com/awjreynolds/noctium/issues/2816) puts this into the rules, together with every setting for rule 3.

The circuit proof also says, for one fixed hash function and two different fingerprints: the public reads and writes of a successful approval depend only on the state before it and on which fingerprint is approved.

The formal rules are in [TwoPersonRules.lean](../../proofs/TwoPersonRules.lean). They got their form after the maintainer accepted the plain rules and before the contract was written. Later only names of our circuit model changed in them. The maintainer did not accept the formal text.

## What was tested, not proved
- A second proof checker, by other authors, accepted the proof of this commit, with the two theorems about histories.
- Eight changed versions of the contract or its circuit were tried, each alone, for example one where a single code releases. In each, a step of the proof failed. This was done on earlier commits, with the same circuit file as the starting point.
- A second program, which uses no code of our compiler or runtime, ran this exact file with code A, code B and a wrong code in all four states. Put together in every order of up to six calls, the answers give a release only after both codes.
- This contract was never installed on a network, and no real proof was made for it.

## What you trust
That our model means what Midnight does. Midnight's hash, proof system, keys, ledger and network. That Midnight's proof hides the codes. The two proof checkers.

## What is not promised
- That two different people approved. Two different codes were used, no more.
- Everybody can see which of the two is approved. That is intended: the codes stay secret, the approvals do not.
- Codes must be 32 random bytes. A short code can be guessed. A stolen code works. So does any other code with one of the two fingerprints.
- If one code is lost before it was used, the contract can never be released, unless another code has the same fingerprint.
- The contract does not check that anybody has a code for the two fingerprints it is given.
- Only the constructor refuses two equal fingerprints. No later call checks it again. If a ledger held two equal ones, one code would release alone.
- The sender, the time, the fee and failed attempts can be visible. A valid call may not get through.
- It releases no money and controls no other contract. Nothing is claimed for another contract or for a public network. It is a demonstration.
