# Two-code release: what we claim
AI drafted the rules below. The maintainer accepted them on 29 December 2026, before the contract was written. AI then wrote the contract, the formal rules and the proofs. Only the rules are accepted. The rest of this page has the form of the [claim of the emergency stop](../EitherKey/CLAIM.md), as the maintainer asked on 30 December 2026.

Something is released only when two different secret codes have both been used to approve it. One exact file: `TwoCodeRelease.approve.zkir`, 16,173 bytes, SHA-256 846727d8bd91d9b7001d09ac8e0ce1b911a5060ae98a03faca55165fdb7499e1, for Ledger 10.1.0.0-rc.2. Noctium commit 5e3065b52.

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
"Source" is the contract as written. "Circuit" is the exact file above. "History" is a proof about every series of successful and refused calls, one after another, that starts from the state a successful constructor makes. All three are proofs in our model of Midnight. The proofs about the source hold in every setting: Midnight's field and the hash are fixed, and the sender, the time and the balances are free. In a history each call has its own setting. A circuit run in our model does not read a sender, a time or balances. "Nothing yet" means that we have not checked it.

| Sentence | Carried by |
| --- | --- |
| 1. Stores only these four | source |
| 1. Neither is approved at the start | source, for the constructor; one local run, for an installed contract |
| 1. Fingerprints never change | source and circuit: no successful approval changes them, when they differ |
| 2. Equal fingerprints are refused | source, for the constructor; nothing yet, for what a ledger accepts |
| 3. One action | source; one local run, for what is installed |
| 3. Allowed exactly when; no matter who | source, proved in every setting, and circuit, when the fingerprints differ |
| 4. What a successful approval does, and its answer | source and circuit, when the fingerprints differ |
| 5. Released only after two different codes | history |
| 6. An approval stays | source, circuit and history |
| 6. A refused call changes nothing | source only |
| 7. Nobody can replace it | not proved: it depends on an installation without a key. The local run had none |

The formal rules also tie the circuit file to this contract: both have the same outcomes. An outcome is the inputs and public reads of a call, the state after it, its events and its answer. This rule alone does not see a public write that the same call overwrites. For our own file, `TwoPersonBlind.checked` in [TwoPersonBlindCircuit.lean](../../proofs/TwoPersonBlindCircuit.lean) closes that gap: there Lean's kernel compares the whole file with this contract.

The circuit proof also says, for one fixed hash function and two different fingerprints: the public reads and writes of a successful approval depend only on the state before it and on which fingerprint is approved.

The formal rules are in [TwoPersonRules.lean](../../proofs/TwoPersonRules.lean). They got their form after the maintainer accepted the plain rules and before the contract was written. On 30 December 2026 they became stronger: every setting, and the tie between circuit file and contract. The plain rules did not change. The maintainer did not accept the formal text.

## What was tested, not proved
- A second proof checker, by other authors, accepted the proof of this commit, with the two theorems about histories.
- Eight changed versions of the contract or its circuit were tried, each alone, for example one where a single code releases. In each, a step of the proof failed. This was done on earlier commits, with the same circuit file as the starting point.
- Two wrong contracts pass the earlier formal rules together with our circuit file, and fail the present ones. One refuses every named sender. The other reads one cell once more, so the file is not its own.
- A second program, which uses no code of our compiler or runtime, ran this exact file with code A, code B and a wrong code in all four states. Put together in every order of up to six calls, the answers give a release only after both codes.
- This exact file was installed twice on a local Midnight node on 30 December 2026, once for each order of the codes ([record](../../docs/development/release-trace.json)). It was released after the second code, not after the first. The node refused each late call. No wrong code reached the node. That node runs ledger 10.1.0.0-rc.0, not the target. One run shows that it worked once. The contract was never installed on a public network.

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
