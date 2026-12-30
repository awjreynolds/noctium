# EitherKey: what we claim
Accepted by Adam on 29 December 2026.

An emergency stop with two recovery codes. One exact file: `EitherKey.stop.zkir`, 13,698 bytes, SHA-256 7a2d931e9de573c64bdc3362810933fc3baa8334b49feab2a2e64163624e96d2, for Ledger 10.1.0.0-rc.2. Noctium commit 612bbf56d.

## The rules, as accepted on 29 December 2026
1. The contract stores only the fingerprints (hashes) of code A and code B, and whether it is stopped. It starts running. The two fingerprints never change.
2. There is one action: stop. It is allowed exactly when the contract is still running and the fingerprint of the code given equals A or B. Either code is enough. Who sends it does not matter.
3. A successful stop stops the contract, answers "true" and changes nothing else. A second stop is refused. A refused call changes nothing in the contract.
4. What the contract reads and writes in public during a successful stop does not depend on which of the two codes was used.
5. Nobody can change or replace the installed contract. There is no key for it.

## What carries each sentence
"Source" is the contract as written. "Circuit" is the exact file above. Both are proofs in our model of Midnight. "Network" is a check that reads the installed contract back; it is not a proof.

| Sentence | Carried by |
| --- | --- |
| 1. Stores only these three | source |
| 1. Starts running | source, for the constructor; network, for the first state |
| 1. Fingerprints never change | circuit: no successful stop changes them |
| 2. One action | source; network, for what is installed |
| 2. Allowed exactly when; either code; no matter who | source and circuit |
| 3. What a successful stop does; no second stop | source and circuit |
| 3. A refused call changes nothing | source only |
| 4. Same public reads and writes | circuit |
| 5. Nobody can replace it | network only |

The formal rule 4 was changed on 29 December, after the contract was written, with the owner's approval. The contract also meets the stricter form fixed before.

## What was tested, not proved
- Two real proofs in each of two start states for this contract: the public reads and instructions equal the model. Two other public values, which bind the proof to its call, were not compared.
- On a local test network, each code stopped a fresh contract. A second stop that was already prepared was rejected. That network ran Ledger 10.1.0.0-rc.0; the same calls were also checked with the rc.2 library, not on an rc.2 network.
- 5,329 changed values for this contract were put before Midnight's circuit checks and our model (13,479 cases together with the comparison contract). No difference was found. Helper values inside the hash were not searched.
- A second proof checker, by other authors, accepted the proof of this commit.

The network run and the false values were made on earlier commits, with the same file.

## What you trust
That our model means what Midnight does. Midnight's hash, proof system, keys, ledger and network. That Midnight's proof hides the code. The two proof checkers.

## What is not promised
- Codes must be 32 random bytes. A short code can be guessed. A stolen code works. So does any other code with one of the two fingerprints.
- A lost code cannot be replaced. If both codes are lost, nobody can make a new stop, so a contract that is still running stays running. A stop that was sent before can still arrive.
- The sender, the time, the fee and failed attempts can be visible. A valid call may not get through.
- The contract does not check the two fingerprints it is given. If they are equal, only one code works. If nobody has a code for them, nobody can stop the contract.
- Nothing is claimed for another contract or for a public network. It is a demonstration.

---

Note of 29 December 2026, not part of the accepted text above: The row decoder and row meaning behind the circuit rules were replaced after 612bbf56d. For this exact file Lean proved that the rules before and after are equivalent. The source side was compared by text, not by proof; its rules are proved again on this commit.

Note of 30 December 2026: the sentence about the two fingerprints under 'What is not promised' was added with the maintainer's approval. The rules and the file did not change.

Note of 30 December 2026: AI drafted these rules and wrote the contract on 29 December 2026. The maintainer accepted the rules afterwards, on the same day.
