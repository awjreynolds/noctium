# Emergency stop with two codes

EitherKey is a demonstration for Midnight. AI drafted the rules and the contract. Adam accepted the rules afterwards. That was on 29 December 2026. The formal fourth rule was changed that day with the owner's approval. The contract also meets the earlier, stricter form.

## What the contract promises

These are the [accepted rules](../../examples/EitherKey/CLAIM.md), quoted unchanged. Lean is the language used to write the contract and check its mathematical proofs. A theorem is a statement with a proof checked by Lean. The names beside each rule link to the actual statements.

> 1. The contract stores only the fingerprints (hashes) of code A and code B, and whether it is stopped. It starts running. The two fingerprints never change.

Source: [`EitherKeyRules.Interface`](../../proofs/EitherKeyRules.lean) describes the three cells, [`EitherKeySource.interface`](../../proofs/EitherKeySource.lean) proves the layout, and [`EitherKeySource.first_state`](../../proofs/EitherKeySource.lean) proves the starting state. Circuit: [`EitherKeyProof.one_outcome_per_code`](../../proofs/EitherKeyProof.lean) gives a final state that keeps A and B. A network readback checks the actual first state.

> 2. There is one action: stop. It is allowed exactly when the contract is still running and the fingerprint of the code given equals A or B. Either code is enough. Who sends it does not matter.

Source: [`EitherKeySource.interface`](../../proofs/EitherKeySource.lean) and [`EitherKeySource.source_rules`](../../proofs/EitherKeySource.lean) establish the one entry and the acceptance rule [`EitherKeyRules.SourceAccepts`](../../proofs/EitherKeyRules.lean). Circuit: [`EitherKeyProof.one_outcome_per_code`](../../proofs/EitherKeyProof.lean). The models take a code, not a sender. The network check reads back the installed operation.

> 3. A successful stop stops the contract, answers "true" and changes nothing else. A second stop is refused. A refused call changes nothing in the contract.

Source: [`EitherKeySource.source_rules`](../../proofs/EitherKeySource.lean) proves [`EitherKeyRules.SourceSuccess`](../../proofs/EitherKeyRules.lean) and [`EitherKeyRules.SourceRefusal`](../../proofs/EitherKeyRules.lean). Circuit: [`EitherKeyProof.one_outcome_per_code`](../../proofs/EitherKeyProof.lean) requires a running state and returns true with only the stop flag changed. The proof of a refused call keeping its state covers the source model only.

> 4. What the contract reads and writes in public during a successful stop does not depend on which of the two codes was used.

Circuit: [`EitherKeyProof.rules_with_the_earlier_form`](../../proofs/EitherKeyProof.lean) proves [`EitherKeyRules.ViewDependsOnStateAlone`](../../proofs/EitherKeyRules.lean). The modeled public reads and instructions depend on the starting state alone.

> 5. Nobody can change or replace the installed contract. There is no key for it.

Network only, not a Lean theorem. The [localnet check](../../scripts/proofs/replay-either-key-localnet.sh) reads the finalized state and checks the empty maintenance committee. Its offline control refuses a deployment with one maintenance key. This is not a proof against every future replacement.

## Read the contract

From [Contract.lean](../../examples/EitherKey/Contract.lean):

```lean
import Noctium
open scoped Noctium

noctium_circuit stopInputs where
  private code : Bytes32
end

noctium_contract EitherKey where
  sealed cell A : Bytes32
  sealed cell B : Bytes32
  cell stopped : Bool
  constructor(hashA : Bytes32, hashB : Bytes32) where
    initialize A := hashA
    initialize B := hashB
    initialize stopped := false
  end
  entry stop uses stopInputs where
    read A as a
    read B as b
    read stopped as already
    assert boolNot(already), "already stopped"
    assert boolOr(eq(persistentHash32(code), a), eq(persistentHash32(code), b)), "wrong code"
    write stopped := true
    return done : Bool := true
  end
end
```

- The import and scope make the contract language available. `private code` takes a secret of 32 bytes, not a public argument.
- The sealed cells A and B hold fingerprints. The Boolean cell holds the stop flag (true or false). The constructor runs at creation: its three initialize lines store both fingerprints and start running.
- The single entry `stop` reads A, B and the flag in the same order. The first assertion refuses a repeat. The second hashes the code and accepts either fingerprint. There is no caller check.
- Only `stopped` is written. The return line answers true. The source has no maintenance action, but only the network check inspects the installed maintenance authority, which controls changes to the contract.

## What the proof checks

Source means the written contract and its modeled execution, including constructor, success and refusal. That is where the source proof ends. The circuit proof checks the instructions decoded from the exact compiled file `EitherKey.stop.zkir`, 13,698 bytes, Ledger 10.1.0.0-rc.2, SHA-256 `7a2d931e9de573c64bdc3362810933fc3baa8334b49feab2a2e64163624e96d2`. [`EitherKeyKernel.checked`](../../proofs/EitherKeyKernel.lean) is the check that matches the typed stop entry to those exact circuit bytes. [`EitherKeyCircuit.circuit_rules`](../../proofs/EitherKeyCircuit.lean) uses that match and source acceptance to prove the circuit rules. The ledger plan file is not compared yet. That file is `EitherKey.stop.impact.json` (#2709).

## Run and read the checks

From the repository root, with its development tools set up:

```sh
bash scripts/proofs/replay-either-key.sh
bash scripts/proofs/replay-either-key.sh --kernel
```

The first command checks the emitted bytes and source rules, and compares the model with native public fields. It explicitly skips the kernel proofs. The kernel is the small part of Lean that checks proofs. Pass `--kernel` to check the circuit rules and run the additional refusal checks too.

On an Apple M3 Max, the second command took 11 minutes. Three of them built the Rust programs. Its largest process used 8.2 GB of memory.

A complete run ends with exit status 0. With `--kernel`, its last line is `PASS with renewed digests the host loads the changed circuit; its call fails`. Read another ending like this:

| You see | It means |
| --- | --- |
| `NOT RUN: the kernel proofs of the EitherKey file.` | You left out `--kernel`. The circuit rules were not checked. |
| `error:` after the name of a Lean file | That proof does not fit the contract or the compiler that you have. |
| `the signed claim names the file … found …` | The compiler wrote another circuit file. The claim is not about that file. |
| `the literal differs from the file at byte …` | The proofs are about other bytes than the compiler wrote. |

The contract itself has two refusals: `already stopped` and `wrong code`. Both are correct behavior.

In the deliberate changed-circuit test, the stale digest is refused first. Renewing the digest lets the host load the file, but the call fails. Lean also refuses the changed file itself. That is why a matching digest alone is not a proof.

## What nobody has proved

The proof does not establish that Midnight's real ledger, hash, proof system or network behaves exactly like the model. The recorded tests used the same circuit file, but the local network ran rc.0, not rc.2. Two public values binding a proof to a call were not compared. Code secrecy relies on Midnight; sender, time, fees and failures can still be visible. A valid call may not get through. Use two random 32-byte codes. Stolen or guessed codes work, and lost codes cannot be replaced. Nothing is claimed for another contract or a public network.
