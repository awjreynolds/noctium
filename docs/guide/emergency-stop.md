# Emergency stop with two codes

EitherKey is a demonstration for Midnight. AI drafted the rules and the contract. The maintainer accepted the rules afterwards. That was on 29 December 2026. The formal fourth rule was changed that day with the maintainer's approval. The contract also meets the earlier, stricter form.

## What the contract promises

These are the [accepted rules](../../examples/EitherKey/CLAIM.md), quoted unchanged. Lean is the language used to write the contract and check its mathematical proofs. A theorem is a statement with a proof checked by Lean. The names beside each rule link to the actual statements.

> 1. The contract stores only the fingerprints (hashes) of code A and code B, and whether it is stopped. It starts running. The two fingerprints never change.

Source: [`EitherKeyRules.Interface`](../../proofs/EitherKeyRules.lean) describes the three cells, [`EitherKeySource.interface`](../../proofs/EitherKeySource.lean) proves the layout, and [`EitherKeySource.first_state`](../../proofs/EitherKeySource.lean) proves the starting state. Circuit: [`EitherKeyProof.one_outcome_per_code`](../../proofs/EitherKeyProof.lean) gives a final state that keeps A and B. A network readback checks the actual first state.

> 2. There is one action: stop. It is allowed exactly when the contract is still running and the fingerprint of the code given equals A or B. Either code is enough. Who sends it does not matter.

Source: [`EitherKeySource.interface`](../../proofs/EitherKeySource.lean) and [`EitherKeySource.source_rules`](../../proofs/EitherKeySource.lean) establish the one entry and the acceptance rule [`EitherKeyRules.SourceAccepts`](../../proofs/EitherKeyRules.lean). Circuit: [`EitherKeyProof.one_outcome_per_code`](../../proofs/EitherKeyProof.lean). Changing the sender leaves source acceptance unchanged. The circuit takes no sender. The network check reads back the installed operation.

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

Source means the written contract and its modeled execution, including constructor, success and refusal. That is where the source proof ends. The circuit proof checks the instructions decoded from the exact compiled file `EitherKey.stop.zkir`, 13,698 bytes, Ledger 10.1.0.0-rc.2, SHA-256 `7a2d931e9de573c64bdc3362810933fc3baa8334b49feab2a2e64163624e96d2`. [`EitherKeyKernel.checked`](../../proofs/EitherKeyKernel.lean) is the check that matches the typed stop entry to those exact circuit bytes. [`EitherKeyCircuit.circuit_rules`](../../proofs/EitherKeyCircuit.lean) uses that match and source acceptance to prove the circuit rules.

The ledger plan is a second file, `EitherKey.stop.impact.json`, 3,978 bytes. It lists the ledger instructions of a stop. [`EitherKeyPlan.file_is_the_plan_of_stop`](../../proofs/EitherKeyPlan.lean) proves two things. The file holds exactly the twelve instructions, the reads, the tests and the return that the compiler makes from the typed `stop`. Its ten other fields, such as the names, the starting state and the target versions, are those of the contract and our target, and there is no further field. Some things stay outside this proof:

- The proof does not see spaces or the order of the fields. An ordinary Lean program, not a proof, compares every byte of the file with what the compiler writes.
- For the state and the constructor, the proof uses the compiler's own functions to say what the contract asks for. A mistake in them would be on both sides.
- The proof trusts our reader of the plan file.
- The proof does not show that the compiler's translation of `stop` into these instructions is right.

## Run and read the check

From the repository root, run `.lake/build/bin/noctium test examples/EitherKey` to test both codes, refusals and equal fingerprints with compiled replay.

From the repository root, with its development tools set up:

```sh
python3 -B scripts/check-emergency-stop.py --kernel
```

The command answers two questions. Is this the accepted emergency stop? Do its checks pass on this computer? First it compares the claim, the contract and the proof files with the [record of the stop](../development/stop-trace.json). Then it runs the proofs and prints one line for each of eight parts. On an Apple M3 Max it took 14 minutes, and its largest process used 8.2 GB of memory. On a Linux machine with four processors the first of its two runs took 25 minutes once and 36 another time.

Without `--kernel` it leaves out the two theorems about the compiled files. The kernel is the small part of Lean that checks proofs. The command then ends with exit status 2, so nobody can take it for a complete check.

| Part | What `passed` says |
| --- | --- |
| `source theorem` | The contract as written follows the source rules. |
| `only-A refusal` | A version that accepts only code A breaks rule 2. |
| `repeat refusal` | A version that stops twice breaks rule 3. |
| `public-read leak refusal` | A version that reads one more cell for code A shows which code was used. |
| `exact circuit` | The compiler wrote the exact file that the claim names. |
| `circuit theorem` | The rules hold for that file, in our model. |
| `plan comparison` | Each byte of the ledger plan file is the one that the compiler writes for this contract. The file is the one that ran on the local network. |
| `plan theorem` | The plan file holds the instructions of the typed `stop` and the other fields of the contract. Sixteen changed files are refused. |

| You see | It means |
| --- | --- |
| eight times `passed`, exit status 0 | Everything ran and passed. |
| `did not run` | Nothing is known about this part. It is not a pass. |
| `failed:` after a part | The rest of the line is what stood in place of the expected line. It can come from the checker itself, not only from Lean. |
| `changed since the record of the stop:` and a file | You have another version of this file. The claim is not about it. |
| `accepted circuit digest mismatch` | The circuit bytes rebuilt from the proof files disagree with the claim. The replay did not start. |
| `replay exit` | The first error of the run follows. |
| `replay timed out` | Your computer needed more time. This is no fault of the stop. Each of the two runs may take 90 minutes. Give more with `--timeout SECONDS`. |

The contract itself has two refusals: `already stopped` and `wrong code`. Both are correct behavior.

## What was tested, not proved

A test gave 5,329 changed values of this circuit to Midnight's constraints and to our model. They gave the same answer each time. With the five unchanged calls and 8,145 calls of a comparison contract, that makes 13,479.

The constraints accepted 41 of the changes. All 41 change a public value: 10 for code A, 10 for code B, 1 for the stopped contract and 20 for equal fingerprints. Our model of the ledger refuses each of them.

An independent program read [this record](../development/either-key-hostile.json) once, from the circuit alone, and [the record of the live run](../development/stop-trace.json) once. It found no contradiction ([values](https://github.com/awjreynolds/noctium/pull/2767), [run](https://github.com/awjreynolds/noctium/pull/2768)). The claim came first, then the changed values, then the live run. One point stays open: for eight refusals of `%v76` the circuit does not show why Midnight names row 136.

## What nobody has proved

The proof does not establish that Midnight's real ledger, hash, proof system or network behaves exactly like the model. The recorded tests used the same circuit file, but the local network ran rc.0, not rc.2. Two public values binding a proof to a call were not compared. Code secrecy relies on Midnight; sender, time, fees and failures can still be visible. A valid call may not get through. Use two random 32-byte codes. Stolen or guessed codes work, and lost codes cannot be replaced. Nothing is claimed for another contract or a public network.
