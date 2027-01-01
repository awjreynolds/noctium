# Random contracts

Most tested contracts were written by us, so they test what we thought of. This page describes a generator of small random contracts that looks for wrong compilation. It is a test. It proves nothing about a contract.

## What exists and is used again

| Part | Used for |
| --- | --- |
| [`Surface.Form`](../../Noctium/Frontend/Surface/Tree.lean) | The expression tree. The generator builds values of it, and a printer writes them as source text. |
| `#noctium_compile_target` | The ordinary compiler, from text to the two files |
| [`Noctium.Testing`](../../Noctium/Testing.lean) | The Lean meaning of a call, and the changed inputs and states of a call |
| [`noctium-replay`](../../runtime/src/bin/noctium-replay.rs) | The judge |

## Generate

Each random decision is a number below a bound. The seed fixes the numbers, and the numbers fix the contract. A number of zero is always the simplest decision.

A value carries its Noctium type in its Lean type, and tuples, vectors, folds, Maybe and Either take only the element types that the readable syntax supports. So Lean refuses a construction in the generator that breaks these rules. This is no proof that every generated text is valid: ranges, disclosure and conditions that can never hold are left to the compiler. A value also knows whether it holds a private input. It is disclosed before it reaches state, control or a result. When the compiler refuses a generated contract, the run counts the refusal with its message, and the short run expects exactly the refusals that are recorded for its seeds.

A contract has up to four mutable state fields, one or two entries and sometimes a constructor, a ledger function or an ordinary function. Both syntaxes of a circuit occur, the readable one also with an `if` statement. Half of the contracts, including those with an ordinary function, declare one or two named UInt types. Their inputs, locals and conditions use them where the language allows a named type: in casts, arithmetic, comparisons, `select` and `let`.

Every equality site chooses between `==` and `!=`. Entries also draw zero, one or two emissions, each direct or guarded. The standard events are `ShieldedSpend` (one field), `Misc` (two) and `ShieldedBurn` (three). These choices use a separate random stream and share the recorded list of choices for shrinking.

After the existing draws, a contract without a record cell or constructor sometimes gains one or two sealed Native cells. A constructor sets each from a constant or an argument. The generator checks each deployment against those choices. Entries read the cells, sometimes reject zero and return each value directly or plus one. The short run counts sealed reads in pruned entries with an accepted call.

The generator also writes down what its text means: values, guards, branches, loops and state, in [Meaning.lean](../../tests/RandomContracts/Meaning.lean) and [World.lean](../../tests/RandomContracts/World.lean). This meaning shares no code with the front end. It is needed because the Lean meaning of a contract starts after the front end. A front end that reads `<=` as `<` gives a wrong contract, and its circuit agrees with it.

Calls come from the compiled contract, not from the generator: starting states and inputs at 0, 1, the maximum, one below it, the field modulus minus one, and the numbers that the source text names.

## Judge

For each call these results must agree on acceptance, outputs and new state:

1. The meaning of the text, where it is known.
2. The Lean meaning of the entry.
3. The circuit file, checked by Midnight's `zkir` crate with the honest witness.
4. The ledger instructions, run by Midnight's `onchain-runtime` crate.

The host builds the witness and the instructions from the plan file. That part is our code. So `noctium-replay` also reads the instructions back from the public fields that the circuit computed and runs those.

For each refused call the record also holds the reason that the Lean meaning gives, the text of a failed private assertion, and the next stop when that assertion is left out. The host may refuse only for the recorded cause. A limit, a wrong or missing answer, or another text is a disagreement.

For each accepted random call, Lean records the events appended since the starting state. Replay compares the list with the VM log in order, including accepted changes to arguments and state. Each version 1 tag identifies the event name and ordered field layout. Replay checks the byte width and the complete payload, including trailing zeroes. An empty list requires an empty log.

The generator samples up to four accepted and four refused calls per entry. Every sampled call goes to the judge, also when the entry has no accepted call. The run fails when an entry was never replayed, when Lean could not record a call, when a change was accepted and not judged, and when the judge stops without an answer. A complaint about the text hides none of these.

The report counts refusals by the host, circuit and ledger VM separately. Host refusals stop before the circuit. For counter overflow and a missing parent during nested size or removal, Lean records the operation, field and occurrence. Replay prepares the call up to that operation, as a caller does, and runs the plan's ledger instructions in the pinned VM. It prepares no later operation, because one of those can fail for a reason of its own. Only a matching VM error at the recorded operation satisfies the ledger refusal. Those calls stop before the circuit, so they do not count toward circuit coverage.

A refusal with a name that only the compiler makes, such as `$evaluated`, counts as an internal failure.

The run measures the memory of each Lean process every half second and stops a process that holds more than 3000 MB. It can hold more between two measurements, so this is not a hard limit. Lean's own option `-M` does not replace the measurement, because only the kernel checks it.

When a process is stopped or dies, its finished results count. The first contract without a result then runs once more in a process of its own. It is named as a crash only when it gives no result there either. The run goes on with the next contract.

Agreement does not show that a circuit is constrained. For accepted calls the judge also changes each public field, each ledger read and each input, also to one above the maximum. The first accepted call of an entry carries changed calls from Lean: one change of each argument alone, then a sample of 24 others. The judge fails when an argument got no other valid value, unless its type has only one. It accepts such a change only when the Lean meaning has a call with the same public result. A call that Lean refuses is offered to the circuit from an accepted call of the same entry, with the values that the ledger holds.

`check` of the `zkir` crate evaluates the rows. It makes no proof. A fault inside Midnight's own constraints stays unseen here.

## Shrink and keep

A failing contract is shrunk by its numbers: remove a range, or lower one number, and keep the change when the same kind of failure stays. The result is well typed again, because the same generator reads the numbers. The search stops after a minute. The text and its calls go to `tests/random-contracts/`, and the short run judges them each time. A contract there can name a planted fault. The run then also checks that the judge still finds that fault in it. Text, not the seed, is kept, because a change of the generator changes what a seed means. Each kept call has the outcome that the text means: refused or not, outputs and new state.

## Planted faults

[random_faults.py](../../scripts/random_faults.py) changes the compiled files as a wrong compiler would have written them, such as a lost range check or a raise that lowers. The short run plants each one, contract after contract, until a replay disagrees. Three event faults change both the plan and the circuit. They replace a nullifier, swap two emissions or drop one. Only a mismatch with the recorded event list counts for these faults. Three faults change only the private steps: one step instead of all, another assertion text, and no assertion text. Each must show in a call that the source refused. Two more faults change the record: another cause for the stop of the source, and another later stop. Each must show when preparation stops. A crash of the judge finds nothing. A fault that is never found fails the run.

`expected.json` holds the number of seeds, the least coverage and the known errors. A known error is named by its contract and by a digest of its message. It may disappear. Another contract or another message fails the run. A disagreement with the pinned code can not be recorded as known.

## Report

Each run counts the grammar forms, the ZKIR instructions and the plan operations that it reached, and names the ones it never reached. The inventory of forms comes from the Lean grammar, so a new form shows up as never reached.

## Outside the generator

- Curves, signatures, Poseidon, SHA-512 and Keccak: the Lean meaning needs an oracle for them, and `Noctium.Testing` has none.
- Tokens, coins, contract calls, block time, caller: the judge runs a call without that context.
- Merkle trees: `noctium-replay` refuses their state.

## Run

```sh
python3 scripts/random-contracts.py
python3 scripts/random-contracts.py --seed 1 --count 2000
python3 scripts/random-contracts.py --seed 17 --count 1 --shrink build/short
```

The first command is the short run with fixed seeds. `scripts/check-random-contracts.sh` builds the judge and starts it. No pull request and no schedule runs it: it is a required local step before a batch is joined, and a person can start it in `conformance.yml`.

The [hosted run](../development/long-checks.md) 52702140667 at commit fc9cd706f judged the 2,400 seeds from 1001 to 3400 on Linux with zero failures: 2,223 contracts compiled, 177 were refused by the compiler, 6,095 calls were accepted and 5,908 refused. Limit: 775 of the 3,305 entries never reached the circuit, because all their calls were refused before it.
