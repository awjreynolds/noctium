# Random contracts

Most tested contracts were written by us, so they test what we thought of. This page describes a generator of small random contracts that looks for wrong compilation. It is a test. It proves nothing about a contract.

## What exists and is used again

| Part | Used for |
| --- | --- |
| [`Surface.Form`](../../Noctium/Frontend/Surface/Form.lean) | The expression tree. The generator builds values of it, and a printer writes them as source text. |
| `#noctium_compile_target` | The ordinary compiler, from text to the two files |
| [`Noctium.Testing`](../../Noctium/Testing.lean) | The Lean meaning of a call, and the changed inputs and states of a call |
| [`noctium-replay`](../../runtime/src/bin/noctium-replay.rs) | The judge |

## Generate

Each random decision is a number below a bound. The seed fixes the numbers, and the numbers fix the contract. A number of zero is always the simplest decision.

A value carries its Noctium type in its Lean type, so Lean refuses an ill-typed construction in the generator. A value also knows whether it holds a private input. It is disclosed before it reaches state, control or a result. When the compiler refuses a generated contract, the run counts the refusal with its message.

A contract has up to four state fields, one or two entries and sometimes a constructor, a ledger function or an ordinary function. Both syntaxes of a circuit occur.

The generator also writes down what its text means: values, guards, branches, loops and state, in [Meaning.lean](../../tests/RandomContracts/Meaning.lean) and [World.lean](../../tests/RandomContracts/World.lean). This meaning shares no code with the front end. It is needed because the Lean meaning of a contract starts after the front end. A front end that reads `<=` as `<` gives a wrong contract, and its circuit agrees with it.

Calls come from the compiled contract, not from the generator: starting states and inputs at 0, 1, the maximum, one below it, the field modulus minus one, and the numbers that the source text names.

## Judge

For each call these results must agree on acceptance, outputs and new state:

1. The meaning of the text, where it is known.
2. The Lean meaning of the entry.
3. The circuit file, checked by Midnight's `zkir` crate with the honest witness.
4. The ledger instructions, run by Midnight's `onchain-runtime` crate.

The host builds the witness and the instructions from the plan file. That part is our code. So `noctium-replay` also reads the instructions back from the public fields that the circuit computed and runs those.

Agreement does not show that a circuit is constrained. For accepted calls the judge also changes each public field, each ledger read and each input, also to one above the maximum. It accepts such a change only when the Lean meaning has a call with the same public result. A call that Lean refuses is offered to the circuit from an accepted call of the same entry, with the values that the ledger holds.

`check` of the `zkir` crate evaluates the rows. It makes no proof. A fault inside Midnight's own constraints stays unseen here.

## Shrink and keep

A failing contract is shrunk by its numbers: remove a range, or lower one number, and keep the change when the same kind of failure stays. The result is well typed again, because the same generator reads the numbers. The search stops after a minute. The text and its calls go to `tests/random-contracts/`, and the short run judges them each time. A contract there can name a planted fault. The run then also checks that the judge still finds that fault in it. Text, not the seed, is kept, because a change of the generator changes what a seed means.

## Planted faults

[random_faults.py](../../scripts/random_faults.py) changes the compiled files as a wrong compiler would have written them, such as a lost range check or a raise that lowers. The short run plants each one, contract after contract, until the judge complains. A fault that is never found fails the run.

`expected.json` holds the number of seeds, the least coverage, and how many contracts of these seeds meet a compiler error that is already reported. A disagreement with the pinned code is never expected.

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

The first command is the short run with fixed seeds. It belongs to the ordinary tests.
