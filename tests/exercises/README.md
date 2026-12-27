# Exercises: organiser notes

Participants should not read this directory. The exercises are described in the
[participant pages](../../docs/development/exercises/README.md). No session has taken
place.

| Path | Holds |
| --- | --- |
| `start/` | The files each participant receives. They compile with `sorry` |
| `reference/` | One solution per exercise, checked by the command below |
| `exercise.py` | The participant command |
| `Fingerprint.lean` | Prints what the compiled statements say |
| `check_exercises.py` | Accepts each reference, refuses the starting files and altered work |
| `results.py`, `test_results.py` | The session record checker and its tests |

```sh
python3 -B tests/exercises/check_exercises.py
python3 -B tests/exercises/test_results.py
```

`exercise.py` restates every starting file with its own definitions and asks
Lean to fill each hole from the submission. A changed statement or fixed
definition then fails to compile, even if the submitted file is consistent.

A submission could also use a macro, an instance or a shadowing name to change how
Lean reads the fixed text. `exercise.py` therefore compiles that text a second time
against the untouched starting files. `Fingerprint.lean` compares both compiled
results without loading any syntax from the submission.

## Before a session

1. Choose a commit where both commands pass, and give participants its full hash.
2. Check that no participant works on the compiler. For the composition
   exercise, form two teams.
3. Prepare a second computer with a clean clone for the cold replays.
4. Agree how hints are counted.

## Reading a submission

`check` covers the statements and the listed examples. Read these by hand:

- **Property exercises.** The postcondition says what the page says, for every
  earlier nullifier or every later request. The diagnosis names a clause.
  `eagerPolicy` fails on progress: a used nullifier is enabled and refused.
  `frozenPolicy` fails on preservation: a success sets `used`.
- **Voucher.** The circuit binds the code to the tag, and the entrypoint compares
  the tag with the ledger. Compare the clauses with the page's table.
- **Composition.** Each contract does only what its page section says. The teams
  worked apart until step 3, and the two halves did not change afterwards.

A cold replay uses the participant's `.lean` files and nothing else from their
computer:

```sh
python3 -B tests/exercises/exercise.py start NAME build/replay
cp SUBMITTED/*.lean build/replay/
python3 -B tests/exercises/exercise.py check NAME build/replay
```
