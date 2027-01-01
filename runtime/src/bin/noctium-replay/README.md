# The program that judges a call without a ledger

`noctium-replay` runs compiled circuits and plans on given inputs. It says what was accepted or refused, and why. `noctium test` and the random contracts use it. It makes no proof and asks no ledger, so its verdict is no evidence that a ledger accepts the call.

- The program itself: [noctium-replay.rs](../noctium-replay.rs), beside this folder.
- False wire values, as a dishonest prover would choose them: `dishonest.rs`.
- Private values that the application supplies: `hosted.rs`.
- The stop that preparation reaches after a broken assertion of the source: `later_refusal.rs`.
- The public statement, read back as ledger instructions: `statement.rs`.
- The names and widths of the wires of an argument: `wires.rs`.
- Tests: the files that end in `_tests.rs`.

## Where to start

Read `main` in [noctium-replay.rs](../noctium-replay.rs). Then run `bash tests/example-tests.sh`. It builds the program and judges two examples.

## What must not change alone

- The names and widths of wires here and in the compiled circuit. `wires_tests.rs` compares them.
- The words of the report and [Testing.lean](../../../../Noctium/Testing.lean), which reads them.
- A change here starts `example-tests.yml` on the pull request.
