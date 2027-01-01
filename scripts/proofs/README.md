# Scripts that repeat proofs

Most programs here belong to an evidence step and are started by [evidence-steps.sh](../evidence-steps.sh). They compare a proof, a compiled file or a record of a ledger run with this checkout.

- `replay-*` repeats a proof or checks the record of a run. `check-*` compares without a run. `build-*`, `record-*` and `write-*` make files. The Lean files are compiled by these programs.
- Published theorems: [published-statements.py](published-statements.py).
- EitherKey: [replay-either-key.sh](replay-either-key.sh) for the proofs, [replay-either-key-hostile.sh](replay-either-key-hostile.sh) for false values, [replay-either-key-localnet.sh](replay-either-key-localnet.sh) for a run in Docker.
- Whole calls: [replay-effect-calls.sh](replay-effect-calls.sh) and [replay-cell-calls.sh](replay-cell-calls.sh).
- A second kernel, nanoda: [check-either-key-second-kernel.py](check-either-key-second-kernel.py) and [check-two-code-second-kernel.py](check-two-code-second-kernel.py).
- Records of live runs: [stop-trace.py](stop-trace.py), [release-trace.py](release-trace.py) and [bounded-trace.py](bounded-trace.py). They cannot tell that the run happened. `python3 -B scripts/proofs/stop-trace.py stale` names the records to renew before the step from `next` to `main`.
- The record of an evidence step without a ledger that ran on GitHub: [step-run.py](step-run.py). `record` writes it, `try` and `write` check it. [install-comparator-sandbox.sh](install-comparator-sandbox.sh) prepares a hosted machine for the core comparison.

## Where to start

Find the step first: `python3 -B scripts/refresh-evidence.py --touched origin/next --list`. The option `--kernel` adds the long kernel proofs. On GitHub only [long-checks.yml](../../docs/development/long-checks.md) runs those, by hand.

## What must not change alone

- A file with a pinned digest. The change opens its step again: `python3 -B scripts/pending_evidence.py` names the step.
- Circuit bytes in Lean files. [write-circuit-bytes.py](write-circuit-bytes.py) writes them, and `--check` compares them.
