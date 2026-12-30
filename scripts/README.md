# Scripts

A person needs these. Most of the rest runs in CI or keeps evidence records.

- [noctium-dev-env.sh](noctium-dev-env.sh): `source` it to share build caches between checkouts.
- [check-source.sh](check-source.sh): one short check of the compiler. [check-lean.sh](check-lean.sh): the long one. [query-capability.py](query-capability.py): the evidence for one capability.
- [required-checks.py](required-checks.py): the two required checks of a pull request, and what of the job `quick` needs only Git and Python. Start it before a push. A test file with the line `EVERY_PULL_REQUEST = True` joins them. [check-code-rules.py](check-code-rules.py): the rules for code. [check-markdown-links.py](check-markdown-links.py): the links in the pages.
- [check-audit-claims.py](check-audit-claims.py): each sentence about an audit must be in [audit-sentences.txt](audit-sentences.txt), which a person reads and changes.
- [replay-effect-calls.sh](proofs/replay-effect-calls.sh): the whole-call check and its proofs. With `--kernel` it also proves the two Owned files in the kernel. Hosted CI does not do that.
- [replay-either-key.sh](proofs/replay-either-key.sh): the source proofs of EitherKey, cheats and twelve real proofs, four for each of three contracts. With `--kernel` it also proves the circuit rules for the exact file. On a hosted machine only [long-checks.yml](../docs/development/long-checks.md) does that, by hand. [replay-either-key-hostile.sh](proofs/replay-either-key-hostile.sh): false values for EitherKey and its control, put before the constraints of the pinned circuit and the Lean model. The report says whether the constraints accept or refuse them, and the model must agree. It makes no proof and asks no ledger. Hosted CI does not run it.
- [check-either-key-second-kernel.py](proofs/check-either-key-second-kernel.py): the final EitherKey theorem in nanoda, a kernel that is not Lean's own. Only [replay-either-key.sh](proofs/replay-either-key.sh) with `--kernel` runs it. Of the workflows only [long-checks.yml](../docs/development/long-checks.md) starts that, by hand. [stop-trace.py](proofs/stop-trace.py): checks the record of one live run of the emergency stop without a network. It refuses a record with another circuit, contract, theorem, key, first state or end state, with one value for two things, or with an entry that it does not know. It calculates both states with [rebuild_stop_state.py](proofs/rebuild_stop_state.py), not with our runtime. It cannot tell that the run happened, and it prints what else it does not check. [replay-either-key-localnet.sh](proofs/replay-either-key-localnet.sh) makes the live run and needs Docker. With `--offline` it stops before the network.

| Part | Content |
| --- | --- |
| `proofs/` | Scripts that repeat proofs, with the Lean files that they run |
| [`zkir/`](zkir/README.md) | Midnight's own ZKIR tools, to check compiler output |
| [`localnet10/`](localnet10/README.md), `localnet/`, `persistent-local-smoke.sh`, `persistent-local-recovery.py`, `grouped-call-localnet.sh` | A disposable local ledger, and programs that call it |
| [`preview/`](preview/README.md) | Wallet checks |
| `release/` | The archive for users |
| `audit-sentences.txt`, `code_rules/`, `record-pins/`, `compact-reference/` | Data and code for the checks |
| `required-checks.py`, `quick_commands.py`, `impact.py`, `lean_imports.py`, `lean_answer.py`, `check-*`, `LanguageKinds.lean`, `LanguageCoverage.lean`, `language_coverage.py`, `compare-compiler.py`, `compare-forms.py`, `list-*`, `count-*`, `review-*`, `review_*`, `offline_cost.*`, `run-*`, `summarize-*`, `bare-*`, `query-*`, `inventory-*`, [`long-checks.py`](../docs/development/long-checks.md) | Checks and reports |
| `replay-*`, `record*`, `refresh-*`, `regenerate-*`, `evidence*`, `live*`, `native_*`, `pending_evidence.py`, `reconcile_pending.py`, `proof_*` | Evidence records |
| `random-contracts.py`, `random_contracts.py`, `random_faults.py`, `check-random-contracts.sh` | [Random contracts](../docs/designs/random-contracts.md), judged by the pinned Midnight code |
| `project*`, `Project*.lean`, `Brief.json`, `rehearse-*`, `job_time.py` | Parts of the `noctium` command and its trial |
| `build-site.py`, `noctium-dev-env.sh`, `cargo*`, `compiler_identity.py`, `execution_identity.py`, `run_identity.py`, `midnight_targets.py`, `development_chain.py`, `compact_tools.py`, `proving_parameters.py`, `paused*`, `factory-queue-snapshot.py`, `prune-local-lake-cache.py`, `ledger_workers.py`, `lean-mutations.py`, `frontend_message_cases.py`, `helper_mutations.py`, `lean_mutation_result.py`, `lean_mutation_overlay.py`, `lean_mutation_parts.py`, `impact_mutation_cases.py`, `lean-call-mutations.json`, `zkir_mutation_cases.py`, `lean-mutations.tsv`, `lean-mutation-secondary.tsv`, `lean-mutation-library.tsv`, `lean-mutation-silent.tsv`, `rust_test_inventory.py`, `scalar_source.py`, `started_by.py`, `claim_fixtures.py` | Build, versions and shared code |
