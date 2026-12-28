# Inputs to the funded native receipts

R9b selects the exact tests in `docs/compatibility/native-live-recipes.json`.
The table covers the 68 outputs of R9b. Paths below start in `runtime/`.
Each integration target uses the file of the same name in `tests/` and its
sibling module directory. The client uses `examples/native_client.rs`.

| Program | Runs | Source of the reads |
| --- | ---: | --- |
| `--lib` | 48 | `src/localnet/tests.rs` and its included tests load bundles, manifest pins and parameters. `localnet/live_contract.rs` resolves each entry. The historic Merkle test also gets generated Compact output. |
| `native_composition` | 8 | `tests/native_composition.rs` loads bundles and emitted typed reference files. Its owner workers read keys and parameters in `native_composition/owner.rs`. |
| `native_client` | 4 | `run` reads the generated configuration, private settings, bundle, journal and parameters. The driver creates the settings and journal location for each run. |
| `deployment_audit` | 1 | `revisions` and `committed_compiler_digest` query Git and the compiler identity script. The test and `examples/claim_deployment/mod.rs` use the two bundles, source, ABI header, parameters and files created in the work directory. |
| `directed_disclosure` | 1 | `run` takes its bundle, pin and parameter cache from the disclosure settings. |
| `guarded_ledger_localnet` | 1 | The guarded witness test loads the advance bundle, parameter cache and private journal from the guard settings. |
| `native_checkpoint_partial` | 1 | The checkpoint test uses the apply bundle and cache, then reopens its journal by attempt ID. |
| `nested_fixed_bytes_cell_localnet` | 1 | The lifecycle test uses the configured bundles and parameters and names NestedFixedBytesRecordCell.lean. |
| `private_record_stage_localnet` | 1 | The staging test uses the configured bundles, journal and parameters and names PrivateStateMixed.lean. |
| `sealed_nested_bytes40_localnet` | 1 | The neighbor test uses the configured bundles and parameters and names SealedNestedBytes40Cell.lean. |
| `typed_witness_localnet` | 1 | The block time test reads the K9 parameters. Its module includes scalar witness states, counter and pair fixtures. |

`scripts/live_inputs.py` collects repository paths from each target. Shared
Rust sources, headers, common test helpers and fixture trees stay bound
conservatively. Cargo dependency lists check coverage at preparation. Each
funded Rust process must load the file recorder. A repository read outside
the list fails the run. Scratch inputs are covered through verified bundle
payloads, auxiliary files and the parameter tree. The recorder omits its
private build directories and files first opened for writing.

Two library test modules name earlier receipts. The independent composition
record loads lazily through COMPOSITION in client recovery and reference
tests. The authority and verifier records load through recorded_run in
both_finalized_rotations_bind_predecessor_keys_and_exact_envelopes and
replace_rotate_insert_remove_and_lock_on_one_native_deployment. None of
these tests appear in the funded selection. An observed read still fails
unless declared. Direct Rust includes always count, even in unselected
tests of the same binary.

R7-c2 supplies the Compact catalog and flag branch bytes in src/localnet/tests/events.rs
and serialization bytes in src/control/operations/bytes.rs. R5 supplies scalar witness states.
Within R9b the helper receipt precedes its indexer check, whose Node driver
reads the helper receipt and the Lean source. Graph validation checks the
same paths used for runtimeInputs, including this within-step ordering.

R12 rebuilds the input record from the checkout and compares every field
with both copies in the local proof. The retained executable comes from
the original native target directory. Assembly and command caches use a
separate conservative workspace key. Neither cache authorizes a receipt.
