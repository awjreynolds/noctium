# Layers of the Rust runtime

The table covers every production module except the crate root. A module may use its own layer and the layers below it. This page puts each module in one layer and names every edge that lay on a cycle, its cause and the move that removes it. Counts are of 28 December 2026, on the branch of Night 224. Delete the lists of edges when the last one is gone.

`tests/test_code_rules.py` rejects every cycle in the production module graph. Nights 222 and 223 removed the last four edges on cycles. The counts below describe the earlier analysis.

## Result

| State | Edges on a cycle |
| --- | --- |
| Known before, by a check that missed several forms of import | 67 |
| Same code, corrected check: 66 of the 67, and 55 that it missed | 121 |
| After the moves of this branch | 62 |
| After the seven edges of the next section | 23, each inside one folder or between two host interfaces |

One of the 67 was no edge on a cycle: `localnet::shielded_call -> funding`. It imports only `CONTRACT_SEGMENT`, which `funding` passes on from `primitives`.

No public name and no C ABI item changed or has to change. Each moved item keeps its old path through `pub use`.

## Layers

From bottom to top. `x::*` means the modules below `x` that no other row names.

| Layer | Name | Modules |
| --- | --- | --- |
| 1 | Base | `profile`, `primitives`, `ledger_cell`, `preparation_refusal`, `sha256`, `wipe`, `jubjub`, `foreign`, `aggregates::limits`, `scalars`, `root_layout`, `state_layout`, `lifecycle`, `private_config`, `inner_proofs`, `circuit`, `circuit_keys`, `host::private_json` |
| 2 | Shared chain types | `client_error`, `transaction_types`, `chain_view`, `observed`, `proof_error`, `proof_parameters`, `chain_parameters`, `transaction_shape`, `unshielded_caller`, `unshielded_mint` |
| 3 | Values, plans and state layout | `value`, `value::*`, `aggregates`, `aggregates::*`, `expression`, `expression::*`, `plan`, `plan::*`, `ledger_schema`, `ledger_schema::*`, `amounts`, `call_inputs`, `return_views`, `witness`, `compiler_record`, `merkle` |
| 4 | Execution | `host`, `host::private_reads`, `control`, `control::*`, `native_state`, `native_state::*`, `impact_widths`, `environment`, `preparation`, `preparation::*`, `constructor`, `constructor::*`, `replay`, `shielded` |
| 5 | Artifacts | `artifacts`, `artifacts::*`, `certified_pair` |
| 6 | Native calls | `assembly`, `assembly::*`, `assembly::prepared_callee`, `composition_wire`, `funding` |
| 7 | Proofs | `proof`, `proof::*`, `proof::composition`, `proof::ir_maintenance`, `proof::maintenance_proposal`, `proof::staged_calls` |
| 8 | Client | `client`, `client::*`, `proof::project_target`, `proof::restore`, `assembly::continuation` |
| 9 | Hosts | `native_client`, `native_client::*`, `witness_execution`, `witness_execution::*`, `localnet`, `localnet::*`, `proof::layout_migration`, `deployment_audit` |
| 10 | Host interfaces | `abi_guard`, `native_ffi`, `native_ffi::*`, `control_ffi`, `collection_ffi`, `localnet_ffi`, `browser_transport` |

`lib` is the front of the crate and stands outside the layers. `assembly::continuation` proves the calls that it builds, and `proof::layout_migration` drives a client. Both therefore stand above the folder that holds them. `aggregates::limits` has only constants, and `scalars` needs one of them.

## The seven edges that hold the rest together

Without them 32 more edges leave the cycle, without any other change. `localnet.rs` and `native_ffi.rs` are already divided on the branches of Nights 213 and 221, so the moves out of them come after the join.

| Edge | Cause | What removes it |
| --- | --- | --- |
| `client -> native_ffi` | Constant in the wrong place: `MAX_CONTRACT_STATE_BYTES` | Move it from `native_ffi/status.rs` to `primitives`, with `pub use` in `native_ffi` |
| `proof -> native_ffi` | The same constant | The same move |
| `merkle -> native_ffi` | Constant in the wrong place: `MAX_BYTES` | The same move |
| `client -> localnet` | Type in the wrong place: `ObservedInclusion` | Move `localnet/observed.rs` to layer 2. It needs only `Snapshot` and `FinalizedReceipt`, which are there now. Its two fields need `pub(crate)` |
| `proof -> localnet` | The same file: `ObservedInclusion`, `ObservedSnapshot` | The same move |
| `proof -> client` | Two concepts in one module: `proof` builds proofs, and also restores a target from a saved `SubmissionAttempt` | Four methods move to `proof/restore.rs`, see below |
| `proof::staged_calls -> collection_ffi` | Helper in the wrong place, with the wrong error type: `root_cell_value` returns a C status | Two functions move and change their error type, see below |

### The restore methods

`proof/restore.rs` belongs to layer 8, above `client`. It holds four methods in two blocks:

- `impl WitnessContractTarget`: `restore_deployment`, `recovery_binding` and `recovered_binding`. The last one needs `pub(super)`, because `proof::layout_migration` calls it.
- `impl SubmissionAttempt`: `committed_contract_state`, from `client.rs`. It calls `recovery_binding`. If it stays in `client`, the edge `client -> proof::restore` closes a new cycle.

`check_observed_inclusion` stays in `client`. Nothing in layer 7 or in `client` may use `proof/restore.rs`. The callers in `native_client`, `witness_execution`, `localnet` and the examples do not change.

## Done on this branch

One commit for each row. Every line outside imports is equal before and after, apart from visibility. Two small changes followed: `TrustedParameters` gives its verifier through a method and keeps both fields private, and `client` uses `digest` in place of its own equal `hash`.

### SHA-256 helpers to `sha256`: 121 to 117

`digest` came from `artifacts` and `canonical_hash` from `client`. Cause: helper in the wrong place.

- `compiler_record -> artifacts` was the wrong edge.
- Left with it: `artifacts -> compiler_record`, `assembly -> compiler_record`, `native_client -> artifacts`.

### Proof errors and trusted parameters to `proof_error` and `proof_parameters`: 117 to 100

`Error` and `TrustedParameters` came from `proof`. Cause: type in the wrong place. A bundle and the chain parameters need them, and neither needs a proof.

- `artifacts -> proof` and `chain_parameters -> proof` were the wrong edges.
- Left with them, to `artifacts`: from `assembly`, `assembly::continuation`, `assembly::prepared_callee`, `collection_ffi`, `native_ffi`, `native_ffi::typed_call`, `proof`, `proof::composition`, `proof::ir_maintenance`, `proof::staged_calls`, `witness_execution`.
- Left with them, to `chain_parameters`: from `assembly`, `client`, `native_ffi`, `witness_execution`.

### Intent and transaction types to `transaction_types`: 100 to 85

`NativeIntent` came from `assembly`, `ProvedNativeIntent` and `PublicProvedNativeIntent` from `proof`, `UnsealedTransaction` and `SealedTransaction` from `funding`. Cause: type in the wrong place. They are names for Midnight types.

- `funding -> proof`, `unshielded_mint -> proof`, `unshielded_caller -> proof` and `proof -> funding` were the wrong edges.
- Left with them, to `unshielded_mint`: from `client`, `funding`, `localnet`.
- Left with them, to `funding`: from `client::outcome`, `native_client`, `witness_execution`.
- Left with them, to `assembly`: from `native_client`, `proof::ir_maintenance`, `proof::maintenance_proposal`, `witness_execution`.
- Left with them: `localnet -> proof`. The types came from `proof_parameters` and `transaction_types` after the moves.

### Client errors and chain view to `client_error` and `chain_view`: 85 to 63

`Error` came from `client`, and so did `ChainIdentity`, `NetworkPolicy`, `Snapshot`, `ContractEvent`, `FinalizedReceipt` and `CallOrigin`. Cause: type in the wrong place. They say what a node reported and need no client.

- `funding -> client`, `unshielded_caller -> client`, `assembly::continuation -> client` and `assembly::prepared_callee -> client` were the wrong edges.
- Left with them, to `unshielded_caller`: from `assembly`, `client`, `funding`, `localnet`, `proof`.
- Left with them, to `assembly`: from `assembly::continuation`, `assembly::prepared_callee`, `client`, `composition_wire`, `native_ffi`, `proof`, `proof::composition`.
- Left with them, to `funding`: from `client`, `localnet`.
- Left with them, to `composition_wire`: from `native_ffi`, `proof::composition`.
- Left with them: `assembly::continuation -> assembly::prepared_callee`, `native_ffi::typed_call -> client`.

### Inclusion check to `chain_view` and `client`: 63 to 62

`client -> client::outcome` left. `Inclusion` was a type in the wrong place, and `check_inclusion` a helper in the wrong place: it reads the bound transaction and no outcome.

## Edges that leave with the seven

These 32 point down or sideways and are right as they are.

| From | To |
| --- | --- |
| `assembly::continuation` | `proof`, `proof::composition` |
| `client` | `proof` |
| `client::outcome` | `client` |
| `collection_ffi` | `abi_guard`, `merkle`, `native_ffi` |
| `localnet` | `client`, `client::outcome`, `witness_execution` |
| `localnet::journal` | `client` |
| `localnet::shielded_call` | `client`, `proof` |
| `native_client` | `client`, `client::outcome`, `proof` |
| `native_ffi` | `client`, `localnet::journal`, `native_client`, `proof`, `proof::composition`, `proof::maintenance_proposal`, `witness_execution` |
| `native_ffi::typed_call` | `assembly::continuation`, `localnet`, `proof` |
| `witness_execution` | `client`, `client::outcome`, `native_client`, `proof`, `proof::ir_maintenance`, `proof::maintenance_proposal` |

## The last 23, inside a folder or between two host interfaces

| Edges | Cause | What removes them |
| --- | --- | --- |
| `abi_guard -> native_ffi`, `native_ffi -> abi_guard`, `control_ffi -> abi_guard`, `native_ffi::typed_call -> abi_guard` | Constants in the wrong place: the status codes that `guard` returns | Move `OK` to `INTENT_SHA256_MISMATCH` from `native_ffi/status.rs` to `abi_guard`, after the join. The first edge goes, the others stay and are right |
| `control_ffi -> native_ffi`, `native_ffi -> control_ffi` | A real two-way need: a session starts from a target of the other registry, and a proof takes the finished session of the first | See below. After the split of Night 213 it is no cycle between files |
| `native_ffi -> native_ffi::typed_call`, `native_ffi::typed_call -> native_ffi` | Two concepts in one module: the registry and the calls | Done by Night 213. The registry has its own file there |
| `localnet -> localnet::shielded_call`, `localnet::shielded_call -> localnet` | Two concepts in one module: error, proof cache and node | Done by Night 221. Each has its own file there |
| `preparation -> preparation::advance`, `preparation::advance -> preparation`, `preparation -> preparation::finish`, `preparation::finish -> preparation` | Two concepts in one module: the state of the cursor and the driver that steps it | Night 222 puts the state in its own file. `advance` and `finish` use that file, and only the driver uses them |
| `proof -> proof::composition`, `proof::composition -> proof` | Two concepts in one module: the call to the prover, and `prepare_relay_destination_composition` | Night 223: that function goes to `proof/state_composition.rs`, above `composition` |
| `proof -> proof::maintenance_proposal`, `proof::maintenance_proposal -> proof`, `proof::ir_maintenance -> proof::maintenance_proposal` | Two concepts in one module: the target of a contract, and its maintenance | Night 223: `proof/maintenance.rs` stands above `maintenance_proposal`. It gets `prepare_installation`, `draft_installation`, `prepare_authority_rotation`, `prepare_verifier_key_replacement`, `draft_verifier_key_replacement`, `maintenance_context_matches` and `signed_authority_rotation` from `proof.rs`. It also gets `propose_maintenance` from `maintenance_proposal.rs`, which calls both drafts. Left there, it closes a new cycle. `maintenance_proposal` and `maintenance_binding` stay. The last edge is right |
| `proof -> proof::ir_maintenance`, `proof::ir_maintenance -> proof` | `recoverable_operations`, used only by `recovery_binding` | Leaves with `proof/restore.rs` |
| `proof -> proof::staged_calls`, `proof::staged_calls -> proof` | Three checks of the stored state, used only by the restore and maintenance methods | Leaves when both have moved. The checks stay in `staged_calls` |

## Edges that need a changed interface

Two causes remain that no move removes. Neither needs a trait or a callback.

1. **`root_cell_value` and `record_values_json` in `collection_ffi`.** `proof::staged_calls` and `proof::layout_migration` use the first. It decodes one stored cell, which is work of layer 3, and answers with `INVALID_ARGUMENT`. For a composite cell it calls `record_values_json`, so the two move together. If only the first moves, `ledger_schema::record_values` and `collection_ffi` use each other.
   - Move both to `ledger_schema::record_values` as `pub(crate)`. Both return `anyhow::Result<Json>`.
   - In `collection_ffi`, turn a refusal into `INVALID_ARGUMENT` at each call: one of `root_cell_value` and three of `record_values_json`.
   - The JSON stays equal. `proof::layout_migration` puts it in the inputs of the next call. `proof::staged_calls` only asks whether the function failed.
   - `pinned_cell_get_decodes_scalar_record_u128_and_opaque_values` in `runtime/tests/collection_reads.rs` pins the JSON of a composite cell through the C ABI. Run it before and after, together with the tests of `collection_reads` and `proof::layout_migration`. Add one refusal for each kind of cell.
2. **`control_ffi` and `native_ffi`.** Each has its own table of handles and reads the other's. Recommendation: leave both functions, and after the join keep the direction by file: `control_ffi` uses `native_ffi/witness_target.rs`, `native_ffi/session.rs` uses `control_ffi`, and `witness_target` never uses `session`. One common registry would be simpler to follow, but it changes locks and handle numbers for no gain in layers.

## Edges that point up without a cycle

`proof::layout_migration -> collection_ffi` goes with `root_cell_value`. There is no other.

## Order

Each count is from a trial on a copy of the joined branches 213, 221 and 224, with the moves in this order. No step made a new edge on a cycle.

| Step | Edges left |
| --- | --- |
| Join. Write the list again with the names of the divided files | 38 |
| Two size limits and `observed.rs` | 38 |
| Status codes | 36 |
| `root_cell_value` and `record_values_json` | 15 |
| `proof/restore.rs` with its four methods | 10 |
| `proof/state_composition.rs` | 8 |
| `proof/maintenance.rs` with `propose_maintenance` | 4 |
| `Execution`, `PreparationStep` and `PreparationCursor` in `preparation/cursor.rs`, by Night 222 | 0 |

The size limits and `observed.rs` stood on no cycle after the join. They move because they point up. The trial compared source text and was not compiled. On the joined tree, Night 191 adds two edges on a cycle, bringing the total to 40. `localnet::journal` and `localnet::journal::project_session` use each other. Move `project_session` out of `localnet::journal`, into `localnet`, so that the journal stays below it.

When the list is empty, the check can refuse every cycle without a list. Then a second check can compare each edge with the layers on this page.

## What the check does not see

It reads source text and not types.

- A call names no file. The check decides the type of a receiver when it is `self`, a path or a parameter with a plain type. For any other call it reports a possible use of each method that stands outside the file of its type, that the caller can see and that takes as many arguments. So it can name an edge too many.
- It does not report a call of a method that stands in the file of its type, when the caller never names that type.
- A name from a glob import counts when any word in the file is equal to it.
- Methods of traits and calls inside macros of other crates are not followed. Tests are left out.
