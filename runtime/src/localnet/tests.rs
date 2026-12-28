use crate::refusal::refused;
mod opaque_byte_witness_cell_test {
    include!("opaque_byte_witness_cell_test.rs");
}

mod prepared_move {
    include!("prepared_move.rs");
}

mod outcome_live_tests {
    include!("outcome_live_tests.rs");
}

use super::*;
use sha2::Digest;

mod staged_upgrade {
    include!("staged_upgrade_test.rs");
}

mod live_endpoint {
    include!("live_endpoint.rs");
}
use live_endpoint::live_endpoint;

mod stored_values {
    include!("stored_values_test.rs");
}
use stored_values::{stored_cell, stored_memo};

mod verifier_key_maintenance {
    include!("verifier_key_maintenance_test.rs");
}

mod caller_artifact {
    include!("caller_artifact_test.rs");
}

mod sdk_pair_deployment {
    use crate::refusal::{refused, refused_in};
    include!("sdk_pair_deployment_test.rs");
    include!("sdk_pair_composed_test.rs");
    include!("sdk_pair_audit_test.rs");
    include!("sdk_pair_cas_test.rs");
    include!("sdk_pair_restart_test.rs");
    include!("sdk_pair_private_witness_test.rs");
    include!("sdk_pair_dual_restart_test.rs");
}

mod ir_maintenance {
    include!("ir_maintenance_test.rs");
}

mod user_caller {
    include!("user_caller_test.rs");
}

mod checkpoint_artifact {
    include!("checkpoint_artifact_test.rs");
}

mod guarded_two_checkpoints_funded {
    include!("guarded_two_checkpoints_funded_test.rs");
}

mod live_contract {
    include!("live_contract.rs");
}

mod aggregate_state {
    include!("aggregate_state_test.rs");
}

mod record_cell_guards {
    include!("record_cell_guards_test.rs");
}

mod merkle_writes {
    include!("merkle_writes_test.rs");
}

mod shielded_mint_totals {
    include!("shielded_mint_totals_test.rs");
}

mod coin_exchange {
    include!("../../tests/common/coin_exchange.rs");
}

mod node_refusals {
    include!("node_refusals_test.rs");
}

mod coin_claims {
    include!("coin_claims_test.rs");
}

mod tagged_recipient_collision {
    include!("tagged_recipient_collision_test.rs");
}

mod unshielded_mint_other_contract {
    include!("unshielded_mint_other_contract_test.rs");
}

mod balance_transition {
    include!("balance_transition_test.rs");
}

mod tagged_accumulation {
    include!("tagged_accumulation_test.rs");
}

mod ordinary_merkle_reset {
    include!("ordinary_merkle_reset_test.rs");
}

mod two_parent_record_map_funded {
    include!("two_parent_record_map_funded_test.rs");
}

mod historic_merkle_clear {
    include!("historic_merkle_clear_test.rs");
}

include!("record_map_updates.rs");
include!("reset_and_sealed_state.rs");
include!("point_and_list_cells.rs");
include!("tests/block_time.rs");
include!("tests/cells.rs");
include!("tests/constructors.rs");
include!("tests/counters.rs");
include!("tests/deploy_and_call.rs");
include!("tests/events.rs");
include!("tests/funded_ledger.rs");
include!("tests/maps.rs");
include!("tests/merkle_root.rs");
include!("tests/mint_recipients.rs");
include!("tests/record_maps.rs");
include!("tests/refusals.rs");
include!("tests/sets.rs");
