//! Native execution of the bounded Noctium plan schema. No process or JavaScript API.
use crate::aggregates::Schema;
use crate::root_layout::{
    LogicalDepth, MAX_FIELDS, SEGMENT, join_root, root_depth, root_field, root_keys, split_root,
};
use anyhow::{Context, Result, anyhow, bail, ensure};
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
use base_crypto::hash::HashOutput;
use base_crypto::repr::BinaryHashRepr;
use coin_structure::coin::{
    Info as ShieldedCoinInfo, Nonce, PublicAddress, PublicKey, ShieldedTokenType, TokenType,
    UnshieldedTokenType, UserAddress,
};
use coin_structure::contract::ContractAddress;
use coin_structure::transfer::{Recipient, SenderEvidence};
use ledger::{construct::PreTranscript, structure::LedgerParameters};
use num_bigint::BigUint;
use onchain_runtime::result_mode::{GatherEvent, ResultModeGather};
use onchain_runtime::{
    context::QueryContext,
    ops::{Key, Op, VersionedLogItem},
    result_mode::ResultModeVerify,
    state::{ChargedState, StateValue},
    transcript::Transcript,
};
use serde::Deserialize;
use serde_json::Value as Json;
use sha2::{Digest, Sha256};
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
};
use storage::{arena::Sp, db::InMemoryDB, storage::HashMap};
use transient_crypto::{
    curve::{EmbeddedFr, EmbeddedGroupAffine, Fr},
    fab::{AlignedValueExt, AlignmentExt, ValueReprAlignedValue},
    hash::transient_hash,
    merkle_tree::MerkleTree,
    proofs::{KeyLocation, ProofPreimage},
    repr::FieldRepr,
};

pub const LEDGER_REVISION: &str = "e95ea686c5c586be7607af360b24f8e296cf6114";
pub const ZKIR_REVISION: &str = profile::REVISION;

#[cfg(test)]
mod private_config_tests;

#[cfg(test)]
mod stored_number_width_tests;

#[cfg(test)]
mod packed_return_view_tests;

mod root_layout;
mod shielded;
pub use shielded::{CallCoins, CoinOffers, ShieldedAction, WalletCoins, shielded_offers};

#[cfg(test)]
extern crate self as noctium_runtime;
#[cfg(test)]
#[path = "../tests/common/bundles.rs"]
mod bundles;
#[cfg(all(test, feature = "localnet"))]
#[path = "../tests/common/recorded_receipt.rs"]
mod recorded_receipt;
#[cfg(test)]
#[path = "../tests/common/refusal.rs"]
mod refusal;

mod jubjub;
mod scalars;
pub use scalars::{MAX_UINT_BITS, ScalarType, canonical_unsigned, max_uint};

pub mod foreign;

mod circuit;
pub use circuit::{CheckedCircuit, load_circuit};
mod compiler_record;
pub use compiler_record::{CompilerRecord, load_files};
pub mod state_layout;

/// Versioned portable artifact manifests.
pub mod artifacts;
/// Keys that this process makes from a circuit.
pub mod circuit_keys;
pub use artifacts::ContractBundleSet;

/// Native private transaction artifact assembly.
pub mod assembly;
/// Bounded replies for an explicit browser transaction host.
pub mod browser_transport;
/// Admission of a deployed caller and callee as one certified pair.
pub mod certified_pair;
pub mod chain_parameters;
mod composition_wire;

/// Scoped host providers and private journal transport.
pub mod host;
/// Pure private-state lifecycle model.
pub mod lifecycle;
pub mod witness;
/// Owned source witness execution, native proof and client handoff.
pub mod witness_execution;

pub use ::zkir;
mod abi_guard;
pub mod aggregates;
pub mod collection_ffi;
pub mod inner_proofs;
pub mod merkle;
pub mod native_ffi;
pub mod profile;
pub mod proof;
// Reply constructors live in explicitly selected native host adapters.
pub mod client;
pub mod control;
pub mod control_ffi;
#[cfg(feature = "localnet")]
pub mod deployment_audit;
pub mod funding;
#[cfg(feature = "localnet")]
pub mod localnet;
#[cfg(feature = "localnet")]
pub mod localnet_ffi;
mod transaction_shape;
mod unshielded_caller;
mod unshielded_mint;

mod native_client;

pub mod constructor;
pub use constructor::construct_state;
mod replay;
#[cfg(feature = "localnet")]
pub use replay::ledger_fields;
pub use replay::replay_state;

#[cfg(test)]
mod counter_bounds_tests;

#[cfg(test)]
mod opaque_bytes_codec_tests;

#[cfg(test)]
mod shared_binding_tests;

#[cfg(test)]
mod shielded_claim_tests;

#[cfg(test)]
mod impact_vm_groups;

mod primitives;

pub use primitives::{Db, MAX_HASH_TO_CURVE_FIELDS, MAX_TRANSIENT_HASH_FIELDS, MODULUS, Program, canonical_field, field_decimal, field_value};

mod value;

pub use value::Value;

use value::{binary_key_value, byte_projection_bindings, inactive_read_value, input_value, record_type_name, validate_storage_scalar_type};

use value::encoding::{aligned, aligned_bytes, aligned_call_returns, aligned_call_values, aligned_curve, aligned_fields, aligned_number, aligned_opaque_bytes, aligned_opaque_string, aligned_storage_cell, byte_alignment_length, curve_field_widths, decode_map_key, decode_state_cell, decode_typed_scalar, is_typed_scalar, stored_alignment, typed_scalar_field_count, typed_scalar_fields, typed_scalar_schema_token};

mod expression;

pub use expression::{Environment, Expr, FabHashInput, OpaqueProjection, TransientHashOperand};

pub use expression::evaluate::{SubtractionGuard, evaluate};

use expression::evaluate::{MAX_SCHNORR_MESSAGE_FIELDS, claim_hash_output, evaluated_bytes, unbound_reference, unsigned_less_than, valid_transient_hash_size};

mod plan;

pub use plan::{BalanceComparison, Circuit, ImmediateAmount, Input, Instruction, NominalUIntReturnField, Output, PackedBytesReturnField, PathPart, Plan, Read, ReadComponent, ReturnView, ShieldedClaimKind, StateDecl};

use plan::unguarded_operation;

mod private_config;

pub use private_config::{Config, NegativeCase, RejectionReason, parse_private_config};

mod call_inputs;

use call_inputs::{call_byte_input_fields, call_input_header, call_input_names, validate_call_input_header_json, validate_call_inputs_json, validate_circuit_input_byte_scope};

mod return_views;

use return_views::{reconstruct_return_views, validate_return_environment, validate_return_views_json, validate_return_views_specs};

mod ledger_schema;

use ledger_schema::key_codec::{BINARY_KEY_CODEC, OPAQUE_BYTES_CODEC, binary_key_schema, codec_marker_cell, json_uses_opaque_bytes, opaque_bytes_marker_cell, root_entries, stored_opaque_bytes, validate_declared_opaque_bytes_state, validate_opaque_bytes_codec, validate_opaque_bytes_codec_marker, validate_opaque_bytes_state};

use ledger_schema::paths::{MAX_OPAQUE_STRING_MAP_DEPTH, counter_path_field_count, counter_schema, foreign_key_projection, last_key_field_counts, ledger_key_aligned_field_count, ledger_key_type, list_element_schema_at_path, map_key_type, map_path_key_types, numbered_key, path_field_count, path_key_field_counts, projected_key_type, record_schema_at_path, tree_schema_at_path, validate_counter_adjustment_path, validate_ledger_key_value, validate_scalar_storage_type};

use ledger_schema::records::{CheckedRecordSchema, RecordField, checked_cell_operation_record_schema, checked_cell_record_schema, checked_list_record_schema, checked_record_key_schema, checked_record_schema, checked_root_cell_record_schema, checked_typed_record_schema, is_record_schema, ordinary_record_key_schema, record_projection_bindings, scalar_payload_field_count};

use ledger_schema::record_values::{aligned_record_value, decode_record_key, decode_record_value, default_record_value, record_values_from_expressions, record_values_from_json, validate_record_values};

use ledger_schema::trees::{checked_merkle_tree_schema, ensure_merkle_tree_depth, ensure_merkle_tree_reset_mode, list_operation_scalar_type, validate_map_size_path, validate_record_cell, validate_tree_scalar_type, validate_tree_schema};

use ledger_schema::collections::{indexed_record_collection_schema, ordinary_record_map_parts_at_path, ordinary_record_map_schema, ordinary_record_map_schema_at_path, ordinary_record_set_schema, record_removal_key_schema};

use ledger_schema::writes::{inserts_named_field, opaque_compressed_storage_path, root_cell_type, root_write_slot, skipped_index_path, validate_root_cell_write};

use ledger_schema::operations::{validate_record_operation_schemas, validate_typed_key_pushes};

mod native_state;

use native_state::{empty_native_list, merkle_tree_default_state, merkle_tree_parts};

use native_state::read::{native_list_value, read_state_aligned, read_state_cell, read_state_value};

pub use native_state::create::create_state;

mod amounts;

use amounts::{balance_amount, balance_limit, evaluate_immediate_amount, explicit_shielded_recipient, mint_amount, token_type, unshielded_amount};

mod impact_widths;

use impact_widths::{event_payload_length, impact_field_counts};

mod environment;

pub use environment::environment;

use environment::{aligned_call_inputs, parse_input_environment, plan_input_value, refresh_circuit_outputs, required_missing_input, validate_environment_schema};

mod preparation;

use preparation::ops::{advance_native_state_prefix, aligned_ledger_key, append_balance_read, append_caller_read, append_historic_merkle_root, append_token_accumulation, append_unshielded_spend_claim, list_index, merkle_tree_index, native_index, native_member_result, path_index, push_last_key, push_native_state, state_path};

pub use preparation::reads::PreparationRead;

use preparation::reads::{bind_caller_reads, bind_context_scalar, bind_contract_address, bind_list_scalar_read, bind_record_values, consume_contract_caller_reads, read_event, record_component_names, validate_byte_read_projections};

use preparation::probe::{probe_expression, probe_instruction, validate_guarded_shape};

pub use preparation::{Execution, PreparationCursor, PreparationStep, check, prepare, prepare_with_context};

use preparation::finish_preparation;

mod wipe;
