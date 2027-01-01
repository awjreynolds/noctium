//! Native execution of the bounded Noctium plan schema. No process or JavaScript API.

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
mod ledger_cell;
pub use ledger_cell::{OversizedCell, refusal_reason, size_or};
mod scalars;
mod sha256;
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
mod proof_error;
mod proof_parameters;
// Reply constructors live in explicitly selected native host adapters.
mod chain_view;
pub mod client;
mod client_error;
pub mod control;
pub mod control_ffi;
#[cfg(feature = "localnet")]
pub mod deployment_audit;
pub mod funding;
#[cfg(feature = "localnet")]
pub mod localnet;
#[cfg(feature = "localnet")]
pub mod localnet_ffi;
#[cfg(feature = "localnet")]
mod observed;
mod transaction_shape;
mod transaction_types;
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

pub use primitives::{
    Db, MAX_HASH_TO_CURVE_FIELDS, MAX_TRANSIENT_HASH_FIELDS, MODULUS, Program, canonical_field,
    field_decimal, field_value,
};

mod value;

pub use value::Value;

mod expression;

pub use expression::{Environment, Expr, FabHashInput, OpaqueProjection, TransientHashOperand};

pub use expression::evaluate::evaluate;

mod plan;

pub use plan::{
    BalanceComparison, Circuit, ImmediateAmount, Input, Instruction, NominalUIntReturnField,
    Output, PackedBytesReturnField, PathPart, Plan, Read, ReadComponent, ReturnView,
    ShieldedClaimKind, StateDecl,
};

mod private_config;

pub use private_config::{Config, NegativeCase, RejectionReason, parse_private_config};

mod call_inputs;

mod return_views;

mod ledger_schema;

mod native_state;

pub use native_state::create::create_state;

mod amounts;

mod impact_widths;

mod environment;

pub use environment::{OutputEvaluation, call_values, environment, input_fields};

mod preparation;
mod preparation_refusal;
pub use preparation_refusal::{
    CastRange, FailedAssertion, PreparationOperation, PreparationRefusal, UnsignedUnderflow,
};

pub use preparation::reads::PreparationRead;

pub use preparation::{
    Execution, LedgerStep, PreparationCursor, PreparationStep, RefusedCall, check, ledger_refuses,
    prepare, prepare_refused, prepare_replay, prepare_with_context,
};

mod wipe;
