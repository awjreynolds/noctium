//! Version 1 plans use host policy. Version 2 plans bind typed source execution to retained artifacts.
//! This interpreter enforces source disclosure and control checks. Native proof verification remains in the proof module.
mod assertion;
mod budget;
mod descriptor;
mod limits;
mod native;
#[cfg(test)]
mod operation_tests;
mod operations;
mod plan;
mod response;
mod session;
mod syntax;
mod target;
#[cfg(test)]
mod test_support;
mod types;
mod value_wire;
mod witness_artifacts;

pub use budget::AccountedJson;
pub(crate) use budget::{AggregateReservation, CompletedInputMap};
pub use limits::{MAX_BYTES, MAX_PLAN_TEXT_BYTES, MAX_STEPS};
pub(crate) use native::LedgerCall;
pub use response::{Response, TypedProviderError, TypedResponse};
pub(crate) use session::CompletedInvocation;
pub use session::Session;
pub(crate) use target::AuthenticatedNativeTarget;
pub use target::InvocationTarget;
pub use value_wire::contract_value_wire;
pub(crate) use witness_artifacts::validate_witness_artifacts;
