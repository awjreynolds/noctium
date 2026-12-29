//! Opt-in host adapter. Every endpoint, network policy, deadline and wallet seed is explicit.
mod codec;
mod contract_state;
mod error;
mod funding;
mod headers;
mod image;
mod inclusion;
pub mod journal;
#[path = "localnet_store/live_project.rs"]
pub mod live_project;
mod metadata;
mod node;
#[cfg(test)]
mod observation_tests;
#[path = "localnet_store/config.rs"]
mod project_config;
#[path = "localnet_store/project_session.rs"]
mod project_session;
mod proof_cache;
mod replay;
#[path = "localnet_store/retained_bundles.rs"]
mod retained_bundles;
#[cfg(all(test, unix))]
pub(crate) use retained_bundles::{load as load_retained, save as save_retained};
mod rpc;
mod seal;
mod shielded_call;
#[path = "localnet_store.rs"]
mod store;
#[cfg(test)]
pub(crate) mod stub_node;
mod submission;
#[cfg(test)]
mod tests;

pub use crate::observed::{ObservedInclusion, ObservedSnapshot};
pub use contract_state::FinalizedContractState;
pub use error::{Error, WitnessPreparationError};
pub use funding::DevelopmentFunding;
pub use image::DEVELOPMENT_GENESIS;
pub use metadata::Metadata;
pub use node::Node;
pub use proof_cache::ProofCache;
pub use rpc::Rpc;
pub use seal::ExplicitSeal;
