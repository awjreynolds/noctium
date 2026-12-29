use crate::{
    Db,
    client_error::{Error, Result, require},
    sha256::canonical_hash,
    transaction_types::ProvedNativeIntent,
};
use coin_structure::contract::ContractAddress;
use ledger::structure::LedgerState;
use onchain_runtime::context::BlockContext;
use serde::{Deserialize, Serialize};
use serialize::{Serializable, Tagged, tagged_serialize};
use std::collections::BTreeMap;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct NetworkPolicy {
    pub network_id: String,
    pub genesis: String,
    pub spec_version: u32,
    pub transaction_version: u32,
    pub profile: String,
    pub max_dust: u128,
}

impl NetworkPolicy {
    pub fn validate(&self) -> Result<()> {
        require(
            !self.network_id.is_empty()
                && self.network_id.len() <= 128
                && canonical_hash(&self.genesis)
                && self.profile == crate::profile::NAME
                && self.max_dust > 0
                && self.spec_version > 0
                && self.transaction_version > 0,
            Error::Policy,
        )
    }
    pub fn check(&self, observed: &ChainIdentity) -> Result<()> {
        self.validate()?;
        require(
            observed.network_id == self.network_id
                && observed.genesis == self.genesis
                && observed.spec_version == self.spec_version
                && observed.transaction_version == self.transaction_version
                && observed.profile == self.profile,
            Error::Network,
        )
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct ChainIdentity {
    pub network_id: String,
    pub genesis: String,
    pub spec_version: u32,
    pub transaction_version: u32,
    pub profile: String,
}

pub struct Snapshot {
    pub chain: ChainIdentity,
    pub finalized_hash: String,
    pub height: u64,
    pub state: LedgerState<Db>,
    pub block: BlockContext,
}

impl Snapshot {
    pub fn validate(&self, policy: &NetworkPolicy) -> Result<()> {
        policy.check(&self.chain)?;
        require(
            canonical_hash(&self.finalized_hash) && self.state.network_id == policy.network_id,
            Error::Network,
        )
    }
}

/// A finalized block that holds a transaction, as the chain reported it.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Inclusion {
    pub chain: ChainIdentity,
    pub block_hash: String,
    pub height: u64,
    pub finalized_hash: String,
    pub finalized_height: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum ContractEvent {
    Deploy,
    Call,
    /// A maintenance action. Ledger semantics report TxApplied without a contract event.
    Maintain,
}

#[derive(Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct FinalizedReceipt {
    pub chain: ChainIdentity,
    pub block_hash: String,
    pub height: u64,
    pub finalized_hash: String,
    pub finalized_height: u64,
    pub extrinsic_hash: String,
    pub extrinsic_index: u32,
    pub transaction_id: String,
    pub intent_id: String,
    pub contract_address: String,
    pub event: ContractEvent,
    pub contract_state: Vec<u8>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    /// Canonical states at the inclusion block, keyed by other called addresses.
    pub secondary_states: BTreeMap<String, Vec<u8>>,
}

/// What a proved call was prepared from.
pub struct CallOrigin<'a> {
    pub states: BTreeMap<ContractAddress, Vec<u8>>,
    pub chain_parameters: &'a ledger::structure::LedgerParameters,
}

impl<'a> CallOrigin<'a> {
    pub fn from_snapshot(intent: &ProvedNativeIntent, state: &'a LedgerState<Db>) -> Result<Self> {
        let mut states = BTreeMap::new();
        for call in intent.calls() {
            let current = state.contract.get(&call.address).ok_or(Error::StaleState)?;
            states.insert(call.address, encode(current)?);
        }
        Ok(Self {
            states,
            chain_parameters: &state.parameters,
        })
    }
}

pub(crate) fn encode<T: Serializable + Tagged>(value: &T) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    tagged_serialize(value, &mut out).map_err(|_| Error::InvalidTransaction)?;
    Ok(out)
}
