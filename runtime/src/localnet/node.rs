use super::{
    codec::hash_text,
    error::{Error, Result, check},
    image::DEVELOPMENT_RUNTIME,
    metadata::Metadata,
    rpc::Rpc,
};
use crate::{Db, client::NetworkPolicy};
use ledger::{
    dust::{DustLocalState, DustSecretKey},
    structure::LedgerState,
};
use onchain_runtime::context::BlockContext;
use serde_json::json;
use std::{cell::RefCell, time::Duration};

#[derive(Clone)]
pub(super) struct ReplayCache {
    pub(super) state: LedgerState<Db>,
    pub(super) dust: DustLocalState<Db>,
    pub(super) height: u64,
    pub(super) hash: String,
    pub(super) block: BlockContext,
}

/// Development-node trust is explicit: finalized RPC history is replayed locally and
/// the resulting native ledger root must match the finalized runtime API root.
pub struct Node {
    pub(super) observer: std::sync::Arc<()>,
    pub(super) rpc: Rpc,
    pub(super) policy: NetworkPolicy,
    pub(super) metadata: Metadata,
    pub(super) runtime_code: String,
    pub(super) cache: RefCell<Option<ReplayCache>>,
    pub(super) dust_secret: RefCell<Option<DustSecretKey>>,
    pub(super) max_replay_blocks: u64,
}

impl Node {
    pub fn connect(
        endpoint: &str,
        policy: NetworkPolicy,
        timeout: Duration,
        max_response: usize,
        max_replay_blocks: u64,
    ) -> Result<Self> {
        policy.validate().map_err(|_| Error::Policy)?;
        check((1..=100_000).contains(&max_replay_blocks), Error::Policy)?;
        let rpc = Rpc::new(endpoint, timeout, max_response)?;
        check(
            matches!(
                rpc.endpoint.host_str(),
                Some("127.0.0.1" | "localhost" | "[::1]" | "::1")
            ),
            Error::Policy,
        )?;
        let at = hash_text(&rpc.call("chain_getFinalizedHead", json!([]))?)?;
        policy
            .check(&rpc.chain_identity(&at, &policy.profile)?)
            .map_err(|_| Error::Network)?;
        let metadata = rpc.metadata(&at)?;
        let runtime_code = hash_text(&rpc.call(
            "state_getStorageHash",
            json!(["0x3a636f6465", format!("0x{at}")]),
        )?)?;
        Ok(Self {
            observer: std::sync::Arc::new(()),
            rpc,
            policy,
            metadata,
            runtime_code,
            cache: RefCell::new(None),
            dust_secret: RefCell::new(None),
            max_replay_blocks,
        })
    }
    pub(crate) fn check_runtime(&self, at: &str) -> Result<()> {
        let code = hash_text(&self.rpc.call(
            "state_getStorageHash",
            json!(["0x3a636f6465", format!("0x{at}")]),
        )?)?;
        check(code == self.runtime_code, Error::Metadata)?;
        check(
            self.rpc.metadata(at)?.fingerprint == self.metadata.fingerprint,
            Error::Metadata,
        )
    }
    /// Refuse a node whose runtime differs from the published development image.
    pub fn check_development_runtime(&self) -> Result<()> {
        let (code, metadata) = self.runtime_fingerprint();
        check(
            DEVELOPMENT_RUNTIME.code == code && DEVELOPMENT_RUNTIME.metadata == metadata,
            Error::Metadata,
        )
    }
    /// Public runtime identity, distinct from the selected contract compiler profile.
    pub fn runtime_fingerprint(&self) -> (String, String) {
        (
            self.runtime_code.clone(),
            hex::encode(&self.metadata.fingerprint),
        )
    }

    /// Attach only before the first sync. The seed never leaves this host adapter.
    pub fn attach_dust_seed(&self, root_seed: &[u8]) -> Result<()> {
        check(
            self.cache.borrow().is_none()
                && self.dust_secret.borrow().is_none()
                && matches!(root_seed.len(), 16 | 32),
            Error::Policy,
        )?;
        let path = "m/44'/2400'/0'/2/0".parse().map_err(|_| Error::Policy)?;
        let private = bip32::XPrv::derive_from_path(root_seed, &path).map_err(|_| Error::Policy)?;
        let derived = zeroize::Zeroizing::new(<[u8; 32]>::from(private.private_key().to_bytes()));
        *self.dust_secret.borrow_mut() = Some(DustSecretKey::derive_secret_key(&derived));
        Ok(())
    }
}
