use super::{NativeIntent, PreparedOperationMapDeployment};
use crate::Db;
use anyhow::{Result, ensure};
use base_crypto::time::Timestamp;
use ledger::structure::ContractDeploy;
use onchain_runtime::state::ContractMaintenanceAuthority;
use rand::{CryptoRng, Rng};

impl PreparedOperationMapDeployment {
    pub(crate) fn from_deployment(
        contract: String,
        deployment: ContractDeploy<Db>,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        ensure!(ttl > 0, "TTL must be explicit Unix seconds");
        let address = hex::encode(deployment.address().0.0);
        let intent = NativeIntent::empty(rng, Timestamp::from_secs(ttl)).add_deploy(deployment);
        Ok(Self {
            intent,
            address,
            contract,
        })
    }

    pub(crate) fn with_retained_deployment(
        &self,
        deployment: ContractDeploy<Db>,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        ensure!(
            deployment.initial_state == self.ready_state()?,
            "retained deployment differs from authenticated initialization"
        );
        Self::from_deployment(self.contract.clone(), deployment, ttl, rng)
    }

    pub(crate) fn with_authority(
        &self,
        authority: ContractMaintenanceAuthority,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        ensure!(ttl > 0, "TTL must be explicit Unix seconds");
        Ok(self.with_bootstrap_state(self.ready_state()?, authority, ttl, rng))
    }
}
