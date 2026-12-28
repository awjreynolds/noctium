use super::*;

impl WitnessContractTarget {
    /// Restore the retained deployment identity from its SDK60 journal after a host restart.
    pub async fn restore_deployment_from_journal(
        self,
        store: &impl client::JournalStore,
        deployment_attempt_id: &str,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        let attempt = client::SubmissionAttempt::recover(store, deployment_attempt_id)
            .await
            .map_err(Error::Client)?;
        self.restore_deployment(&attempt, ttl, rng)
            .map_err(Error::Proof)
    }
}
