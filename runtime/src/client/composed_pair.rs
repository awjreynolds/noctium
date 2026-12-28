//! Two host-authorized journals for one ordered native call pair.
use super::*;

struct Writer {
    attempt: SubmissionAttempt,
    runtime: host::Runtime,
}

impl Writer {
    fn bind(
        bound: BoundTransaction,
        (address, entry): (String, String),
        id: &str,
        mut runtime: host::Runtime,
        kind: RecoveryKind,
    ) -> Result<Self> {
        require(runtime.has_target(&address, &entry), Error::Identity)?;
        require(runtime.has_staged_writes(), Error::State)?;
        let attempt = SubmissionAttempt::bind(bound, id, &mut runtime, kind, address)?;
        Ok(Self { attempt, runtime })
    }

    fn namespace(&self) -> Result<String> {
        let journal: Private<serde_json::Value> =
            serde_json::from_slice(&self.attempt.record.journal).map_err(|_| Error::Identity)?;
        journal["namespace"]
            .as_str()
            .filter(|s| !s.is_empty())
            .map(str::to_owned)
            .ok_or(Error::Identity)
    }

    async fn advance(
        &mut self,
        phase: DurablePhase,
        event: &str,
        store: &impl JournalStore,
    ) -> Result<()> {
        let previous = self.attempt.record.phase;
        self.attempt.record.phase = phase;
        if let Err(error) = self.attempt.persist(store).await {
            self.attempt.record.phase = previous;
            return Err(error);
        }
        self.attempt.notify(&mut self.runtime, event)?;
        Ok(())
    }
}

/// One authorized dispatch with two independently recoverable private outcomes.
/// Keep the ordered digest and both host preparation contexts in trusted storage
/// before dispatch. Exchanges are sequential. A conflict does not undo a commit.
pub struct ComposedPair {
    writers: [Writer; 2],
    dispatchable: bool,
}

impl ComposedPair {
    /// Both completed runtimes must stage writes for their respective calls.
    pub fn new(
        bound: BoundTransaction,
        caller_id: &str,
        caller: host::Runtime,
        callee_id: &str,
        callee: host::Runtime,
    ) -> Result<Self> {
        require(caller_id != callee_id, Error::Identity)?;
        let tx = tagged_deserialize(bound.bytes()).map_err(|_| Error::InvalidTransaction)?;
        let [first, second] = super::attempt::composed_subjects(&bound.data, &tx)?;
        let mut pair = Self {
            writers: [
                Writer::bind(
                    bound.clone(),
                    first,
                    caller_id,
                    caller,
                    RecoveryKind::PairCaller,
                )?,
                Writer::bind(bound, second, callee_id, callee, RecoveryKind::PairCallee)?,
            ],
            dispatchable: true,
        };
        require(
            pair.writers[0].namespace()? != pair.writers[1].namespace()?,
            Error::Identity,
        )?;
        let digest = pair.immutable_digest()?;
        for w in &mut pair.writers {
            w.attempt.record.pair_digest = Some(digest.clone());
        }
        Ok(pair)
    }

    /// Authenticate this value independently of the journal store on restart.
    pub fn immutable_digest(&self) -> Result<String> {
        let [a, b] = &self.writers;
        Ok(hash(
            format!(
                "noctium:composed-pair:1:{}:{}",
                a.attempt.record.subject_digest()?,
                b.attempt.record.subject_digest()?
            )
            .as_bytes(),
        ))
    }

    /// Reconstruct both host runtimes from their original grants and execution.
    /// A restart after the last Submitted write may only observe, never dispatch.
    pub async fn recover(
        store: &impl JournalStore,
        caller_id: &str,
        caller: host::Runtime,
        callee_id: &str,
        callee: host::Runtime,
        digest: &str,
    ) -> Result<Self> {
        require(
            canonical_hash(digest) && caller_id != callee_id,
            Error::Identity,
        )?;
        let first =
            SubmissionAttempt::recover_kind(store, caller_id, RecoveryKind::PairCaller).await?;
        let second =
            SubmissionAttempt::recover_kind(store, callee_id, RecoveryKind::PairCallee).await?;
        let dispatchable = second.record.phase == DurablePhase::Persisted;
        let mut pair = Self {
            writers: [
                Writer {
                    attempt: first,
                    runtime: caller,
                },
                Writer {
                    attempt: second,
                    runtime: callee,
                },
            ],
            dispatchable,
        };
        require(
            pair.immutable_digest()? == digest
                && pair
                    .writers
                    .iter()
                    .all(|w| w.attempt.record.pair_digest.as_deref() == Some(digest)),
            Error::Identity,
        )?;
        for w in &mut pair.writers {
            w.attempt.restore_runtime(&mut w.runtime)?;
        }
        Ok(pair)
    }

    /// Persist both before issuing one submission. A failed write requires a
    /// reload. If only the first preparation reached disk, reconstruct the same
    /// authorized pair and retry the idempotent preparation.
    pub async fn submit_once(
        &mut self,
        chain: &impl ChainAdapter,
        store: &impl JournalStore,
    ) -> Result<Submission> {
        require(self.dispatchable, Error::State)?;
        let tx = self.writers[0].attempt.transaction();
        chain
            .snapshot()
            .await
            .map_err(|_| Error::Network)?
            .validate(&tx.data.policy)?;
        self.dispatchable = false;
        for w in &mut self.writers {
            if w.attempt.record.phase == DurablePhase::Prepared {
                w.advance(DurablePhase::Persisted, "persisted", store)
                    .await?;
            }
        }
        for w in &mut self.writers {
            if w.attempt.record.phase == DurablePhase::Persisted {
                w.advance(DurablePhase::Submitted, "submitted", store)
                    .await?;
            }
            require(
                w.attempt.record.phase == DurablePhase::Submitted,
                Error::State,
            )?;
        }
        let outcome = chain.submit(&tx).await.unwrap_or(Submission::Uncertain);
        match outcome {
            Submission::Broadcast => {}
            Submission::Uncertain => {
                for w in &mut self.writers {
                    w.advance(DurablePhase::Uncertain, "uncertain", store)
                        .await?;
                }
            }
            Submission::Rejected => self.reject(store).await?,
        }
        Ok(outcome)
    }

    // A crash between writes can leave one rejected journal. Complete the
    // durable decision before asking the chain again or considering either CAS.
    async fn reject(&mut self, store: &impl JournalStore) -> Result<()> {
        require(
            self.writers.iter().all(|w| {
                matches!(
                    w.attempt.record.phase,
                    DurablePhase::Submitted | DurablePhase::Uncertain | DurablePhase::Rejected
                )
            }),
            Error::Receipt,
        )?;
        for w in &mut self.writers {
            if w.attempt.record.phase != DurablePhase::Rejected {
                w.advance(DurablePhase::Rejected, "rejected", store).await?;
            }
        }
        Ok(())
    }

    /// Authenticate both state slots in a single observation before either CAS.
    /// Returns caller then callee, including independently cached conflicts.
    pub async fn observe_and_commit(
        &mut self,
        chain: &impl ChainAdapter,
        store: &impl JournalStore,
    ) -> Result<Option<[CasReceipt; 2]>> {
        if self
            .writers
            .iter()
            .any(|w| w.attempt.record.phase == DurablePhase::Rejected)
        {
            self.reject(store).await?;
            return Err(Error::Rejected);
        }
        for w in &self.writers {
            require(
                matches!(
                    w.attempt.phase()?,
                    Phase::Submitted
                        | Phase::Uncertain
                        | Phase::AwaitingCas
                        | Phase::Committed
                        | Phase::Conflicted
                ),
                Error::State,
            )?;
            w.attempt.check_runtime_identity(&w.runtime)?;
        }
        let tx = self.writers[0].attempt.transaction();
        match chain.observe(&tx).await.map_err(|_| Error::Uncertain)? {
            Observation::Pending => return Ok(None),
            Observation::Merged => return Err(Error::IncludedElsewhere),
            Observation::Partial(_) => return Err(Error::Receipt),
            Observation::Superseded => return Err(Error::StateSuperseded),
            Observation::FailedInPart => return Err(Error::FailedInPart),
            Observation::ReportedExpired => return Err(Error::ReportedExpired),
            Observation::Rejected => {
                self.reject(store).await?;
                return Err(Error::Rejected);
            }
            Observation::Finalized(receipt) => tx.check_receipt(&receipt)?,
        }
        for w in &mut self.writers {
            if matches!(
                w.attempt.record.phase,
                DurablePhase::Submitted | DurablePhase::Uncertain
            ) {
                w.advance(DurablePhase::Accepted, "accepted", store).await?;
            }
            w.attempt.observed = true;
            if w.attempt.record.cas.is_none() {
                w.attempt.preflight_runtime_cas(&mut w.runtime, 1)?;
            }
        }
        let [a, b] = &mut self.writers;
        let first = a.attempt.commit_private(&mut a.runtime, store, 1).await?;
        let second = b.attempt.commit_private(&mut b.runtime, store, 1).await?;
        Ok(Some([first, second]))
    }
}
