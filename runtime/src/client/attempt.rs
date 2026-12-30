use super::*;

pub(super) fn composed_subjects(
    bound: &BoundData,
    transaction: &SealedTransaction,
) -> Result<[(String, String); 2]> {
    let invalid = Error::InvalidTransaction;
    let Transaction::Standard(standard) = transaction else {
        return Err(invalid);
    };
    let intent = standard.intents.get(&CONTRACT_SEGMENT).ok_or(invalid)?;
    require(
        bound.event == ContractEvent::Call
            && bound.checkpoint.is_none()
            && intent.actions.len() == 2
            && standard
                .intents
                .iter()
                .all(|item| *item.0 == CONTRACT_SEGMENT || item.1.actions.is_empty()),
        invalid,
    )?;
    let mut actions = intent.actions.iter_deref();
    let (Some(ContractAction::Call(caller)), Some(ContractAction::Call(callee))) =
        (actions.next(), actions.next())
    else {
        return Err(invalid);
    };
    require(
        caller.address != callee.address
            && crate::assembly::composition_parents(&[caller, callee])
                .is_ok_and(|parents| parents == [None, Some(0)]),
        invalid,
    )?;
    standard.sequencing_check().map_err(|_| invalid)?;

    let caller_address = hex::encode(caller.address.0.0);
    let callee_address = hex::encode(callee.address.0.0);
    require(
        caller_address == bound.contract_address
            && bound.call_counts.len() == 2
            && bound.call_counts.get(&caller_address) == Some(&1)
            && bound.call_counts.get(&callee_address) == Some(&1)
            && bound.secondary_states.len() == 1
            && !bound.expected_state.is_empty()
            && bound.expected_state.len() <= MAX_STATE
            && bound
                .secondary_states
                .get(&callee_address)
                .is_some_and(|state| !state.is_empty() && state.len() <= MAX_STATE),
        invalid,
    )?;
    Ok([
        (
            caller_address,
            String::from_utf8(caller.entry_point.0.clone()).map_err(|_| invalid)?,
        ),
        (
            callee_address,
            String::from_utf8(callee.entry_point.0.clone()).map_err(|_| invalid)?,
        ),
    ])
}

pub(super) fn journal_valid(journal: &serde_json::Value, identity: &JournalIdentity) -> Result<()> {
    let mut value = Private::new(journal.clone());
    let object = value.as_object_mut().ok_or(Error::Identity)?;
    require(
        object.len() == 9
            && object
                .remove("journalDigest")
                .and_then(|v| v.as_str().map(str::to_owned))
                .as_deref()
                == Some(identity.journal_digest.as_str()),
        Error::Identity,
    )?;
    let bytes = private_json_bytes(&*value).map_err(|_| Error::Identity)?;
    let mut digest = Sha256::new();
    digest.update(b"noctium.private-state-journal.v1\0");
    digest.update(&*bytes);
    require(
        hex::encode(digest.finalize()) == identity.journal_digest,
        Error::Identity,
    )
}

fn decode_record_data(bytes: &[u8], kind: RecoveryKind) -> Result<RecoveryRecord> {
    require(bytes.len() <= 32 * 1024 * 1024, Error::Persistence)?;
    let record: RecoveryRecord = serde_json::from_slice(bytes).map_err(|_| Error::Persistence)?;
    record.bound.policy.validate()?;
    require(
        record.version == kind.version()
            && record.bound.transaction.len() <= MAX_TRANSACTION
            && record.bound.expected_state.len() <= MAX_STATE
            && (matches!(kind, RecoveryKind::PairCaller | RecoveryKind::PairCallee)
                == record.pair_digest.is_some())
            && (!matches!(kind, RecoveryKind::Single)
                || (record.bound.call_counts.is_empty()
                    && record.bound.secondary_states.is_empty()))
            && record.journal.len() <= host::MAX_PRIVATE_BYTES,
        Error::Persistence,
    )?;
    Ok(record)
}

fn decode_record_transaction(record: &RecoveryRecord) -> Result<SealedTransaction> {
    let transaction: SealedTransaction =
        tagged_deserialize(record.bound.transaction.as_slice()).map_err(|_| Error::Persistence)?;
    require(
        encode(&transaction)? == record.bound.transaction
            && hex::encode(transaction.transaction_hash().0.0) == record.identity.transaction_id
            && record.bound.transaction_id == record.identity.transaction_id,
        Error::Identity,
    )?;
    Ok(transaction)
}

fn decode_record_journal(record: &RecoveryRecord) -> Result<Private<serde_json::Value>> {
    let journal: Private<serde_json::Value> =
        serde_json::from_slice(&record.journal).map_err(|_| Error::Identity)?;
    require(
        journal["attemptId"].as_str() == Some(&record.identity.attempt_id)
            && journal["transactionId"].as_str() == Some(&record.identity.transaction_id)
            && journal["baseRevision"].as_str() == Some(&record.identity.base_revision)
            && journal["journalDigest"].as_str() == Some(&record.identity.journal_digest),
        Error::Identity,
    )?;
    journal_valid(&journal, &record.identity)?;
    Ok(journal)
}

fn validate_record_identity(
    record: &RecoveryRecord,
    transaction: &SealedTransaction,
    journal: &Private<serde_json::Value>,
    kind: RecoveryKind,
) -> Result<String> {
    let Transaction::Standard(stx) = transaction else {
        return Err(Error::Identity);
    };
    let contract = stx.intents.get(&CONTRACT_SEGMENT).ok_or(Error::Identity)?;
    require(
        stx.network_id == record.bound.policy.network_id
            && hex::encode(
                contract
                    .erase_proofs()
                    .erase_signatures()
                    .intent_hash(CONTRACT_SEGMENT)
                    .0
                    .0,
            ) == record.bound.intent_id,
        Error::Identity,
    )?;
    let journal_address = match kind {
        RecoveryKind::Single => {
            require(contract.actions.len() == 1, Error::Identity)?;
            let (address, event) = match contract.actions.iter_deref().next() {
                Some(ContractAction::Deploy(deployment)) => {
                    (deployment.address(), ContractEvent::Deploy)
                }
                Some(ContractAction::Maintain(update)) => (update.address, ContractEvent::Maintain),
                Some(ContractAction::Call(call)) => {
                    require(
                        journal["entrypoint"].as_str().map(str::as_bytes)
                            == Some(call.entry_point.0.as_slice()),
                        Error::Identity,
                    )?;
                    (call.address, ContractEvent::Call)
                }
                None => return Err(Error::Identity),
            };
            require(
                record.bound.event == event
                    && record.bound.contract_address == hex::encode(address.0.0),
                Error::Identity,
            )?;
            hex::encode(address.0.0)
        }
        RecoveryKind::ComposedCallee | RecoveryKind::PairCaller | RecoveryKind::PairCallee => {
            let [caller, callee] =
                composed_subjects(&record.bound, transaction).map_err(|_| Error::Identity)?;
            let (address, entrypoint) = if matches!(kind, RecoveryKind::PairCaller) {
                caller
            } else {
                callee
            };
            require(
                journal["entrypoint"].as_str() == Some(&entrypoint)
                    && journal["writes"]
                        .as_object()
                        .is_some_and(|writes| !writes.is_empty()),
                Error::Identity,
            )?;
            address
        }
    };
    require(
        journal["contractAddress"].as_str() == Some(&journal_address),
        Error::Identity,
    )?;
    Ok(journal_address)
}

fn validate_record_checkpoint(
    record: &RecoveryRecord,
    transaction: &SealedTransaction,
) -> Result<()> {
    if let Some(prefix) = &record.bound.checkpoint {
        let (address, entrypoint, segments) =
            checkpoint_call(transaction).ok_or(Error::Identity)?;
        require(
            record.bound.event == ContractEvent::Call
                && record.bound.contract_address == address
                && prefix.entrypoint == entrypoint
                && prefix.segments == segments
                && prefix.state.len() <= MAX_STATE,
            Error::Identity,
        )?;
    }
    Ok(())
}

fn validate_partial_record(attempt: &SubmissionAttempt) -> Result<()> {
    match (attempt.record.phase, &attempt.record.partial_receipt) {
        (DurablePhase::PartiallyAccepted, Some(receipt)) => {
            require(attempt.record.cas.is_none(), Error::Persistence)?;
            attempt.transaction().check_partial_receipt(receipt)?;
        }
        (DurablePhase::PartiallyAccepted, None) | (_, Some(_)) => {
            return Err(Error::Persistence);
        }
        _ => {}
    }
    Ok(())
}

pub struct SubmissionAttempt {
    pub(super) record: RecoveryRecord,
    journal_address: String,
    pub(super) last_persisted: Option<PersistedVersion>,
    pub(super) observed: bool,
    #[cfg(feature = "localnet")]
    pub(crate) saved_inclusion: Option<crate::observed::ObservedInclusion>,
    /// The intent landed without an acceptable receipt, so the same bytes can never land again.
    pub(super) landed: bool,
}
fn initial_lifecycle(identity: &JournalIdentity) -> Result<Lifecycle> {
    let mut model = Lifecycle::new(identity.attempt_id.clone(), identity.base_revision.clone())
        .map_err(|_| Error::Identity)?;
    model
        .apply(Event::ExecutionSucceeded)
        .map_err(|_| Error::State)?;
    model
        .apply(Event::Bind {
            transaction_id: identity.transaction_id.clone(),
        })
        .map_err(|_| Error::Identity)?;
    Ok(model)
}

fn apply_durable_phase(
    model: &mut Lifecycle,
    phase: DurablePhase,
    identity: &JournalIdentity,
) -> Result<()> {
    let ids = || (identity.transaction_id.clone(), identity.attempt_id.clone());
    if phase != DurablePhase::Prepared && phase != DurablePhase::Cancelled {
        let (transaction_id, attempt_id) = ids();
        model
            .apply(Event::Persisted {
                transaction_id,
                attempt_id,
            })
            .map_err(|_| Error::State)?;
    }
    if matches!(
        phase,
        DurablePhase::Submitted
            | DurablePhase::Uncertain
            | DurablePhase::Accepted
            | DurablePhase::PartiallyAccepted
            | DurablePhase::Rejected
            | DurablePhase::Committed
            | DurablePhase::Conflicted
    ) {
        let (transaction_id, attempt_id) = ids();
        model
            .apply(Event::Submitted {
                transaction_id,
                attempt_id,
            })
            .map_err(|_| Error::State)?;
    }
    if phase == DurablePhase::Uncertain {
        let (transaction_id, attempt_id) = ids();
        model
            .apply(Event::Uncertain {
                transaction_id,
                attempt_id,
            })
            .map_err(|_| Error::State)?;
    }
    apply_outcome_phase(model, phase, identity)
}

fn apply_outcome_phase(
    model: &mut Lifecycle,
    phase: DurablePhase,
    identity: &JournalIdentity,
) -> Result<()> {
    let ids = || (identity.transaction_id.clone(), identity.attempt_id.clone());
    if matches!(
        phase,
        DurablePhase::Accepted | DurablePhase::Committed | DurablePhase::Conflicted
    ) {
        let (transaction_id, attempt_id) = ids();
        model
            .apply(Event::Accepted {
                transaction_id,
                attempt_id,
            })
            .map_err(|_| Error::State)?;
    }
    if phase == DurablePhase::Rejected {
        let (transaction_id, attempt_id) = ids();
        model
            .apply(Event::Rejected {
                transaction_id,
                attempt_id,
            })
            .map_err(|_| Error::State)?;
    }
    if phase == DurablePhase::PartiallyAccepted {
        let (transaction_id, attempt_id) = ids();
        model
            .apply(Event::PartiallyAccepted {
                transaction_id,
                attempt_id,
            })
            .map_err(|_| Error::State)?;
    }
    if phase == DurablePhase::Cancelled {
        model.apply(Event::Cancel).map_err(|_| Error::State)?;
    }
    Ok(())
}

fn apply_cas_phase(
    model: &mut Lifecycle,
    record: &RecoveryRecord,
    identity: &JournalIdentity,
) -> Result<()> {
    if matches!(
        record.phase,
        DurablePhase::Committed | DurablePhase::Conflicted
    ) {
        let cas = record.cas.as_ref().ok_or(Error::State)?;
        require(cas.identity == *identity, Error::Identity)?;
        require(
            cas.committed == (record.phase == DurablePhase::Committed),
            Error::Identity,
        )?;
        let (transaction_id, attempt_id) =
            (identity.transaction_id.clone(), identity.attempt_id.clone());
        let event = if cas.committed {
            Event::CasCommitted {
                transaction_id,
                attempt_id,
                base_revision: identity.base_revision.clone(),
                revision: cas.revision.clone(),
            }
        } else {
            Event::CasConflict {
                transaction_id,
                attempt_id,
                base_revision: identity.base_revision.clone(),
                revision: cas.revision.clone(),
            }
        };
        model.apply(event).map_err(|_| Error::State)?;
    }
    Ok(())
}

impl SubmissionAttempt {
    pub fn new(
        bound: BoundTransaction,
        attempt_id: &str,
        runtime: &mut host::Runtime,
    ) -> Result<Self> {
        require(
            bound.data.call_counts.is_empty() && bound.data.secondary_states.is_empty(),
            Error::InvalidTransaction,
        )?;
        let journal_address = bound.contract_address().to_owned();
        if bound.event() == ContractEvent::Call {
            let transaction: SealedTransaction =
                tagged_deserialize(bound.bytes()).map_err(|_| Error::InvalidTransaction)?;
            let Transaction::Standard(signed) = transaction else {
                return Err(Error::InvalidTransaction);
            };
            let intent = signed
                .intents
                .get(&CONTRACT_SEGMENT)
                .ok_or(Error::InvalidTransaction)?;
            require(intent.actions.len() == 1, Error::InvalidTransaction)?;
            let Some(ContractAction::Call(call)) = intent.actions.iter_deref().next() else {
                return Err(Error::InvalidTransaction);
            };
            let entrypoint =
                std::str::from_utf8(&call.entry_point.0).map_err(|_| Error::InvalidTransaction)?;
            require(
                runtime.has_target(&journal_address, entrypoint),
                Error::Identity,
            )?;
        }
        Self::bind(
            bound,
            attempt_id,
            runtime,
            RecoveryKind::Single,
            journal_address,
        )
    }

    /// Bind one callee journal to an already prepared caller-to-callee transaction.
    /// Full finality must match both predicted contract states before the journal CAS.
    pub fn new_composed_callee(
        bound: BoundTransaction,
        attempt_id: &str,
        runtime: &mut host::Runtime,
    ) -> Result<Self> {
        let transaction =
            tagged_deserialize(bound.bytes()).map_err(|_| Error::InvalidTransaction)?;
        let [_, (address, entrypoint)] = composed_subjects(&bound.data, &transaction)?;
        require(runtime.has_target(&address, &entrypoint), Error::Identity)?;
        require(runtime.has_staged_writes(), Error::State)?;
        Self::bind(
            bound,
            attempt_id,
            runtime,
            RecoveryKind::ComposedCallee,
            address,
        )
    }

    pub(super) fn bind(
        bound: BoundTransaction,
        attempt_id: &str,
        runtime: &mut host::Runtime,
        kind: RecoveryKind,
        journal_address: String,
    ) -> Result<Self> {
        runtime
            .notify(host::Notice {
                abi_version: 1,
                event: "bind".into(),
                attempt_id: attempt_id.into(),
                transaction_id: bound.transaction_id().into(),
            })
            .map_err(|_| Error::Identity)?;
        let journal = Private::new(runtime.private_journal().map_err(|_| Error::State)?);
        require(
            journal["contractAddress"].as_str() == Some(journal_address.as_str()),
            Error::Identity,
        )?;
        let identity: JournalIdentity = JournalIdentity {
            attempt_id: attempt_id.into(),
            transaction_id: bound.transaction_id().into(),
            base_revision: journal["baseRevision"]
                .as_str()
                .ok_or(Error::Identity)?
                .into(),
            journal_digest: journal["journalDigest"]
                .as_str()
                .ok_or(Error::Identity)?
                .into(),
        };
        journal_valid(&journal, &identity)?;
        let mut journal_bytes = private_json_bytes(&*journal).map_err(|_| Error::Persistence)?;
        let record = RecoveryRecord {
            version: kind.version(),
            pair_digest: None,
            bound: bound.data,
            identity,
            journal: std::mem::take(&mut *journal_bytes),
            phase: DurablePhase::Prepared,
            cas: None,
            partial_receipt: None,
        };
        let attempt = Self {
            record,
            journal_address,
            last_persisted: None,
            observed: false,
            #[cfg(feature = "localnet")]
            saved_inclusion: None,
            landed: false,
        };
        attempt.model()?;
        Ok(attempt)
    }
    pub async fn recover(store: &impl JournalStore, attempt_id: &str) -> Result<Self> {
        Self::recover_kind(store, attempt_id, RecoveryKind::Single).await
    }

    /// Restore a composed callee attempt pinned to its trusted immutable digest.
    pub async fn recover_composed_callee(
        store: &impl JournalStore,
        attempt_id: &str,
        expected_immutable_digest: &str,
    ) -> Result<Self> {
        require(canonical_hash(expected_immutable_digest), Error::Identity)?;
        let attempt = Self::recover_kind(store, attempt_id, RecoveryKind::ComposedCallee).await?;
        require(
            attempt.record.immutable_digest()? == expected_immutable_digest,
            Error::Identity,
        )?;
        Ok(attempt)
    }

    pub(super) async fn recover_kind(
        store: &impl JournalStore,
        attempt_id: &str,
        kind: RecoveryKind,
    ) -> Result<Self> {
        require(canonical_hash(attempt_id), Error::Identity)?;
        let loaded = match store.load(attempt_id).await {
            Ok(loaded) => loaded,
            Err(HostFailure) if store.is_absent(attempt_id).await => return Err(Error::NoRecord),
            Err(HostFailure) => return Err(Error::Persistence),
        };
        require(loaded.revision > 0, Error::Persistence)?;
        let attempt = Self::decode_record(&loaded.private_bytes, loaded.revision, kind)?;
        require(
            attempt.record.identity.attempt_id == attempt_id,
            Error::Identity,
        )?;
        Ok(attempt)
    }
    pub(super) fn decode_record(bytes: &[u8], revision: u64, kind: RecoveryKind) -> Result<Self> {
        let record = decode_record_data(bytes, kind)?;
        let transaction = decode_record_transaction(&record)?;
        let journal = decode_record_journal(&record)?;
        let journal_address = validate_record_identity(&record, &transaction, &journal, kind)?;
        validate_record_checkpoint(&record, &transaction)?;
        let attempt = Self {
            record,
            journal_address,
            last_persisted: Some(PersistedVersion {
                revision,
                record_sha256: hash(bytes),
            }),
            observed: false,
            #[cfg(feature = "localnet")]
            saved_inclusion: None,
            landed: false,
        };
        attempt.model()?;
        validate_partial_record(&attempt)?;
        Ok(attempt)
    }
    pub fn record(&self) -> &RecoveryRecord {
        &self.record
    }
    pub fn transaction(&self) -> BoundTransaction {
        BoundTransaction {
            finalized_hash: None,
            data: self.record.bound.clone(),
        }
    }
    /// Record in this handle that the intent is spent. The journal keeps its Submitted or Uncertain
    /// phase, because a later restart must observe the chain again before it reports an outcome.
    fn mark_landed(&mut self, outcome: Error) -> Error {
        self.landed = true;
        outcome
    }
    /// Keep what this handle observed after it reloads the same attempt.
    pub(crate) fn keep_landed(&mut self, previous: &Self) {
        self.landed |= previous.landed;
    }
    pub(crate) fn never_persisted(&self) -> bool {
        self.record.phase == DurablePhase::Prepared && self.last_persisted.is_none()
    }
    /// Whether the journal acknowledged exactly the record that this attempt holds now.
    pub(crate) fn is_acknowledged(&self) -> bool {
        let Ok(bytes) = self.record.private_bytes() else {
            return false;
        };
        self.last_persisted
            .as_ref()
            .is_some_and(|saved| saved.record_sha256 == hash(&bytes))
    }
    pub fn phase(&self) -> Result<Phase> {
        Ok(self.model()?.phase())
    }
    fn model(&self) -> Result<Lifecycle> {
        let identity = &self.record.identity;
        let mut model = initial_lifecycle(identity)?;
        apply_durable_phase(&mut model, self.record.phase, identity)?;
        apply_cas_phase(&mut model, &self.record, identity)?;
        Ok(model)
    }
    pub(super) fn notify(&self, runtime: &mut host::Runtime, event: &str) -> Result<bool> {
        runtime
            .notify(host::Notice {
                abi_version: 1,
                event: event.into(),
                attempt_id: self.record.identity.attempt_id.clone(),
                transaction_id: self.record.identity.transaction_id.clone(),
            })
            .map_err(|_| Error::State)
    }
    pub(crate) async fn persist_for_submission(&mut self, store: &impl JournalStore) -> Result<()> {
        if self.record.phase == DurablePhase::Prepared {
            self.record.phase = DurablePhase::Persisted;
        }
        self.persist(store).await
    }

    pub(super) async fn persist(&mut self, store: &impl JournalStore) -> Result<()> {
        let bytes = self.record.private_bytes()?;
        let kind = RecoveryKind::of_version(self.record.version).ok_or(Error::Persistence)?;
        Self::decode_record(&bytes, 1, kind).map_err(|_| Error::InvalidTransaction)?;
        let digest = hash(&bytes);
        let previous = self.last_persisted.as_ref();
        let ack = store
            .persist(&self.record, previous.map(|old| old.revision))
            .await
            .map_err(|_| Error::Persistence)?;
        let valid_revision = match previous {
            None => ack.revision > 0,
            Some(old) if old.record_sha256 == digest => ack.revision == old.revision,
            Some(old) => old.revision.checked_add(1) == Some(ack.revision),
        };
        require(
            ack.identity == self.record.identity && ack.record_sha256 == digest && valid_revision,
            Error::Identity,
        )?;
        self.last_persisted = Some(PersistedVersion {
            revision: ack.revision,
            record_sha256: digest,
        });
        Ok(())
    }
    /// Before retry, restore a host runtime with the same prepared reads/writes and replay
    /// notifications. A changed journal is rejected even when attempt/transaction IDs match.
    pub fn restore_runtime(&self, runtime: &mut host::Runtime) -> Result<()> {
        let journal: Private<serde_json::Value> =
            serde_json::from_slice(&self.record.journal).map_err(|_| Error::Identity)?;
        require(
            journal["entrypoint"]
                .as_str()
                .is_some_and(|entrypoint| runtime.has_target(&self.journal_address, entrypoint)),
            Error::Identity,
        )?;
        self.notify(runtime, "bind")?;
        require(
            *Private::new(runtime.private_journal().map_err(|_| Error::State)?) == *journal,
            Error::Identity,
        )?;
        if self.record.phase != DurablePhase::Prepared
            && self.record.phase != DurablePhase::Cancelled
        {
            self.notify(runtime, "persisted")?;
        }
        if matches!(
            self.record.phase,
            DurablePhase::Submitted
                | DurablePhase::Uncertain
                | DurablePhase::Accepted
                | DurablePhase::PartiallyAccepted
                | DurablePhase::Committed
                | DurablePhase::Conflicted
                | DurablePhase::Rejected
        ) {
            self.notify(runtime, "submitted")?;
        }
        if self.record.phase == DurablePhase::Uncertain {
            self.notify(runtime, "uncertain")?;
        }
        if matches!(
            self.record.phase,
            DurablePhase::Accepted | DurablePhase::Committed | DurablePhase::Conflicted
        ) {
            self.notify(runtime, "accepted")?;
        }
        if self.record.phase == DurablePhase::Rejected {
            self.notify(runtime, "rejected")?;
        }
        if self.record.phase == DurablePhase::PartiallyAccepted {
            self.notify(runtime, "partially_accepted")?;
        }
        if self.record.phase == DurablePhase::Cancelled {
            runtime.cancel().map_err(|_| Error::State)?;
        }
        Ok(())
    }
    #[cfg(feature = "localnet")]
    pub(crate) fn check_observed_inclusion(
        &self,
        receipt: &crate::observed::ObservedInclusion,
    ) -> Result<()> {
        self.transaction().check_receipt(receipt)?;
        require(
            self.saved_inclusion
                .as_ref()
                .is_some_and(|saved| saved.matches(receipt)),
            Error::Receipt,
        )
    }

    pub async fn submit_once(
        &mut self,
        runtime: &mut host::Runtime,
        chain: &impl ChainAdapter,
        store: &impl JournalStore,
    ) -> Result<Submission> {
        self.check_runtime_identity(runtime)?;
        require(
            matches!(
                self.phase()?,
                Phase::Prepared | Phase::Submitted | Phase::Uncertain
            ) && !self.landed,
            Error::State,
        )?;
        // A Submitted or Uncertain record can follow a broadcast, also one before a crash.
        let first_broadcast = matches!(self.phase()?, Phase::Prepared);
        let snapshot = chain.snapshot().await.map_err(|_| Error::Network)?;
        snapshot.validate(&self.record.bound.policy)?;
        self.persist_for_submission(store).await?;
        self.notify(runtime, "persisted")?;
        self.record.phase = DurablePhase::Submitted;
        // A crash after this durable write is an unknown broadcast outcome. Recovery only
        // retransmits these exact bytes, never reconstructs a new funded transaction.
        self.persist(store).await?;
        self.notify(runtime, "submitted")?;
        let outcome = chain
            .submit(&self.transaction())
            .await
            .unwrap_or(Submission::Uncertain);
        // Refusing these bytes again says nothing about an earlier broadcast of them. Only a
        // correlated `Observation::Rejected` can end the attempt then.
        let outcome = match outcome {
            Submission::Rejected if !first_broadcast => Submission::Uncertain,
            outcome => outcome,
        };
        match outcome {
            Submission::Broadcast => {}
            Submission::Rejected => {
                self.record.phase = DurablePhase::Rejected;
                self.notify(runtime, "rejected")?;
            }
            Submission::Uncertain => {
                self.record.phase = DurablePhase::Uncertain;
                self.notify(runtime, "uncertain")?;
            }
        }
        self.persist(store).await?;
        Ok(outcome)
    }
    pub async fn observe_once(
        &mut self,
        runtime: &mut host::Runtime,
        chain: &impl ChainAdapter,
        store: &impl JournalStore,
    ) -> Result<Option<ObservedReceipt>> {
        self.check_runtime_identity(runtime)?;
        if let Some(receipt) = self.record.partial_receipt.clone() {
            // Retry the durable acknowledgement after an interrupted observation.
            self.persist(store).await?;
            self.notify(runtime, "partially_accepted")?;
            return Ok(Some(ObservedReceipt::Partial(receipt)));
        }
        let phase = self.phase()?;
        require(
            matches!(
                phase,
                Phase::Submitted
                    | Phase::Uncertain
                    | Phase::AwaitingCas
                    | Phase::Committed
                    | Phase::Conflicted
            ),
            Error::State,
        )?;
        match chain
            .observe(&self.transaction())
            .await
            .map_err(|_| Error::Uncertain)?
        {
            Observation::Pending => Ok(None),
            Observation::Merged => Err(self.mark_landed(Error::IncludedElsewhere)),
            Observation::Superseded => Err(self.mark_landed(Error::StateSuperseded)),
            Observation::FailedInPart => Err(self.mark_landed(Error::FailedInPart)),
            Observation::ReportedExpired => {
                require(
                    matches!(phase, Phase::Submitted | Phase::Uncertain),
                    Error::Receipt,
                )?;
                Err(Error::ReportedExpired)
            }
            Observation::Rejected => {
                require(
                    matches!(phase, Phase::Submitted | Phase::Uncertain),
                    Error::Receipt,
                )?;
                self.record.phase = DurablePhase::Rejected;
                self.notify(runtime, "rejected")?;
                self.persist(store).await?;
                Err(Error::Rejected)
            }
            Observation::Finalized(receipt) => {
                self.transaction().check_receipt(&receipt)?;
                self.observed = true;
                #[cfg(feature = "localnet")]
                {
                    self.saved_inclusion = None;
                }
                if !matches!(phase, Phase::Committed | Phase::Conflicted) {
                    self.record.phase = DurablePhase::Accepted;
                    self.notify(runtime, "accepted")?;
                    self.persist(store).await?;
                }
                Ok(Some(ObservedReceipt::Full(receipt)))
            }
            Observation::Partial(receipt) => {
                require(
                    matches!(phase, Phase::Submitted | Phase::Uncertain),
                    Error::Receipt,
                )?;
                self.transaction().check_partial_receipt(&receipt)?;
                self.record.phase = DurablePhase::PartiallyAccepted;
                self.record.partial_receipt = Some(receipt.clone());
                self.persist(store).await?;
                self.notify(runtime, "partially_accepted")?;
                Ok(Some(ObservedReceipt::Partial(receipt)))
            }
        }
    }
    pub async fn commit_private(
        &mut self,
        runtime: &mut host::Runtime,
        store: &impl JournalStore,
        request_id: u64,
    ) -> Result<CasReceipt> {
        require(
            matches!(
                self.phase()?,
                Phase::AwaitingCas | Phase::Committed | Phase::Conflicted
            ),
            Error::State,
        )?;
        self.check_runtime_identity(runtime)?;
        require(self.observed, Error::Receipt)?;
        if matches!(self.phase()?, Phase::Committed | Phase::Conflicted) {
            let receipt = self.record.cas.as_ref().ok_or(Error::State)?.clone();
            self.persist(store).await?;
            if !runtime.matches_cas(receipt.committed, &receipt.revision) {
                self.preflight_runtime_cas(runtime, request_id)?;
                self.runtime_cas(runtime, &receipt, request_id)?;
            }
            return Ok(receipt);
        }
        self.preflight_runtime_cas(runtime, request_id)?;
        // Check the current durable revision before an external private-state mutation.
        self.persist(store).await?;
        let receipt = store
            .compare_exchange(&self.record)
            .await
            .map_err(|_| Error::Persistence)?;
        require(receipt.identity == self.record.identity, Error::Identity)?;
        let mut model = self.model()?;
        let id = &receipt.identity;
        let event = if receipt.committed {
            Event::CasCommitted {
                transaction_id: id.transaction_id.clone(),
                attempt_id: id.attempt_id.clone(),
                base_revision: id.base_revision.clone(),
                revision: receipt.revision.clone(),
            }
        } else {
            Event::CasConflict {
                transaction_id: id.transaction_id.clone(),
                attempt_id: id.attempt_id.clone(),
                base_revision: id.base_revision.clone(),
                revision: receipt.revision.clone(),
            }
        };
        model.apply(event).map_err(|_| Error::Identity)?;
        self.record.phase = if receipt.committed {
            DurablePhase::Committed
        } else {
            DurablePhase::Conflicted
        };
        self.record.cas = Some(receipt.clone());
        // The store's CAS atomically retains its idempotency receipt with private writes.
        // Retain that validated receipt durably before the fallible runtime acknowledgement.
        self.persist(store).await?;
        self.runtime_cas(runtime, &receipt, request_id)?;
        Ok(receipt)
    }
    pub(super) fn check_runtime_identity(&self, runtime: &host::Runtime) -> Result<()> {
        let id = &self.record.identity;
        require(
            runtime.matches_journal(
                &id.attempt_id,
                &id.transaction_id,
                &id.base_revision,
                &self.journal_address,
                &id.journal_digest,
            ),
            Error::Identity,
        )
    }
    pub(super) fn preflight_runtime_cas(
        &self,
        runtime: &mut host::Runtime,
        request_id: u64,
    ) -> Result<()> {
        self.check_runtime_identity(runtime)?;
        require(
            runtime.public_status()["phase"] == "awaiting_cas",
            Error::State,
        )?;
        let current = Private::new(runtime.private_journal().map_err(|_| Error::State)?);
        let recorded: Private<serde_json::Value> =
            serde_json::from_slice(&self.record.journal).map_err(|_| Error::Identity)?;
        require(*current == *recorded, Error::Identity)?;
        runtime.begin_cas(request_id).map_err(|_| Error::State)?;
        let metadata = runtime.cas_metadata().ok_or(Error::State)?;
        require(
            metadata["id"].as_u64() == Some(request_id)
                && metadata["operation"] == host::CAS
                && metadata["schema"] == host::CAS_SCHEMA
                && metadata["capability"].as_str().is_some(),
            Error::Identity,
        )
    }
    fn runtime_cas(
        &self,
        runtime: &mut host::Runtime,
        receipt: &CasReceipt,
        request_id: u64,
    ) -> Result<()> {
        let id = &receipt.identity;
        runtime.begin_cas(request_id).map_err(|_| Error::State)?;
        let metadata = runtime.cas_metadata().ok_or(Error::State)?;
        require(metadata["id"].as_u64() == Some(request_id), Error::Identity)?;
        runtime.finish_cas(request_id, Some(host::CAS), metadata["capability"].as_str(), Some(host::CAS_SCHEMA), serde_json::json!({"attemptId":id.attempt_id,"transactionId":id.transaction_id,"baseRevision":id.base_revision,"journalDigest":id.journal_digest,"revision":receipt.revision,"outcome":if receipt.committed {"committed"} else {"conflict"}})).map_err(|_| Error::Identity)
    }
    pub async fn cancel(
        &mut self,
        runtime: &mut host::Runtime,
        store: &impl JournalStore,
    ) -> Result<()> {
        self.check_runtime_identity(runtime)?;
        self.model()?
            .apply(Event::Cancel)
            .map_err(|_| Error::CancellationAfterBroadcast)?;
        runtime.cancel().map_err(|_| Error::State)?;
        self.record.phase = DurablePhase::Cancelled;
        self.persist(store).await
    }
    pub async fn deadline(
        &mut self,
        runtime: &mut host::Runtime,
        store: &impl JournalStore,
    ) -> Result<()> {
        self.check_runtime_identity(runtime)?;
        match self.phase()? {
            Phase::Prepared => {
                self.cancel(runtime, store).await?;
            }
            Phase::Submitted | Phase::Uncertain => {
                self.record.phase = DurablePhase::Uncertain;
                self.notify(runtime, "uncertain")?;
                self.persist(store).await?;
            }
            _ => {}
        }
        Err(Error::Deadline)
    }
}
