//! Owned native client tasks. Transport, wallet, approval and durable stores are explicit services.
use crate::{
    assembly::NativeIntent,
    client::{
        self, BoundTransaction, CasReceipt, ChainAdapter, FinalizedReceipt, FundingAdapter,
        HostFailure, JournalStore, NetworkPolicy, Observation, ObservedReceipt, RecoveryRecord,
        SigningAdapter, Snapshot, StoreAcknowledgement, StoredRecord, Submission,
        SubmissionAttempt,
    },
    funding::{SealedTransaction, UnsealedTransaction},
    host,
    host::private_json::{Private, private_json_bytes},
    lifecycle::Phase,
    proof::{
        ContractStateBinding, CurrentStateContext, ProvedIntent, ProvedNativeIntent,
        WitnessContractTarget,
    },
};
use futures::{Future, channel::oneshot, task::noop_waker};
use serde::Deserialize;
use serde_json::{Value as Json, json};
use std::{
    collections::BTreeMap,
    pin::Pin,
    sync::{
        Arc, Mutex,
        atomic::{AtomicU64, Ordering},
    },
    task::{Context, Poll},
};
use zeroize::Zeroizing;
/// Host requests that one command may make. A new command starts a new budget.
const MAX_REQUESTS: usize = 1024;
fn require(condition: bool, error: client::Error) -> Result<(), client::Error> {
    if condition { Ok(()) } else { Err(error) }
}
static NEXT_REQUEST: AtomicU64 = AtomicU64::new(1);
#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct Capabilities {
    pub chain: String,
    pub funding: String,
    pub signing: String,
    pub journal: String,
}
impl Capabilities {
    pub fn validate(&self) -> bool {
        [&self.chain, &self.funding, &self.signing, &self.journal]
            .iter()
            .all(|s| {
                !s.is_empty()
                    && s.len() <= 128
                    && s.bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b"._-".contains(&b))
            })
    }
}
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct Descriptor {
    pub abi_version: u32,
    #[serde(deserialize_with = "policy")]
    pub policy: NetworkPolicy,
    pub capabilities: Capabilities,
}
pub(crate) fn policy<'de, D: serde::Deserializer<'de>>(d: D) -> Result<NetworkPolicy, D::Error> {
    #[derive(Deserialize)]
    #[serde(rename_all = "camelCase", deny_unknown_fields)]
    struct Wire {
        network_id: String,
        genesis: String,
        spec_version: u32,
        transaction_version: u32,
        profile: String,
        max_dust: String,
    }
    let w = Wire::deserialize(d)?;
    let amount = w
        .max_dust
        .parse::<u128>()
        .ok()
        .filter(|v| v.to_string() == w.max_dust && *v > 0)
        .ok_or_else(|| serde::de::Error::custom("invalid_native_budget"))?;
    Ok(NetworkPolicy {
        network_id: w.network_id,
        genesis: w.genesis,
        spec_version: w.spec_version,
        transaction_version: w.transaction_version,
        profile: w.profile,
        max_dust: amount,
    })
}
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct Setup {
    pub host_context: host::Context,
    pub stages: Vec<host::Stage>,
}
pub(crate) enum Contract {
    Call {
        intent: ProvedNativeIntent,
        /// The parameters that set the gas of this call.
        chain_parameters: Box<ledger::structure::LedgerParameters>,
    },
    Deployment {
        intent: ProvedNativeIntent,
        entrypoint: String,
    },
    /// Proof-free maintenance action. `entrypoint` names its local host journal target.
    Maintenance {
        intent: ProvedNativeIntent,
        entrypoint: String,
    },
}
impl Contract {
    fn intent(&self) -> &ProvedNativeIntent {
        match self {
            Self::Call { intent, .. }
            | Self::Deployment { intent, .. }
            | Self::Maintenance { intent, .. } => intent,
        }
    }

    pub(crate) fn call(proved: &ProvedIntent) -> Self {
        Self::Call {
            intent: proved.native().clone(),
            chain_parameters: Box::new(proved.chain_parameters().clone()),
        }
    }
}
fn snapshot_copy(s: &Snapshot) -> Snapshot {
    Snapshot {
        chain: s.chain.clone(),
        finalized_hash: s.finalized_hash.clone(),
        height: s.height,
        state: s.state.clone(),
        block: s.block.clone(),
    }
}
fn record_copy(r: &RecoveryRecord) -> Result<RecoveryRecord, HostFailure> {
    serde_json::from_slice(&r.private_bytes().map_err(|_| HostFailure)?).map_err(|_| HostFailure)
}
pub(crate) fn recovery_host_context(context: &[u8]) -> Result<host::Context, client::Error> {
    let value: Private<Json> =
        serde_json::from_slice(context).map_err(|_| client::Error::Identity)?;
    let context = match value.get("recoveryVersion") {
        Some(_) => &value["context"],
        None => &*value,
    };
    host::Context::deserialize(context).map_err(|_| client::Error::Identity)
}
#[cfg_attr(
    not(feature = "localnet"),
    allow(
        dead_code,
        reason = "only the localnet adapter funds from the snapshot; the client checks every reply"
    )
)]
pub(crate) enum RequestData {
    Snapshot,
    Fund {
        contract: ProvedNativeIntent,
        snapshot: Snapshot,
    },
    Sign {
        transaction: UnsealedTransaction,
        snapshot: Snapshot,
    },
    Submit(BoundTransaction),
    Observe(BoundTransaction),
    Load(String),
    Persist {
        record: RecoveryRecord,
        expected_revision: Option<u64>,
    },
    Cas(RecoveryRecord),
}
#[expect(
    clippy::large_enum_variant,
    reason = "Pass the owned snapshot directly between the host adapter and its single pending request"
)]
pub(crate) enum ServiceReply {
    Snapshot(Snapshot),
    Funded(UnsealedTransaction),
    Signed(SealedTransaction),
    Submitted(Submission),
    Observed(Observation),
    Loaded(StoredRecord),
    /// The journal holds no record for the requested attempt.
    Absent,
    Persisted(StoreAcknowledgement),
    Cas(CasReceipt),
    Failure,
}
// A preparation binds both wallet decisions to the same local host context
// and primary contract action, before a transaction identifier exists.
struct ApprovalSubject {
    intent_sha256: String,
    attempt_id: String,
    contract_address: String,
    /// Only a call transaction names an entrypoint.
    entrypoint: Option<String>,
    event: client::ContractEvent,
}
pub(crate) struct Request {
    pub id: u64,
    pub operation: &'static str,
    pub capability: String,
    pub schema: &'static str,
    pub policy: NetworkPolicy,
    pub data: RequestData,
    approval: Option<Arc<ApprovalSubject>>,
}
impl Request {
    pub fn metadata(&self) -> Json {
        let mut metadata = json!({
            "abiVersion": 1,
            "status": "need_host",
            "requestId": self.id.to_string(),
            "operation": self.operation,
            "capability": self.capability,
            "schema": self.schema,
            "profile": crate::profile::NAME,
            "hasPrivateArguments": matches!(self.data, RequestData::Fund { .. } | RequestData::Sign { .. }
                | RequestData::Load(_) | RequestData::Persist { .. } | RequestData::Cas(_)),
        });
        if let Some(subject) = &self.approval {
            metadata["intentSha256"] = json!(subject.intent_sha256);
            metadata["attemptId"] = json!(subject.attempt_id);
            metadata["contractAddress"] = json!(subject.contract_address);
            metadata["entrypoint"] = json!(subject.entrypoint);
            metadata["event"] = json!(subject.event);
            metadata["networkId"] = json!(self.policy.network_id);
            metadata["maxDust"] = json!(self.policy.max_dust.to_string());
        }
        metadata
    }
    pub(crate) fn approval_digest(&self) -> Option<&str> {
        self.approval.as_ref().map(|s| s.intent_sha256.as_str())
    }
    pub fn accepts(&self, reply: &ServiceReply) -> bool {
        matches!(
            (&self.data, reply),
            (_, ServiceReply::Failure)
                | (RequestData::Snapshot, ServiceReply::Snapshot(_))
                | (RequestData::Fund { .. }, ServiceReply::Funded(_))
                | (RequestData::Sign { .. }, ServiceReply::Signed(_))
                | (RequestData::Submit(_), ServiceReply::Submitted(_))
                | (RequestData::Observe(_), ServiceReply::Observed(_))
                | (
                    RequestData::Load(_),
                    ServiceReply::Loaded(_) | ServiceReply::Absent
                )
                | (RequestData::Persist { .. }, ServiceReply::Persisted(_))
                | (RequestData::Cas(_), ServiceReply::Cas(_))
        )
    }
    pub fn private_bytes(&self) -> Result<Zeroizing<Vec<u8>>, client::Error> {
        match &self.data {
            RequestData::Persist { record, .. } | RequestData::Cas(record) => {
                record.private_bytes()
            }
            RequestData::Fund { contract, .. } => encode(contract).map(Zeroizing::new),
            RequestData::Sign { transaction, .. } => encode(transaction).map(Zeroizing::new),
            RequestData::Load(attempt) => Ok(Zeroizing::new(attempt.as_bytes().to_vec())),
            _ => Err(client::Error::State),
        }
    }
}
pub(crate) fn intent_sha256(intent: &ProvedNativeIntent) -> Result<String, client::Error> {
    Ok(crate::artifacts::digest(&Zeroizing::new(encode(intent)?)))
}
fn encode<T: serialize::Serializable + serialize::Tagged>(v: &T) -> Result<Vec<u8>, client::Error> {
    let mut b = Vec::new();
    serialize::tagged_serialize(v, &mut b).map_err(|_| client::Error::InvalidTransaction)?;
    Ok(b)
}
struct Pending {
    request: Arc<Request>,
    sender: oneshot::Sender<ServiceReply>,
}
#[derive(Default)]
struct Mailbox {
    pending: Option<Pending>,
    count: usize,
    /// The latest request was a journal write. Its reply is checked before the next request.
    unsettled_write: bool,
    /// The latest load reply said that the journal holds no such record.
    absent: bool,
}
#[derive(Clone)]
struct Adapter {
    mailbox: Arc<Mutex<Mailbox>>,
    capabilities: Capabilities,
    policy: NetworkPolicy,
    approval: Option<Arc<ApprovalSubject>>,
}
impl Adapter {
    async fn exchange(&self, data: RequestData) -> Result<ServiceReply, HostFailure> {
        let (operation, capability, schema) = match &data {
            RequestData::Snapshot => (
                "chain.snapshot.v1",
                &self.capabilities.chain,
                "native.snapshot.v1",
            ),
            RequestData::Fund { .. } => (
                "funding.native.v1",
                &self.capabilities.funding,
                "native.unsealed-transaction.v1",
            ),
            RequestData::Sign { .. } => (
                "approval.sign.v1",
                &self.capabilities.signing,
                "native.sealed-transaction.v1",
            ),
            RequestData::Submit(_) => (
                "chain.submit.v1",
                &self.capabilities.chain,
                "native.submission.v1",
            ),
            RequestData::Observe(_) => (
                "chain.observe.v1",
                &self.capabilities.chain,
                "native.finalized-receipt.v1",
            ),
            RequestData::Load(_) => (
                "journal.load.v1",
                &self.capabilities.journal,
                "native.trusted-record.v1",
            ),
            RequestData::Persist { .. } => (
                "journal.persist.v1",
                &self.capabilities.journal,
                "native.durable-ack.v1",
            ),
            RequestData::Cas(_) => (
                "private_state.compare_exchange.v1",
                &self.capabilities.journal,
                "native.cas-receipt.v1",
            ),
        };
        let approval = match &data {
            RequestData::Fund { .. } | RequestData::Sign { .. } => {
                Some(self.approval.clone().ok_or(HostFailure)?)
            }
            _ => None,
        };
        let (sender, receiver) = oneshot::channel();
        {
            let mut m = self.mailbox.lock().map_err(|_| HostFailure)?;
            if m.pending.is_some() || m.count >= MAX_REQUESTS {
                return Err(HostFailure);
            }
            let id = NEXT_REQUEST
                .try_update(Ordering::Relaxed, Ordering::Relaxed, |v| v.checked_add(1))
                .map_err(|_| HostFailure)?;
            m.count += 1;
            m.unsettled_write = matches!(data, RequestData::Persist { .. } | RequestData::Cas(_));
            m.pending = Some(Pending {
                request: Arc::new(Request {
                    approval,
                    id,
                    operation,
                    capability: capability.clone(),
                    schema,
                    policy: self.policy.clone(),
                    data,
                }),
                sender,
            });
        }
        receiver.await.map_err(|_| HostFailure)
    }
}
impl Adapter {
    /// Give a new command its own request budget and outcome.
    fn begin_command(&self) -> Result<(), client::Error> {
        let mut mailbox = self.mailbox.lock().map_err(|_| client::Error::State)?;
        *mailbox = Mailbox::default();
        Ok(())
    }

    fn confirmed_absent(&self) -> bool {
        self.mailbox
            .lock()
            .is_ok_and(|mailbox| mailbox.absent && !mailbox.unsettled_write)
    }

    fn has_unsettled_write(&self) -> bool {
        self.mailbox
            .lock()
            .map_or(true, |mailbox| mailbox.unsettled_write)
    }
}
impl ChainAdapter for Adapter {
    async fn snapshot(&self) -> Result<Snapshot, HostFailure> {
        match self.exchange(RequestData::Snapshot).await? {
            ServiceReply::Snapshot(s) => Ok(s),
            _ => Err(HostFailure),
        }
    }
    async fn submit(&self, t: &BoundTransaction) -> Result<Submission, HostFailure> {
        match self.exchange(RequestData::Submit(t.clone())).await? {
            ServiceReply::Submitted(s) => Ok(s),
            _ => Err(HostFailure),
        }
    }
    async fn observe(&self, t: &BoundTransaction) -> Result<Observation, HostFailure> {
        match self.exchange(RequestData::Observe(t.clone())).await? {
            ServiceReply::Observed(s) => Ok(s),
            _ => Err(HostFailure),
        }
    }
}
impl FundingAdapter for Adapter {
    async fn fund(
        &self,
        c: &ProvedNativeIntent,
        s: &Snapshot,
        p: &NetworkPolicy,
    ) -> Result<UnsealedTransaction, HostFailure> {
        if *p != self.policy {
            return Err(HostFailure);
        }
        match self
            .exchange(RequestData::Fund {
                contract: c.clone(),
                snapshot: snapshot_copy(s),
            })
            .await?
        {
            ServiceReply::Funded(t) => Ok(t),
            _ => Err(HostFailure),
        }
    }
}
impl SigningAdapter for Adapter {
    async fn approve_and_sign(
        &self,
        t: &UnsealedTransaction,
        s: &Snapshot,
        p: &NetworkPolicy,
    ) -> Result<SealedTransaction, HostFailure> {
        if *p != self.policy {
            return Err(HostFailure);
        }
        match self
            .exchange(RequestData::Sign {
                transaction: t.clone(),
                snapshot: snapshot_copy(s),
            })
            .await?
        {
            ServiceReply::Signed(t) => Ok(t),
            _ => Err(HostFailure),
        }
    }
}
impl JournalStore for Adapter {
    async fn load(&self, id: &str) -> Result<StoredRecord, HostFailure> {
        match self.exchange(RequestData::Load(id.into())).await? {
            ServiceReply::Loaded(r) => Ok(r),
            ServiceReply::Absent => {
                self.mailbox.lock().map_err(|_| HostFailure)?.absent = true;
                Err(HostFailure)
            }
            _ => Err(HostFailure),
        }
    }
    async fn is_absent(&self, _: &str) -> bool {
        self.mailbox.lock().is_ok_and(|mailbox| mailbox.absent)
    }
    async fn persist(
        &self,
        r: &RecoveryRecord,
        expected_revision: Option<u64>,
    ) -> Result<StoreAcknowledgement, HostFailure> {
        let initial = expected_revision.is_none();
        let request = || -> Result<_, HostFailure> {
            Ok(RequestData::Persist {
                record: record_copy(r)?,
                expected_revision,
            })
        };
        let mut reply = self.exchange(request()?).await?;
        // Retry only the initial journal write, before broadcast. A fresh request ID
        // prevents a late acknowledgement from completing the retry.
        if initial && r.phase() == Phase::Prepared && matches!(reply, ServiceReply::Failure) {
            reply = self.exchange(request()?).await?;
        }
        // Both Prepared and Cancelled can be the first durable record.
        match reply {
            ServiceReply::Persisted(a) if !initial || a.revision == 1 => Ok(a),
            _ => Err(HostFailure),
        }
    }
    async fn compare_exchange(&self, r: &RecoveryRecord) -> Result<CasReceipt, HostFailure> {
        match self.exchange(RequestData::Cas(record_copy(r)?)).await? {
            ServiceReply::Cas(c) => Ok(c),
            _ => Err(HostFailure),
        }
    }
}
fn contract_identity(
    c: &Contract,
) -> Result<(String, String, client::ContractEvent), client::Error> {
    use client::ContractEvent;
    use ledger::structure::ContractAction;
    let (a, entry, event) = match c {
        Contract::Call { intent, .. } => match intent.actions.iter_deref().next() {
            Some(ContractAction::Call(c)) => (
                c.address,
                String::from_utf8(c.entry_point.0.clone()).map_err(|_| client::Error::Identity)?,
                ContractEvent::Call,
            ),
            _ => return Err(client::Error::Identity),
        },
        Contract::Deployment { intent, entrypoint } => match intent.actions.iter_deref().next() {
            Some(ContractAction::Deploy(d)) => {
                (d.address(), entrypoint.clone(), ContractEvent::Deploy)
            }
            _ => return Err(client::Error::Identity),
        },
        Contract::Maintenance { intent, entrypoint } => match intent.actions.iter_deref().next() {
            Some(ContractAction::Maintain(update)) => {
                (update.address, entrypoint.clone(), ContractEvent::Maintain)
            }
            _ => return Err(client::Error::Identity),
        },
    };
    Ok((hex::encode(a.0.0), entry, event))
}
/// The deployed state that a call was proved against, when one proof session made both intents.
pub(crate) fn proved_deployment_state(
    call: &Contract,
    deployment: &ProvedNativeIntent,
) -> Result<Vec<u8>, client::Error> {
    use ledger::structure::ContractAction;
    let (address, _, event) = contract_identity(call)?;
    let Some(ContractAction::Deploy(deploy)) = deployment.actions.iter_deref().next() else {
        return Err(client::Error::Identity);
    };
    require(
        event == client::ContractEvent::Call && hex::encode(deploy.address().0.0) == address,
        client::Error::Identity,
    )?;
    encode(&deploy.initial_state)
}
struct State {
    policy: NetworkPolicy,
    contract: Option<Contract>,
    runtime: Option<host::Runtime>,
    attempt: Option<SubmissionAttempt>,
    context: Zeroizing<Vec<u8>>,
    receipt: Option<FinalizedReceipt>,
    state_binding: Option<ContractStateBinding>,
    /// The deployed state that a call without a state binding was proved against.
    proved_state: Option<Vec<u8>>,
    context_issued: bool,
    durable: bool,
    cancelled: bool,
}
#[cfg(test)]
pub(crate) fn restore_test_runtime(
    context: &[u8],
    attempt: &SubmissionAttempt,
) -> Result<host::Runtime, client::Error> {
    restored_runtime(context, attempt)
}

pub(crate) fn restored_runtime(
    context: &[u8],
    attempt: &SubmissionAttempt,
) -> Result<host::Runtime, client::Error> {
    let context_json: Private<Json> =
        serde_json::from_slice(context).map_err(|_| client::Error::Identity)?;
    let recovery = context_json.get("recoveryVersion").is_some();
    let ctx = recovery_host_context(context)?;
    let journal: Private<Json> = serde_json::from_slice(attempt.record().journal_bytes())
        .map_err(|_| client::Error::Identity)?;
    if journal["attemptId"] != ctx.attempt_id
        || journal["baseRevision"] != ctx.base_revision
        || journal["namespace"] != ctx.namespace
    {
        return Err(client::Error::Identity);
    }
    let target: String = journal["contractAddress"]
        .as_str()
        .ok_or(client::Error::Identity)?
        .into();
    let entry: String = journal["entrypoint"]
        .as_str()
        .ok_or(client::Error::Identity)?
        .into();
    let mut runtime = if recovery {
        host::Runtime::from_recovery_context(context_json.take())
            .map_err(|_| client::Error::Identity)?
    } else {
        host::Runtime::new(ctx, &BTreeMap::new(), target.clone(), entry.clone())
            .map_err(|_| client::Error::Identity)?
    };
    if !runtime.has_target(&target, &entry) {
        return Err(client::Error::Identity);
    }
    let typed_registry = runtime.typed_registry().cloned();
    for (key, write) in journal["writes"]
        .as_object()
        .ok_or(client::Error::Identity)?
    {
        let stage = host::Stage {
            abi_version: if typed_registry.is_some() { 2 } else { 1 },
            operation: host::STAGE.into(),
            capability: runtime
                .stage_capability_for(key)
                .ok_or(client::Error::Identity)?
                .into(),
            key: key.clone(),
            ty: write["type"]
                .as_str()
                .ok_or(client::Error::Identity)?
                .into(),
            value: write["value"].clone(),
        };
        if let Some(registry) = &typed_registry {
            runtime
                .stage_typed(stage, registry)
                .map_err(|_| client::Error::Identity)?;
        } else {
            runtime.stage(stage).map_err(|_| client::Error::Identity)?;
        }
    }
    runtime
        .execution_finished(true)
        .map_err(|_| client::Error::State)?;
    attempt.restore_runtime(&mut runtime)?;
    Ok(runtime)
}
#[derive(Clone, Copy, Eq, PartialEq)]
pub(crate) enum Command {
    Prepare,
    Submit,
    Observe,
    Commit,
    Cancel,
    Deadline,
    Reload,
    Discard,
}
impl Command {
    pub fn parse(s: &str) -> Option<Self> {
        Some(match s {
            "prepare" => Self::Prepare,
            "submit" => Self::Submit,
            "observe" => Self::Observe,
            "commit" => Self::Commit,
            "cancel" => Self::Cancel,
            "deadline" => Self::Deadline,
            "reload" => Self::Reload,
            "discard" => Self::Discard,
            _ => return None,
        })
    }
}
/// The proved form of a deployment. It holds no proof and no gas, so it needs neither a prover
/// nor chain parameters.
pub(crate) fn proofless_deployment(
    intent: &NativeIntent,
) -> Result<ProvedNativeIntent, client::Error> {
    proofless(intent, client::ContractEvent::Deploy)
}

/// The proved form of a maintenance update, which holds no proof and no gas either.
pub(crate) fn proofless_maintenance(
    intent: &NativeIntent,
) -> Result<ProvedNativeIntent, client::Error> {
    proofless(intent, client::ContractEvent::Maintain)
}

fn proofless(
    intent: &NativeIntent,
    expected: client::ContractEvent,
) -> Result<ProvedNativeIntent, client::Error> {
    use client::ContractEvent::{Deploy, Maintain};
    use ledger::structure::{ContractAction, Intent};
    let action = match (expected, intent.actions.iter_deref().next()) {
        (Deploy, Some(ContractAction::Deploy(deploy))) => ContractAction::Deploy(deploy.clone()),
        (Maintain, Some(ContractAction::Maintain(update))) => {
            ContractAction::Maintain(update.clone())
        }
        _ => return Err(client::Error::InvalidTransaction),
    };
    if intent.actions.len() != 1
        || intent.dust_actions.is_some()
        || intent.guaranteed_unshielded_offer.is_some()
        || intent.fallible_unshielded_offer.is_some()
    {
        return Err(client::Error::InvalidTransaction);
    }
    Ok(Intent {
        guaranteed_unshielded_offer: None,
        fallible_unshielded_offer: None,
        actions: vec![action].into(),
        dust_actions: None,
        ttl: intent.ttl,
        binding_commitment: intent.binding_commitment,
    })
}

fn check_maintenance_successor(
    expected: Option<&[u8]>,
    simulated: &[u8],
) -> Result<(), client::Error> {
    let expected = expected.ok_or(client::Error::State)?;
    require(expected == simulated, client::Error::Identity)
}

pub(crate) enum RecoveryScope {
    Contract,
    /// Any action, but only the transaction that the caller saved outside the journal.
    Transaction(String),
    Call(String),
    Maintenance(String),
    PreparedMaintenance(String),
}

impl RecoveryScope {
    fn transaction(transaction_id: &str) -> Result<Self, client::Error> {
        require(
            client::canonical_hash(transaction_id),
            client::Error::Identity,
        )?;
        Ok(Self::Transaction(transaction_id.to_owned()))
    }

    pub(crate) fn call(transaction_id: &str) -> Result<Self, client::Error> {
        require(
            client::canonical_hash(transaction_id),
            client::Error::Identity,
        )?;
        Ok(Self::Call(transaction_id.to_owned()))
    }

    pub(crate) fn maintenance(transaction_id: &str) -> Result<Self, client::Error> {
        require(
            client::canonical_hash(transaction_id),
            client::Error::Identity,
        )?;
        Ok(Self::Maintenance(transaction_id.to_owned()))
    }

    pub(crate) fn prepared_maintenance(transaction_id: &str) -> Result<Self, client::Error> {
        require(
            client::canonical_hash(transaction_id),
            client::Error::Identity,
        )?;
        Ok(Self::PreparedMaintenance(transaction_id.to_owned()))
    }

    pub(crate) fn requires_prepared(&self) -> bool {
        matches!(self, Self::PreparedMaintenance(_))
    }

    pub(crate) fn validate_phase(&self, attempt: &SubmissionAttempt) -> Result<(), client::Error> {
        require(
            !self.requires_prepared() || attempt.phase()? == Phase::Prepared,
            client::Error::State,
        )
    }

    fn allows_command(&self, command: Command) -> bool {
        match self {
            Self::Maintenance(_) => {
                matches!(
                    command,
                    Command::Reload | Command::Observe | Command::Commit
                )
            }
            Self::PreparedMaintenance(_) => matches!(command, Command::Reload | Command::Submit),
            Self::Contract | Self::Transaction(_) | Self::Call(_) => true,
        }
    }

    pub(crate) fn validate_transaction(
        &self,
        transaction: &BoundTransaction,
    ) -> Result<(), client::Error> {
        if let Self::Transaction(expected) = self {
            return require(
                transaction.transaction_id() == expected,
                client::Error::Identity,
            );
        }
        if let Self::Maintenance(expected) | Self::PreparedMaintenance(expected) = self {
            return require(
                transaction.event() == client::ContractEvent::Maintain
                    && transaction.transaction_id() == expected,
                client::Error::Identity,
            );
        }
        if let Self::Call(transaction_id) = self {
            require(
                transaction.event() == client::ContractEvent::Call
                    && transaction.transaction_id() == transaction_id,
                client::Error::Identity,
            )?;
        }
        Ok(())
    }
}

struct Recovery {
    target: Option<WitnessContractTarget>,
    scope: RecoveryScope,
    trusted_immutable_digest: Option<String>,
}

async fn step(
    mut state: State,
    command: Command,
    adapter: Adapter,
    recovery: Option<Arc<Recovery>>,
) -> (State, Result<Json, client::Error>) {
    let result = async {
        match command {
            Command::Prepare => {
                let contract = state.contract.as_ref().ok_or(client::Error::State)?;
                let (contract_address, entrypoint, event) = contract_identity(contract)?;
                let intent = contract.intent();
                let subject = Arc::new(ApprovalSubject {
                    intent_sha256: intent_sha256(intent)?,
                    attempt_id: recovery_host_context(&state.context)?.attempt_id,
                    contract_address,
                    entrypoint: (event == client::ContractEvent::Call).then_some(entrypoint),
                    event,
                });
                let adapter = Adapter {
                    approval: Some(subject.clone()),
                    ..adapter.clone()
                };
                let policy = state.policy.clone();
                let binding = state.state_binding.as_ref();
                let proved_state = binding
                    .and_then(ContractStateBinding::current_state_bytes)
                    .or(state.proved_state.as_deref());
                // Maintenance compares its complete successor after preparation instead.
                let bound = match contract {
                    Contract::Call {
                        chain_parameters, ..
                    } => {
                        let origin = client::CallOrigin {
                            states: intent
                                .calls()
                                .zip(proved_state)
                                .map(|(call, state)| (call.address, state.to_vec()))
                                .collect(),
                            chain_parameters,
                        };
                        BoundTransaction::prepare_proved_call(
                            intent, origin, policy, &adapter, &adapter, &adapter,
                        )
                        .await?
                    }
                    Contract::Deployment { .. } | Contract::Maintenance { .. } => {
                        BoundTransaction::prepare(intent, policy, &adapter, &adapter, &adapter)
                            .await?
                    }
                };
                require(
                    bound.contract_address() == subject.contract_address
                        && bound.event() == subject.event,
                    client::Error::Identity,
                )?;
                if bound.event() == client::ContractEvent::Maintain {
                    check_maintenance_successor(
                        state
                            .state_binding
                            .as_ref()
                            .map(ContractStateBinding::expected_state),
                        bound.expected_state(),
                    )?;
                }
                state.attempt = Some(SubmissionAttempt::new(
                    bound,
                    &subject.attempt_id,
                    state.runtime.as_mut().ok_or(client::Error::State)?,
                )?);
            }
            Command::Reload => {
                let ctx = recovery_host_context(&state.context)?;
                let mut attempt = SubmissionAttempt::recover(&adapter, &ctx.attempt_id).await?;
                let transaction = attempt.transaction();
                if transaction.policy() != &state.policy {
                    return Err(client::Error::Network);
                }
                if let Some(recovery) = &recovery {
                    recovery.scope.validate_transaction(&transaction)?;
                    recovery.scope.validate_phase(&attempt)?;
                }
                let runtime = restored_runtime(&state.context, &attempt)?;
                let pinned = recovery
                    .as_ref()
                    .and_then(|recovery| recovery.trusted_immutable_digest.as_ref());
                let expected_digest = match (pinned, state.attempt.as_ref()) {
                    (Some(digest), _) => Some(digest.clone()),
                    (None, Some(previous)) => Some(previous.record().immutable_digest()?),
                    (None, None) => None,
                };
                if let Some(expected_digest) = expected_digest {
                    require(
                        attempt.record().immutable_digest()? == expected_digest,
                        client::Error::Identity,
                    )?;
                }
                if let Some(target) = recovery
                    .as_ref()
                    .and_then(|recovery| recovery.target.as_ref())
                {
                    let binding = target
                        .recovery_binding(&attempt)
                        .map_err(|_| client::Error::Identity)?;
                    state.state_binding = Some(binding);
                }
                if let Some(previous) = &state.attempt {
                    attempt.keep_landed(previous);
                }
                state.runtime = Some(runtime);
                state.receipt = None;
                state.attempt = Some(attempt);
                state.contract = None;
                state.durable = true;
            }
            command => {
                let attempt = state.attempt.as_mut().ok_or(client::Error::State)?;
                let runtime = state.runtime.as_mut().ok_or(client::Error::State)?;
                match command {
                    Command::Submit => {
                        attempt.submit_once(runtime, &adapter, &adapter).await?;
                        state.durable = true;
                    }
                    Command::Observe => {
                        let terminal =
                            matches!(attempt.phase()?, Phase::Committed | Phase::Conflicted);
                        match attempt.observe_once(runtime, &adapter, &adapter).await {
                            Ok(Some(receipt)) => {
                                if let ObservedReceipt::Full(receipt) = receipt {
                                    state.receipt = Some(receipt);
                                }
                                if !terminal {
                                    state.durable = true;
                                }
                            }
                            Ok(None) => {}
                            // observe_once returns Rejected only after validating the
                            // store acknowledgement. A phase alone cannot prove durability.
                            Err(client::Error::Rejected) if attempt.phase()? == Phase::Rejected => {
                                state.durable = true;
                            }
                            Err(error) => return Err(error),
                        }
                    }
                    Command::Commit => {
                        attempt.commit_private(runtime, &adapter, 1).await?;
                        state.durable = true;
                    }
                    Command::Cancel => {
                        attempt.cancel(runtime, &adapter).await?;
                        state.durable = true;
                        state.cancelled = true;
                    }
                    Command::Deadline => {
                        let phase = attempt.phase()?;
                        if phase == Phase::Cancelled {
                            attempt.cancel(runtime, &adapter).await?;
                            state.durable = true;
                            return Err(client::Error::Deadline);
                        }
                        let result = attempt.deadline(runtime, &adapter).await;
                        if result == Err(client::Error::Deadline)
                            && matches!(
                                phase,
                                Phase::Prepared | Phase::Submitted | Phase::Uncertain
                            )
                        {
                            state.durable = true;
                        }
                        result?;
                    }
                    _ => return Err(client::Error::State),
                }
            }
        }
        Ok(json!({"status":"step_done"}))
    }
    .await;
    if result.is_err() && !(command == Command::Deadline && result == Err(client::Error::Deadline))
    {
        // A failed read leaves the acknowledged record as it was. A write without a checked
        // acknowledgement does not, and a failed reload cannot confirm the record.
        state.durable &= command != Command::Reload
            && !adapter.has_unsettled_write()
            && state
                .attempt
                .as_ref()
                .is_some_and(SubmissionAttempt::is_acknowledged);
    }
    (state, result)
}
/// The status of a step that failed. A partly failed transaction still applied its guaranteed part,
/// so the host needs to know whether there was one besides the fee.
fn failed_step(state: &State, error: client::Error) -> Json {
    let mut status = json!({"status":"step_error","error":error.to_string()});
    if error == client::Error::FailedInPart {
        let applied = state
            .attempt
            .as_ref()
            .and_then(|attempt| attempt.transaction().has_guaranteed_part().ok());
        status["guaranteedPartApplied"] = json!(applied);
    }
    status
}
type Task = Pin<Box<dyn Future<Output = (State, Result<Json, client::Error>)> + Send + 'static>>;
pub(crate) struct Driver {
    state: Option<State>,
    task: Option<Task>,
    recovery: Option<Arc<Recovery>>,
    adapter: Adapter,
    mode: Option<Command>,
    last: Json,
    cancel_prepare: bool,
    prepared_submit_dispatched: bool,
}
impl Driver {
    pub(crate) fn validate_descriptor(descriptor: &Descriptor) -> Result<(), client::Error> {
        descriptor.policy.validate()?;
        if descriptor.abi_version != 1 || !descriptor.capabilities.validate() {
            return Err(client::Error::Policy);
        }
        Ok(())
    }

    pub fn start(
        descriptor: Descriptor,
        setup_bytes: &[u8],
        contract: Contract,
    ) -> Result<Self, client::Error> {
        Self::validate_descriptor(&descriptor)?;
        let setup: Setup =
            serde_json::from_slice(setup_bytes).map_err(|_| client::Error::Identity)?;
        let raw: Private<Json> =
            serde_json::from_slice(setup_bytes).map_err(|_| client::Error::Identity)?;
        let context =
            private_json_bytes(&raw["hostContext"]).map_err(|_| client::Error::Identity)?;
        let (target, entry, _) = contract_identity(&contract)?;
        let mut runtime = host::Runtime::new(setup.host_context, &BTreeMap::new(), target, entry)
            .map_err(|_| client::Error::Identity)?;
        for stage in setup.stages {
            runtime.stage(stage).map_err(|_| client::Error::Identity)?;
        }
        runtime
            .execution_finished(true)
            .map_err(|_| client::Error::State)?;
        let policy = descriptor.policy.clone();
        Ok(Self::new(
            descriptor,
            State {
                policy,
                contract: Some(contract),
                runtime: Some(runtime),
                attempt: None,
                context,
                receipt: None,
                state_binding: None,
                proved_state: None,
                context_issued: false,
                durable: false,
                cancelled: false,
            },
        ))
    }

    pub(crate) fn start_with_state_binding(
        descriptor: Descriptor,
        setup_bytes: &[u8],
        contract: Contract,
        binding: ContractStateBinding,
    ) -> Result<Self, client::Error> {
        Self::validate_state_binding(&contract, &binding)?;
        let mut driver = Self::start(descriptor, setup_bytes, contract)?;
        driver
            .state
            .as_mut()
            .ok_or(client::Error::State)?
            .state_binding = Some(binding);
        Ok(driver)
    }

    pub(crate) fn start_with_runtime(
        descriptor: Descriptor,
        runtime: &mut Option<host::Runtime>,
        contract: Contract,
    ) -> Result<Self, client::Error> {
        Self::validate_descriptor(&descriptor)?;
        let (target, entrypoint, _) = contract_identity(&contract)?;
        let source_runtime = runtime.as_ref().ok_or(client::Error::State)?;
        if !source_runtime.has_target(&target, &entrypoint) {
            return Err(client::Error::Identity);
        }
        let context = Private::new(
            source_runtime
                .recovery_context()
                .map_err(|_| client::Error::Identity)?,
        );
        let context = private_json_bytes(&*context).map_err(|_| client::Error::Identity)?;
        let runtime = runtime.take().ok_or(client::Error::State)?;
        let policy = descriptor.policy.clone();
        Ok(Self::new(
            descriptor,
            State {
                policy,
                contract: Some(contract),
                runtime: Some(runtime),
                attempt: None,
                context,
                receipt: None,
                state_binding: None,
                proved_state: None,
                context_issued: false,
                durable: false,
                cancelled: false,
            },
        ))
    }

    /// Refuse to fund the call with `StaleState` once the contract leaves `proved`, a state from
    /// `proved_deployment_state`.
    pub(crate) fn require_deployed_state(&mut self, proved: Vec<u8>) -> Result<(), client::Error> {
        self.state
            .as_mut()
            .ok_or(client::Error::State)?
            .proved_state = Some(proved);
        Ok(())
    }

    pub(crate) fn start_with_runtime_and_binding(
        descriptor: Descriptor,
        runtime: &mut Option<host::Runtime>,
        contract: Contract,
        binding: ContractStateBinding,
    ) -> Result<Self, client::Error> {
        Self::validate_state_binding(&contract, &binding)?;
        let mut driver = Self::start_with_runtime(descriptor, runtime, contract)?;
        driver
            .state
            .as_mut()
            .ok_or(client::Error::State)?
            .state_binding = Some(binding);
        Ok(driver)
    }

    fn validate_state_binding(
        contract: &Contract,
        binding: &ContractStateBinding,
    ) -> Result<(), client::Error> {
        use ledger::structure::ContractAction;

        let (address, operation, _) = contract_identity(contract)?;
        let deployment = matches!(contract, Contract::Deployment { .. });
        let explicit_action = match contract {
            Contract::Call { intent, .. } => {
                matches!(
                    intent.actions.iter_deref().next(),
                    Some(ContractAction::Call(_))
                )
            }
            Contract::Deployment { intent, .. } => {
                matches!(
                    intent.actions.iter_deref().next(),
                    Some(ContractAction::Deploy(_))
                )
            }
            Contract::Maintenance { intent, .. } => matches!(
                intent.actions.iter_deref().next(),
                Some(ContractAction::Maintain(_))
            ),
        };
        require(
            explicit_action
                && binding.matches_target(&address, &operation)
                && binding.matches_event(deployment)
                && if deployment {
                    binding.current_state_bytes().is_none()
                } else {
                    binding.current_state_bytes().is_some()
                },
            client::Error::Identity,
        )
    }
    fn new(descriptor: Descriptor, mut state: State) -> Self {
        state.policy = descriptor.policy.clone();
        Self {
            state: Some(state),
            task: None,
            recovery: None,
            adapter: Adapter {
                approval: None,
                mailbox: Arc::new(Mutex::new(Mailbox::default())),
                capabilities: descriptor.capabilities,
                policy: descriptor.policy,
            },
            mode: None,
            last: json!({"status":"ready"}),
            cancel_prepare: false,
            prepared_submit_dispatched: false,
        }
    }
    /// Recover only the expected transaction. Any other journal record fails with `Identity` in
    /// the first step, and the client then holds no attempt that a command could act on.
    pub fn recover_checked(
        descriptor: Descriptor,
        context: &[u8],
        transaction_id: &str,
    ) -> Result<Self, client::Error> {
        let recovery = Recovery {
            target: None,
            scope: RecoveryScope::transaction(transaction_id)?,
            trusted_immutable_digest: None,
        };
        Self::recover_from_journal(descriptor, context, recovery)
    }

    pub(crate) fn recover_with_target(
        descriptor: Descriptor,
        context: &[u8],
        target: &WitnessContractTarget,
        scope: RecoveryScope,
        trusted_immutable_digest: Option<String>,
    ) -> Result<Self, client::Error> {
        Self::recover_from_journal(
            descriptor,
            context,
            Recovery {
                target: Some(target.shared_for_recovery()),
                scope,
                trusted_immutable_digest,
            },
        )
    }

    fn recover_from_journal(
        descriptor: Descriptor,
        context: &[u8],
        recovery: Recovery,
    ) -> Result<Self, client::Error> {
        Self::validate_descriptor(&descriptor)?;
        recovery_host_context(context)?;
        let policy = descriptor.policy.clone();
        let mut driver = Self::new(
            descriptor,
            State {
                policy,
                contract: None,
                runtime: None,
                attempt: None,
                context: Zeroizing::new(context.to_vec()),
                receipt: None,
                state_binding: None,
                proved_state: None,
                context_issued: false,
                durable: false,
                cancelled: false,
            },
        );
        driver.recovery = Some(Arc::new(recovery));
        driver.command(Command::Reload)?;
        Ok(driver)
    }

    pub fn command(&mut self, command: Command) -> Result<(), client::Error> {
        let scope = self.recovery.as_ref().map(|recovery| &recovery.scope);
        if scope.is_some_and(|scope| !scope.allows_command(command)) {
            return Err(client::Error::State);
        }
        let prepared_submit =
            command == Command::Submit && scope.is_some_and(RecoveryScope::requires_prepared);
        if self.task.is_some() {
            if command == Command::Cancel && self.mode == Some(Command::Prepare) {
                self.cancel_prepare = true;
                if let Some(q) = self.request() {
                    self.complete(q.id, ServiceReply::Failure)?;
                }
                return Ok(());
            }
            return Err(client::Error::State);
        }
        let s = self.state.as_mut().ok_or(client::Error::State)?;
        if prepared_submit && (self.prepared_submit_dispatched || !s.durable) {
            return Err(client::Error::State);
        }
        if s.cancelled {
            return Err(client::Error::State);
        }
        if command == Command::Cancel
            && s.attempt
                .as_ref()
                .is_some_and(|a| !matches!(a.phase(), Ok(Phase::Prepared | Phase::Cancelled)))
        {
            return Err(client::Error::CancellationAfterBroadcast);
        }
        if command == Command::Prepare && s.contract.is_none() {
            return Err(client::Error::State);
        }
        if command == Command::Cancel && s.attempt.is_none() {
            s.runtime
                .as_mut()
                .ok_or(client::Error::State)?
                .cancel()
                .map_err(|_| client::Error::State)?;
            s.cancelled = true;
            self.last = json!({"status":"cancelled"});
            return Ok(());
        }
        if command == Command::Prepare && s.attempt.is_some() {
            return Err(client::Error::State);
        }
        if command != Command::Prepare && command != Command::Reload && s.attempt.is_none() {
            return Err(client::Error::State);
        }
        if let Some(attempt) = &s.attempt {
            let phase = attempt.phase()?;
            let allowed = match command {
                Command::Discard => {
                    require(
                        attempt.never_persisted() && self.adapter.confirmed_absent(),
                        client::Error::State,
                    )?;
                    self.state = None;
                    self.last = json!({"status":"step_done"});
                    return Ok(());
                }
                Command::Prepare => false,
                Command::Submit => {
                    phase == Phase::Prepared
                        || (!prepared_submit
                            && matches!(phase, Phase::Submitted | Phase::Uncertain))
                }
                Command::Observe => matches!(
                    phase,
                    Phase::Submitted
                        | Phase::Uncertain
                        | Phase::AwaitingCas
                        | Phase::PartiallyAccepted
                        | Phase::Committed
                        | Phase::Conflicted
                ),
                Command::Commit => matches!(
                    phase,
                    Phase::AwaitingCas | Phase::Committed | Phase::Conflicted
                ),
                Command::Cancel => matches!(phase, Phase::Prepared | Phase::Cancelled),
                Command::Deadline => matches!(
                    phase,
                    Phase::Prepared | Phase::Submitted | Phase::Uncertain | Phase::Cancelled
                ),
                Command::Reload => true,
            };
            if !allowed {
                return Err(client::Error::State);
            }
        }
        self.adapter.begin_command()?;
        let state = self.state.take().ok_or(client::Error::State)?;
        // A loaded Prepared record authorizes one dispatch through this handle.
        self.prepared_submit_dispatched |= prepared_submit;
        self.mode = Some(command);
        self.task = Some(Box::pin(step(
            state,
            command,
            self.adapter.clone(),
            self.recovery.clone(),
        )));
        Ok(())
    }
    pub fn poll(&mut self) -> Result<(), client::Error> {
        for _ in 0..3 {
            if self.cancel_prepare
                && let Some(q) = self.request()
            {
                self.complete(q.id, ServiceReply::Failure)?;
            }
            let Some(task) = self.task.as_mut() else {
                break;
            };
            let waker = noop_waker();
            let mut context = Context::from_waker(&waker);
            match task.as_mut().poll(&mut context) {
                Poll::Ready((mut state, result)) => {
                    if self.cancel_prepare {
                        self.cancel_prepare = false;
                        // The last signing reply can win the race with cancellation.
                        // A newly bound attempt must complete SDK cancellation durably.
                        if state.attempt.is_some() {
                            self.adapter.begin_command()?;
                            self.mode = Some(Command::Cancel);
                            self.task = Some(Box::pin(step(
                                state,
                                Command::Cancel,
                                self.adapter.clone(),
                                None,
                            )));
                            continue;
                        }
                        if let Some(runtime) = state.runtime.as_mut()
                            && runtime.cancel().is_err()
                        {
                            self.last =
                                json!({"status":"step_error","error":"noctium_client_State"});
                            self.state = Some(state);
                            self.task = None;
                            self.mode = None;
                            break;
                        }
                        state.cancelled = true;
                        self.last = json!({"status":"cancelled","phase":"Cancelled"});
                    } else {
                        self.last = match result {
                            Ok(value) => value,
                            Err(error) => failed_step(&state, error),
                        };
                    }
                    self.state = Some(state);
                    self.task = None;
                    self.mode = None;
                    break;
                }
                Poll::Pending => {
                    if !self.cancel_prepare {
                        break;
                    }
                }
            }
        }
        Ok(())
    }
    pub fn request(&self) -> Option<Arc<Request>> {
        self.adapter
            .mailbox
            .lock()
            .ok()?
            .pending
            .as_ref()
            .map(|p| p.request.clone())
    }
    pub fn complete(&self, id: u64, reply: ServiceReply) -> Result<(), client::Error> {
        let mut m = self
            .adapter
            .mailbox
            .lock()
            .map_err(|_| client::Error::State)?;
        let p = m.pending.as_ref().ok_or(client::Error::State)?;
        if p.request.id != id || !p.request.accepts(&reply) {
            return Err(client::Error::Identity);
        }
        let p = m.pending.take().ok_or(client::Error::State)?;
        p.sender.send(reply).map_err(|_| client::Error::State)
    }
    pub fn status(&self) -> Json {
        if let Some(request) = self.request() {
            return request.metadata();
        }
        let mut status = self.last.clone();
        status["abiVersion"] = json!(1);
        status["profile"] = json!(crate::profile::NAME);
        status["busy"] = json!(self.task.is_some());
        if let Some(state) = &self.state {
            if let Some(attempt) = &state.attempt {
                let t = attempt.transaction();
                status["phase"] = json!(format!("{:?}", attempt.phase().unwrap_or(Phase::Failed)));
                status["attemptId"] = json!(attempt.record().identity().attempt_id);
                status["transactionId"] = json!(t.transaction_id());
                status["contractAddress"] = json!(t.contract_address());
                status["event"] = json!(format!("{:?}", t.event()));
                status["durableAcknowledged"] = json!(state.durable);
                if let Some(cas) = attempt.record().cas_receipt() {
                    status["privateCommitted"] = json!(cas.committed);
                    status["privateRevision"] = json!(cas.revision);
                    status["privateAcknowledged"] =
                        json!(state.runtime.as_ref().is_some_and(|runtime| {
                            runtime.matches_cas(cas.committed, &cas.revision)
                        }));
                }
            } else if let Some(contract) = &state.contract {
                let intent = contract.intent();
                if let Ok(digest) = intent_sha256(intent) {
                    status["intentSha256"] = json!(digest);
                }
                if let Ok((a, e, _)) = contract_identity(contract) {
                    status["contractAddress"] = json!(a);
                    status["entrypoint"] = json!(e)
                }
            }
            if state.cancelled {
                status["phase"] = json!("Cancelled")
            }
            let partial = state
                .attempt
                .as_ref()
                .and_then(|attempt| attempt.record().partial_receipt());
            if let Some(receipt) = state
                .receipt
                .as_ref()
                .or(partial.map(|value| &value.receipt))
            {
                status["receipt"] = json!({"blockHash":receipt.block_hash,"height":receipt.height.to_string(),"finalizedHash":receipt.finalized_hash,"finalizedHeight":receipt.finalized_height.to_string(),"extrinsicHash":receipt.extrinsic_hash,"extrinsicIndex":receipt.extrinsic_index,"transactionId":receipt.transaction_id,"intentId":receipt.intent_id,"contractAddress":receipt.contract_address,"event":format!("{:?}",receipt.event),"contractStateBytes":receipt.contract_state.len(),"contractStateSha256":crate::artifacts::digest(&receipt.contract_state)})
            }
            if let Some(partial) = partial {
                status["receipt"]["outcome"] = json!("partialSuccess");
                status["receipt"]["segments"] = json!(partial.segments);
                status["receipt"]["entrypointHex"] = json!(hex::encode(&partial.entrypoint));
            }
        }
        status
    }
    pub fn detachable(&self) -> bool {
        if self.task.is_some() {
            return false;
        }
        self.state
            .as_ref()
            .is_none_or(|s| s.attempt.is_none() || s.durable)
    }
    pub fn recovery_context(&self) -> Option<&[u8]> {
        self.state.as_ref().map(|state| state.context.as_slice())
    }
    pub fn transaction(&self) -> Result<Vec<u8>, client::Error> {
        Ok(self
            .state
            .as_ref()
            .and_then(|s| s.attempt.as_ref())
            .ok_or(client::Error::State)?
            .transaction()
            .bytes()
            .to_vec())
    }
    pub fn receipt_state(&self) -> Result<Vec<u8>, client::Error> {
        let state = self.state.as_ref().ok_or(client::Error::State)?;
        let receipt = state
            .receipt
            .as_ref()
            .or_else(|| {
                let partial = state.attempt.as_ref()?.record().partial_receipt()?;
                Some(&partial.receipt)
            })
            .ok_or(client::Error::State)?;
        Ok(receipt.contract_state.clone())
    }

    pub fn current_state_context(&mut self) -> Result<CurrentStateContext, client::Error> {
        let state = self.state.as_mut().ok_or(client::Error::State)?;
        require(!state.context_issued, client::Error::State)?;
        let binding = state.state_binding.as_ref().ok_or(client::Error::State)?;
        let attempt = state.attempt.as_ref().ok_or(client::Error::State)?;
        let receipt = state.receipt.as_ref().ok_or(client::Error::Receipt)?;
        let transaction = attempt.transaction();
        transaction.check_receipt(receipt)?;
        require(
            state.durable && attempt.phase()? == Phase::Committed,
            client::Error::State,
        )?;
        let cas = attempt.record().cas_receipt().ok_or(client::Error::State)?;
        require(
            cas.committed && &cas.identity == attempt.record().identity(),
            client::Error::Receipt,
        )?;
        if let Some(runtime) = &state.runtime {
            require(
                runtime.matches_cas(cas.committed, &cas.revision),
                client::Error::Receipt,
            )?;
        } else {
            return Err(client::Error::State);
        }
        let deployment = match transaction.event() {
            client::ContractEvent::Deploy => true,
            client::ContractEvent::Call | client::ContractEvent::Maintain => false,
        };
        let journal_identity = attempt.record().identity();
        let checkpoint =
            serde_json::to_vec(&(receipt, journal_identity, cas, binding.context_identity()))
                .map_err(|_| client::Error::Identity)?;
        let context = binding
            .admit_committed_state_on_chain(
                &receipt.contract_state,
                transaction.expected_state(),
                &crate::artifacts::digest(&checkpoint),
                deployment,
                &receipt.chain,
            )
            .map_err(|_| client::Error::Receipt)?;
        state.context_issued = true;
        Ok(context)
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::refusal::refused;
    include!("native_client/approval_tests.rs");
    include!("native_client/lifecycle_tests.rs");
    include!("native_client/persistence_tests.rs");
    use base_crypto::{hash::HashOutput, time::Timestamp};
    use futures::FutureExt;
    use rand::{Rng, SeedableRng, rngs::StdRng};
    use storage::arena::Sp;

    #[test]
    fn maintenance_preparation_requires_the_frozen_successor() {
        let expected = [1, 2, 3];
        assert!(check_maintenance_successor(Some(&expected), &expected).is_ok());
        assert!(matches!(
            check_maintenance_successor(Some(&expected), &[1, 2, 4]),
            Err(client::Error::Identity)
        ));
        assert!(matches!(
            check_maintenance_successor(None, &expected),
            Err(client::Error::State)
        ));
    }

    #[test]
    fn deployment_conversion_is_ready_inside_an_executor() {
        use ledger::structure::{ContractAction, ContractDeploy, Intent};
        let mut rng = StdRng::from_seed([23; 32]);
        let deployment = ContractDeploy {
            initial_state: onchain_runtime::state::ContractState::<crate::Db>::default(),
            nonce: HashOutput([4; 32]),
        };
        let address = deployment.address();
        let intent: NativeIntent = Intent {
            actions: vec![ContractAction::Deploy(Sp::new(deployment))].into(),
            guaranteed_unshielded_offer: None,
            fallible_unshielded_offer: None,
            dust_actions: None,
            binding_commitment: rng.r#gen(),
            ttl: Timestamp::from_secs(2_000_000_000),
        };
        let converted =
            futures::executor::block_on(async { proofless_deployment(&intent) }).unwrap();
        let Some(ContractAction::Deploy(actual)) = converted.actions.iter_deref().next() else {
            panic!("expected native deployment")
        };
        assert_eq!(actual.address(), address);
        assert_eq!(converted.ttl, intent.ttl);
        assert_eq!(converted.binding_commitment, intent.binding_commitment);
    }

    fn witness_test_contract() -> (Contract, String) {
        use ledger::structure::{ContractAction, ContractDeploy, Intent};
        let mut rng = StdRng::from_seed([19; 32]);
        let deployment = ContractDeploy {
            initial_state: onchain_runtime::state::ContractState::<crate::Db>::default(),
            nonce: HashOutput([3; 32]),
        };
        let address = hex::encode(deployment.address().0.0);
        let intent: ProvedNativeIntent = Intent {
            actions: vec![ContractAction::Deploy(Sp::new(deployment))].into(),
            guaranteed_unshielded_offer: None,
            fallible_unshielded_offer: None,
            dust_actions: None,
            binding_commitment: rng.r#gen(),
            ttl: Timestamp::from_secs(2_000_000_000),
        };
        (
            Contract::Deployment {
                intent,
                entrypoint: "claim".into(),
            },
            address,
        )
    }

    fn witness_test_runtime(target: &str) -> host::Runtime {
        let context: host::Context = serde_json::from_slice(include_bytes!(
            "../tests/fixtures/private-state/context.json"
        ))
        .unwrap();
        let private_inputs = BTreeMap::from([("left".into(), "UIntRange<256>".into())]);
        let mut runtime =
            host::Runtime::new(context, &private_inputs, target.into(), "claim".into()).unwrap();
        runtime
            .stage(host::Stage {
                abi_version: 1,
                operation: host::STAGE.into(),
                capability: "store".into(),
                key: "claims/receipt".into(),
                ty: "UIntRange<256>".into(),
                value: json!("5"),
            })
            .unwrap();
        runtime.execution_finished(true).unwrap();
        runtime
    }

    fn witness_test_descriptor() -> Descriptor {
        Descriptor {
            abi_version: 1,
            policy: NetworkPolicy {
                network_id: "undeployed".into(),
                genesis: "8".repeat(64),
                spec_version: 1,
                transaction_version: 4,
                profile: crate::profile::NAME.into(),
                max_dust: 1,
            },
            capabilities: Capabilities {
                chain: "chain".into(),
                funding: "wallet".into(),
                signing: "signer".into(),
                journal: "store".into(),
            },
        }
    }

    #[test]
    fn witness_driver_rejects_target_mismatch_without_consuming_source_runtime() {
        let (contract, address) = witness_test_contract();
        let mut source = Some(witness_test_runtime(&"b".repeat(64)));
        assert_eq!(
            Driver::start_with_runtime(witness_test_descriptor(), &mut source, contract,).err(),
            Some(client::Error::Identity)
        );
        assert!(source.is_some());

        let (contract, _) = witness_test_contract();
        let mut source = Some(witness_test_runtime(&address));
        let mut invalid_descriptor = witness_test_descriptor();
        invalid_descriptor.abi_version = 2;
        assert_eq!(
            Driver::start_with_runtime(invalid_descriptor, &mut source, contract).err(),
            Some(client::Error::Policy)
        );
        assert!(source.is_some());

        let (contract, _) = witness_test_contract();
        let mut driver =
            Driver::start_with_runtime(witness_test_descriptor(), &mut source, contract).unwrap();
        assert!(source.is_none());
        let recovery: Json =
            serde_json::from_slice(&driver.state.as_ref().unwrap().context).unwrap();
        assert_eq!(recovery["recoveryVersion"], 1);
        assert_eq!(recovery["target"], address);
        assert_eq!(recovery["entrypoint"], "claim");
        let attempt_id = recovery["context"]["attemptId"]
            .as_str()
            .unwrap()
            .to_owned();
        let runtime = driver.state.as_mut().unwrap().runtime.as_mut().unwrap();
        runtime
            .notify(host::Notice {
                abi_version: 1,
                event: "bind".into(),
                attempt_id: attempt_id.clone(),
                transaction_id: "c".repeat(64),
            })
            .unwrap();
        let journal = runtime.private_journal().unwrap();
        assert_eq!(journal["transactionId"], "c".repeat(64));
        assert_eq!(journal["contractAddress"], address);
        assert_eq!(journal["writes"]["claims/receipt"]["value"], "5");
        refused(
            runtime.notify(host::Notice {
                abi_version: 1,
                event: "bind".into(),
                attempt_id: attempt_id.clone(),
                transaction_id: "d".repeat(64),
            }),
            "invalid host lifecycle state",
        );
        assert_eq!(runtime.private_journal().unwrap(), journal);

        for event in ["persisted", "submitted", "accepted"] {
            let request_cas = runtime
                .notify(host::Notice {
                    abi_version: 1,
                    event: event.into(),
                    attempt_id: attempt_id.clone(),
                    transaction_id: "c".repeat(64),
                })
                .unwrap();
            assert_eq!(request_cas, event == "accepted");
        }
        runtime.begin_cas(17).unwrap();
        let cas_request = runtime.private_arguments().unwrap();
        assert_eq!(cas_request["journal"]["transactionId"], "c".repeat(64));
        assert_eq!(
            cas_request["journal"]["writes"]["claims/receipt"]["value"],
            "5"
        );
        runtime
            .finish_cas(
                17,
                Some(host::CAS),
                Some("store"),
                Some(host::CAS_SCHEMA),
                json!({
                    "attemptId": attempt_id,
                    "transactionId": "c".repeat(64),
                    "journalDigest": journal["journalDigest"],
                    "outcome": "committed",
                    "baseRevision": journal["baseRevision"],
                    "revision": "r1"
                }),
            )
            .unwrap();
        refused(runtime.private_journal(), "invalid host lifecycle state");
    }

    #[test]
    fn typed_recovery_envelope_keeps_the_original_host_attempt_identity() {
        let context: Json = serde_json::from_slice(include_bytes!(
            "../tests/fixtures/private-state/context.json"
        ))
        .unwrap();
        let envelope = json!({
            "recoveryVersion": 1,
            "context": context,
            "typed": true,
            "typedInputs": ["lookup"],
            "typedSchemas": [],
            "target": "a".repeat(64),
            "entrypoint": "claim"
        });
        let bytes = serde_json::to_vec(&envelope).unwrap();
        let restored = recovery_host_context(&bytes).unwrap();
        assert_eq!(restored.attempt_id, "a".repeat(64));
        assert_eq!(restored.namespace, "wallet_A");
        assert_eq!(restored.base_revision, "r0");
    }

    #[test]
    fn recover_accepts_typed_witness_context_envelope() {
        let context: Json = serde_json::from_slice(include_bytes!(
            "../tests/fixtures/private-state/context.json"
        ))
        .unwrap();
        let envelope = json!({
            "recoveryVersion": 1,
            "context": context,
            "typed": true,
            "typedInputs": ["lookup"],
            "typedSchemas": [],
            "target": "a".repeat(64),
            "entrypoint": "claim"
        });
        let bytes = serde_json::to_vec(&envelope).unwrap();
        let id = "c".repeat(64);
        let driver = Driver::recover_checked(witness_test_descriptor(), &bytes, &id).unwrap();
        assert!(driver.task.is_some());
    }

    #[test]
    fn new_wire_identities_and_budgets_are_lossless_decimal_strings() {
        let policy = NetworkPolicy {
            network_id: "undeployed".into(),
            genesis: "8".repeat(64),
            spec_version: 1,
            transaction_version: 4,
            profile: crate::profile::NAME.into(),
            max_dust: 1,
        };
        let request = Request {
            approval: None,
            id: 9_007_199_254_740_993,
            operation: "chain.snapshot.v1",
            capability: "chain".into(),
            schema: "native.snapshot.v1",
            policy,
            data: RequestData::Snapshot,
        };
        assert_eq!(request.metadata()["requestId"], "9007199254740993");
        let wire = json!({"abiVersion":1,"policy":{"networkId":"undeployed","genesis":"8".repeat(64),"specVersion":1,"transactionVersion":4,"profile":crate::profile::NAME,"maxDust":"340282366920938463463374607431768211455"},"capabilities":{"chain":"chain","funding":"wallet","signing":"signer","journal":"store"}});
        let descriptor: Descriptor = serde_json::from_value(wire.clone()).unwrap();
        assert_eq!(descriptor.policy.max_dust, u128::MAX);
        for value in [
            json!(1),
            json!("01"),
            json!("-1"),
            json!("340282366920938463463374607431768211456"),
        ] {
            let mut bad = wire.clone();
            bad["policy"]["maxDust"] = value;
            let reason = if bad["policy"]["maxDust"].is_number() {
                "invalid type: integer `1`, expected a string"
            } else {
                "invalid_native_budget"
            };
            crate::refusal::refused(serde_json::from_value::<Descriptor>(bad), reason);
        }
    }
    #[test]
    fn maintenance_recovery_requires_a_canonical_id_and_maintenance_event() {
        for id in [
            String::new(),
            "A".repeat(64),
            "a".repeat(63),
            "z".repeat(64),
        ] {
            assert!(matches!(
                RecoveryScope::maintenance(&id),
                Err(client::Error::Identity)
            ));
            assert!(matches!(
                RecoveryScope::prepared_maintenance(&id),
                Err(client::Error::Identity)
            ));
        }
        for (attempt, _) in [
            crate::client::tests::prepared_call_driver_fixture(),
            crate::client::tests::prepared_driver_fixture(),
        ] {
            let bound = attempt.transaction();
            for scope in [
                RecoveryScope::maintenance(bound.transaction_id()).unwrap(),
                RecoveryScope::prepared_maintenance(bound.transaction_id()).unwrap(),
            ] {
                assert_eq!(
                    scope.validate_transaction(&bound),
                    Err(client::Error::Identity)
                );
            }
        }
    }

    #[test]
    fn checked_reload_requires_a_signed_call_and_the_expected_transaction() {
        fn reload(
            attempt: &SubmissionAttempt,
            runtime: &host::Runtime,
            expected_transaction: &str,
            record: Zeroizing<Vec<u8>>,
        ) -> Driver {
            let context = serde_json::to_vec(&runtime.recovery_context().unwrap()).unwrap();
            let mut driver = Driver::recover_from_journal(
                Descriptor {
                    policy: attempt.transaction().policy().clone(),
                    ..witness_test_descriptor()
                },
                &context,
                Recovery {
                    target: None,
                    scope: RecoveryScope::call(expected_transaction).unwrap(),
                    trusted_immutable_digest: None,
                },
            )
            .unwrap();
            driver.poll().unwrap();
            let request = driver.request().unwrap();
            assert!(matches!(&request.data, RequestData::Load(id)
                if id == &attempt.record().identity().attempt_id));
            driver
                .complete(
                    request.id,
                    ServiceReply::Loaded(StoredRecord {
                        private_bytes: record,
                        revision: 1,
                    }),
                )
                .unwrap();
            driver.poll().unwrap();
            assert!(driver.request().is_none());
            driver
        }

        fn check_refused(mut driver: Driver) {
            let status = driver.status();
            assert_eq!(status["error"], client::Error::Identity.to_string());
            assert!(status.get("phase").is_none());
            assert_eq!(driver.transaction().err(), Some(client::Error::State));
            assert_eq!(
                driver.current_state_context().err(),
                Some(client::Error::State)
            );
            for command in [Command::Submit, Command::Observe, Command::Commit] {
                assert_eq!(driver.command(command), Err(client::Error::State));
            }
        }

        let (call, runtime) = crate::client::tests::prepared_call_driver_fixture();
        let tx = &call.record().identity().transaction_id;
        let record = || call.record().private_bytes().unwrap();
        let recovered = reload(&call, &runtime, tx, record()).status();
        assert_eq!(recovered["transactionId"], *tx);
        assert_eq!(recovered["event"], "Call");
        assert_eq!(recovered["phase"], "Prepared");
        check_refused(reload(&call, &runtime, &"f".repeat(64), record()));

        let (deployment, runtime) = crate::client::tests::prepared_driver_fixture();
        let tx = &deployment.record().identity().transaction_id;
        let record = deployment.record().private_bytes().unwrap();
        let mut mislabelled: Json = serde_json::from_slice(&record).unwrap();
        check_refused(reload(&deployment, &runtime, tx, record));

        // The event label must agree with the actual signed action.
        mislabelled["bound"]["event"] = json!("Call");
        check_refused(reload(
            &deployment,
            &runtime,
            tx,
            Zeroizing::new(serde_json::to_vec(&mislabelled).unwrap()),
        ));
    }

    #[test]
    fn reload_rejects_crossed_policy_context_and_immutable_attempt() {
        let (attempt, runtime) = crate::client::tests::prepared_driver_fixture();
        let context = runtime.recovery_context().unwrap();
        let identity = attempt.record().identity();
        let record =
            || serde_json::from_slice::<Json>(&attempt.record().private_bytes().unwrap()).unwrap();
        let new_driver = |context: &Json| {
            Driver::recover_checked(
                Descriptor {
                    policy: attempt.transaction().policy().clone(),
                    ..witness_test_descriptor()
                },
                &serde_json::to_vec(context).unwrap(),
                attempt.transaction().transaction_id(),
            )
            .unwrap()
        };
        let load = |driver: &mut Driver, record: Json, revision| {
            driver.poll().unwrap();
            let request = driver.request().unwrap();
            assert!(matches!(&request.data, RequestData::Load(id) if id == &identity.attempt_id));
            driver
                .complete(
                    request.id,
                    ServiceReply::Loaded(StoredRecord {
                        private_bytes: Zeroizing::new(serde_json::to_vec(&record).unwrap()),
                        revision,
                    }),
                )
                .unwrap();
            driver.poll().unwrap();
            assert!(driver.request().is_none());
            driver.status()
        };

        let mut wrong_policy = record();
        wrong_policy["bound"]["policy"]["genesis"] = json!("b".repeat(64));
        let mut driver = new_driver(&context);
        let status = load(&mut driver, wrong_policy, 1);
        assert_eq!(status["error"], client::Error::Network.to_string());
        assert_eq!(driver.transaction().err(), Some(client::Error::State));

        let mut wrong_context = context.clone();
        wrong_context["context"]["namespace"] = json!("crossed");
        let mut driver = new_driver(&wrong_context);
        let status = load(&mut driver, record(), 1);
        assert_eq!(status["error"], client::Error::Identity.to_string());
        assert_eq!(driver.transaction().err(), Some(client::Error::State));

        let mut driver = new_driver(&context);
        assert_eq!(load(&mut driver, record(), 1)["phase"], "Prepared");
        let mut submitted = record();
        submitted["phase"] = json!("Submitted");
        driver.command(Command::Reload).unwrap();
        assert_eq!(
            load(&mut driver, submitted.clone(), 2)["phase"],
            "Submitted"
        );

        let pinned_driver = || {
            Driver::recover_from_journal(
                Descriptor {
                    policy: attempt.transaction().policy().clone(),
                    ..witness_test_descriptor()
                },
                &serde_json::to_vec(&context).unwrap(),
                Recovery {
                    target: None,
                    scope: RecoveryScope::Contract,
                    trusted_immutable_digest: Some(attempt.record().immutable_digest().unwrap()),
                },
            )
            .unwrap()
        };
        let mut pinned = pinned_driver();
        assert_eq!(
            load(&mut pinned, submitted.clone(), 2)["phase"],
            "Submitted"
        );

        // A different attempt body can have the same attempt ID and signed transaction.
        submitted["bound"]["afterHeight"] = json!(21);
        let mut pinned = pinned_driver();
        let status = load(&mut pinned, submitted.clone(), 3);
        assert_eq!(status["error"], client::Error::Identity.to_string());
        assert_eq!(pinned.transaction().err(), Some(client::Error::State));

        driver.command(Command::Reload).unwrap();
        let status = load(&mut driver, submitted, 3);
        assert_eq!(status["error"], client::Error::Identity.to_string());
        assert_eq!(status["durableAcknowledged"], false);
    }

    #[test]
    fn observed_rejection_requires_a_correlated_durable_acknowledgement() {
        let (attempt, runtime) = crate::client::tests::prepared_driver_fixture();
        let context = serde_json::to_vec(&runtime.recovery_context().unwrap()).unwrap();
        let descriptor = || Descriptor {
            policy: attempt.transaction().policy().clone(),
            ..witness_test_descriptor()
        };
        let identity = attempt.record().identity();
        let reload = |private_bytes, revision| {
            let id = attempt.transaction().transaction_id().to_owned();
            let mut driver = Driver::recover_checked(descriptor(), &context, &id).unwrap();
            driver.poll().unwrap();
            let request = driver.request().unwrap();
            assert!(matches!(&request.data, RequestData::Load(id) if id == &identity.attempt_id));
            driver
                .complete(
                    request.id,
                    ServiceReply::Loaded(StoredRecord {
                        private_bytes,
                        revision,
                    }),
                )
                .unwrap();
            driver.poll().unwrap();
            driver
        };
        let check_rejected = |driver: &Driver| {
            let status = driver.status();
            assert_eq!(status["status"], "step_done");
            assert_eq!(status["phase"], "Rejected");
            assert_eq!(status["attemptId"], identity.attempt_id);
            assert_eq!(status["transactionId"], identity.transaction_id);
            assert_eq!(status["durableAcknowledged"], true);
            assert!(status.get("receipt").is_none());
            assert!(status.get("privateCommitted").is_none());
            assert!(driver.detachable());
        };

        for phase in ["Submitted", "Uncertain"] {
            // Start from an already broadcast fixture. Exercise the native request
            // and journal protocol without signing or submitting another transaction.
            let mut record: Json =
                serde_json::from_slice(&attempt.record().private_bytes().unwrap()).unwrap();
            record["phase"] = json!(phase);
            for outcome in ["acknowledged", "missing", "crossed", "wrong_digest"] {
                let mut driver = reload(Zeroizing::new(serde_json::to_vec(&record).unwrap()), 3);
                assert_eq!(driver.status()["phase"], phase);
                driver.command(Command::Observe).unwrap();
                driver.poll().unwrap();
                let observe = driver.request().unwrap();
                assert!(matches!(&observe.data, RequestData::Observe(tx)
                    if tx.transaction_id() == identity.transaction_id));
                driver
                    .complete(observe.id, ServiceReply::Observed(Observation::Rejected))
                    .unwrap();
                driver.poll().unwrap();
                let persist = driver.request().unwrap();
                let RequestData::Persist {
                    record,
                    expected_revision,
                } = &persist.data
                else {
                    panic!("expected durable rejection");
                };
                assert_eq!(*expected_revision, Some(3));
                assert_eq!(record.phase(), Phase::Rejected);
                assert!(!driver.detachable());
                let bytes = record.private_bytes().unwrap();
                let mut ack = StoreAcknowledgement {
                    identity: identity.clone(),
                    record_sha256: crate::artifacts::digest(&bytes),
                    revision: 4,
                };
                match outcome {
                    "crossed" => ack.identity.transaction_id = "0".repeat(64),
                    "wrong_digest" => ack.record_sha256 = "0".repeat(64),
                    _ => {}
                }
                let reply = if outcome == "missing" {
                    ServiceReply::Failure
                } else {
                    ServiceReply::Persisted(ack)
                };
                driver.complete(persist.id, reply).unwrap();
                driver.poll().unwrap();
                if outcome == "acknowledged" {
                    check_rejected(&driver);
                    check_rejected(&reload(bytes, 4));
                } else {
                    let status = driver.status();
                    assert_eq!(status["status"], "step_error");
                    assert_eq!(status["durableAcknowledged"], false);
                    assert!(!driver.detachable());
                }
            }
        }
    }

    #[test]
    fn maintenance_recovery_forbids_fresh_commands_before_dispatch() {
        for command in [
            Command::Prepare,
            Command::Submit,
            Command::Cancel,
            Command::Deadline,
        ] {
            let mut driver = prepared_driver();
            driver.recovery = Some(Arc::new(Recovery {
                target: None,
                scope: RecoveryScope::maintenance(&"a".repeat(64)).unwrap(),
                trusted_immutable_digest: None,
            }));
            assert_eq!(driver.command(command), Err(client::Error::State));
            assert!(driver.request().is_none());
            assert_eq!(driver.status()["phase"], "Prepared");
        }
    }

    fn prepared_maintenance_fixture() -> (SubmissionAttempt, host::Runtime) {
        use ledger::structure::{ContractDeploy, MaintenanceUpdate, Signature, SingleUpdate};
        use onchain_runtime::state::{
            ContractMaintenanceAuthority, ContractMaintenanceVerifyingKey, ContractState,
        };

        let mut rng = StdRng::seed_from_u64(23);
        let signer = base_crypto::schnorr::SigningKey::sample(&mut rng);
        let successor = base_crypto::schnorr::SigningKey::sample(&mut rng);
        let mut state = ContractState::<crate::Db> {
            maintenance_authority: ContractMaintenanceAuthority {
                committee: vec![ContractMaintenanceVerifyingKey::Schnorr(
                    signer.verifying_key(),
                )],
                threshold: 1,
                counter: 0,
            },
            ..Default::default()
        };
        let address = ContractDeploy::new(&mut rng, state.clone()).address();
        state.maintenance_authority.committee = vec![ContractMaintenanceVerifyingKey::Schnorr(
            successor.verifying_key(),
        )];
        state.maintenance_authority.counter = 1;
        let update = MaintenanceUpdate::<crate::Db>::new(
            address,
            vec![SingleUpdate::ReplaceAuthority(
                state.maintenance_authority.clone(),
            )],
            0,
        );
        let signature = Signature::Schnorr(signer.sign(&mut rng, &update.data_to_sign()));
        let intent = NativeIntent::empty(&mut rng, Timestamp::from_secs(2_000_000_000))
            .add_maintenance_update(update.add_signature(0, signature));
        let proved = proofless_maintenance(&intent).unwrap();
        let policy = witness_test_descriptor().policy;
        let sealed = crate::funding::one_intent(
            &policy.network_id,
            crate::funding::CONTRACT_SEGMENT,
            proved,
        )
        .seal(rng);
        let mut transaction = Vec::new();
        serialize::tagged_serialize(&sealed, &mut transaction).unwrap();
        let mut expected_state = Vec::new();
        serialize::tagged_serialize(&state, &mut expected_state).unwrap();
        let bound = client::PublicTransactionReference::from_bytes(
            policy,
            &transaction,
            20,
            &expected_state,
        )
        .unwrap()
        .bound_view();
        let context: host::Context = serde_json::from_slice(include_bytes!(
            "../tests/fixtures/private-state/context.json"
        ))
        .unwrap();
        let attempt_id = context.attempt_id.clone();
        let private_inputs = BTreeMap::from([("left".into(), "UIntRange<256>".into())]);
        let mut runtime = host::Runtime::new(
            context,
            &private_inputs,
            bound.contract_address().into(),
            "__noctium_maintenance".into(),
        )
        .unwrap();
        runtime.execution_finished(true).unwrap();
        let attempt = SubmissionAttempt::new(bound, &attempt_id, &mut runtime).unwrap();
        (attempt, runtime)
    }

    fn prepared_maintenance_driver(
        attempt: &SubmissionAttempt,
        runtime: &host::Runtime,
        transaction_id: &str,
    ) -> Driver {
        Driver::recover_from_journal(
            witness_test_descriptor(),
            &serde_json::to_vec(&runtime.recovery_context().unwrap()).unwrap(),
            Recovery {
                target: None,
                scope: RecoveryScope::prepared_maintenance(transaction_id).unwrap(),
                trusted_immutable_digest: Some(attempt.record().immutable_digest().unwrap()),
            },
        )
        .unwrap()
    }

    fn load_prepared_maintenance(
        driver: &mut Driver,
        private_bytes: Zeroizing<Vec<u8>>,
        revision: u64,
    ) {
        driver.poll().unwrap();
        let request = driver.request().unwrap();
        assert!(matches!(&request.data, RequestData::Load(id) if id == &"a".repeat(64)));
        driver
            .complete(
                request.id,
                ServiceReply::Loaded(StoredRecord {
                    private_bytes,
                    revision,
                }),
            )
            .unwrap();
        driver.poll().unwrap();
        assert!(driver.request().is_none());
    }

    #[test]
    fn prepared_maintenance_reload_checks_the_pinned_identity_and_prebroadcast_phase() {
        let (attempt, runtime) = prepared_maintenance_fixture();
        let bytes = || attempt.record().private_bytes().unwrap();
        let transaction_id = attempt.transaction().transaction_id().to_owned();
        let mut crossed = prepared_maintenance_driver(&attempt, &runtime, &"0".repeat(64));
        load_prepared_maintenance(&mut crossed, bytes(), 1);
        assert_eq!(
            crossed.status()["error"],
            client::Error::Identity.to_string()
        );
        assert_eq!(crossed.command(Command::Submit), Err(client::Error::State));
        assert!(crossed.request().is_none());

        let mut driver = prepared_maintenance_driver(&attempt, &runtime, &transaction_id);
        load_prepared_maintenance(&mut driver, bytes(), 1);
        assert_eq!(driver.status()["phase"], "Prepared");
        assert_eq!(driver.status()["durableAcknowledged"], true);

        for phase in [
            "Submitted",
            "Uncertain",
            "Accepted",
            "Rejected",
            "Cancelled",
        ] {
            let mut record: Json = serde_json::from_slice(&bytes()).unwrap();
            record["phase"] = json!(phase);
            driver.command(Command::Reload).unwrap();
            load_prepared_maintenance(
                &mut driver,
                Zeroizing::new(serde_json::to_vec(&record).unwrap()),
                2,
            );
            assert_eq!(driver.status()["error"], client::Error::State.to_string());
            assert_eq!(driver.command(Command::Submit), Err(client::Error::State));
            assert!(driver.request().is_none());
        }
    }

    #[test]
    fn prepared_maintenance_driver_dispatches_at_most_one_broadcast() {
        let (attempt, runtime) = prepared_maintenance_fixture();
        let transaction = attempt.transaction();
        let bytes = || attempt.record().private_bytes().unwrap();
        let mut driver =
            prepared_maintenance_driver(&attempt, &runtime, transaction.transaction_id());
        assert_eq!(driver.command(Command::Submit), Err(client::Error::State));
        load_prepared_maintenance(&mut driver, bytes(), 1);
        for command in [
            Command::Prepare,
            Command::Observe,
            Command::Commit,
            Command::Cancel,
            Command::Deadline,
        ] {
            assert_eq!(driver.command(command), Err(client::Error::State));
            assert!(driver.request().is_none());
        }

        let mut driver = begin_submission_for(driver);
        for (phase, previous, next) in [(Phase::Prepared, 1, 2), (Phase::Submitted, 2, 3)] {
            let write = driver.request().unwrap();
            let ack = persist_ack(&write, phase, Some(previous), next);
            driver
                .complete(write.id, ServiceReply::Persisted(ack))
                .unwrap();
            driver.poll().unwrap();
        }
        let submit = driver.request().unwrap();
        assert!(matches!(&submit.data, RequestData::Submit(bound)
            if bound.transaction_id() == transaction.transaction_id()
                && bound.bytes() == transaction.bytes()));
        driver
            .complete(submit.id, ServiceReply::Submitted(Submission::Broadcast))
            .unwrap();
        driver.poll().unwrap();
        let write = driver.request().unwrap();
        let ack = persist_ack(&write, Phase::Submitted, Some(3), 3);
        driver
            .complete(write.id, ServiceReply::Persisted(ack))
            .unwrap();
        driver.poll().unwrap();
        assert_eq!(driver.status()["status"], "step_done");
        assert_eq!(driver.status()["phase"], "Submitted");
        assert_eq!(driver.status()["durableAcknowledged"], true);
        assert_eq!(driver.command(Command::Submit), Err(client::Error::State));
        assert!(driver.request().is_none());

        // Even an obsolete journal response cannot restore this handle's dispatch authority.
        driver.command(Command::Reload).unwrap();
        load_prepared_maintenance(&mut driver, bytes(), 1);
        assert_eq!(driver.command(Command::Submit), Err(client::Error::State));
        assert!(driver.request().is_none());
    }

    pub(crate) fn prepared_driver() -> Driver {
        let (attempt, runtime) = crate::client::tests::prepared_driver_fixture();
        prepared_driver_for(attempt, runtime)
    }

    fn prepared_driver_for(attempt: SubmissionAttempt, runtime: host::Runtime) -> Driver {
        let policy = attempt.transaction().policy().clone();
        let descriptor = Descriptor {
            abi_version: 1,
            policy: policy.clone(),
            capabilities: Capabilities {
                chain: "chain".into(),
                funding: "wallet".into(),
                signing: "signer".into(),
                journal: "store".into(),
            },
        };
        let state = State {
            policy,
            contract: None,
            runtime: Some(runtime),
            attempt: Some(attempt),
            context: Zeroizing::new(Vec::new()),
            receipt: None,
            state_binding: None,
            proved_state: None,
            context_issued: false,
            durable: false,
            cancelled: false,
        };
        Driver::new(descriptor, state)
    }

    pub(crate) fn test_snapshot(policy: NetworkPolicy) -> Snapshot {
        Snapshot {
            chain: client::ChainIdentity {
                network_id: policy.network_id,
                genesis: policy.genesis,
                spec_version: policy.spec_version,
                transaction_version: policy.transaction_version,
                profile: policy.profile,
            },
            finalized_hash: "2".repeat(64),
            height: 20,
            state: ledger::structure::LedgerState::new("undeployed"),
            block: Default::default(),
        }
    }

    fn begin_submission() -> Driver {
        begin_submission_for(prepared_driver())
    }

    fn begin_submission_for(mut driver: Driver) -> Driver {
        let snapshot = test_snapshot(driver.adapter.policy.clone());
        driver.command(Command::Submit).unwrap();
        driver.poll().unwrap();
        let request = driver.request().unwrap();
        assert!(matches!(request.data, RequestData::Snapshot));
        driver
            .complete(request.id, ServiceReply::Snapshot(snapshot))
            .unwrap();
        driver.poll().unwrap();
        driver
    }

    fn persist_ack(
        request: &Request,
        phase: Phase,
        expected: Option<u64>,
        revision: u64,
    ) -> StoreAcknowledgement {
        let RequestData::Persist {
            record,
            expected_revision,
        } = &request.data
        else {
            panic!("expected journal persist")
        };
        assert_eq!(record.phase(), phase);
        assert_eq!(*expected_revision, expected);
        StoreAcknowledgement {
            identity: record.identity().clone(),
            record_sha256: crate::artifacts::digest(&record.private_bytes().unwrap()),
            revision,
        }
    }

    #[test]
    fn initial_persist_retry_reuses_record_before_one_broadcast() {
        let mut driver = begin_submission();
        let first = driver.request().unwrap();
        let ack = persist_ack(&first, Phase::Prepared, None, 1);
        driver.complete(first.id, ServiceReply::Failure).unwrap();
        driver.poll().unwrap();
        let retry = driver.request().unwrap();
        assert_ne!(retry.id, first.id);
        assert!(first.private_bytes().unwrap() == retry.private_bytes().unwrap());
        assert!(!driver.detachable());
        assert_eq!(
            driver
                .complete(first.id, ServiceReply::Persisted(ack))
                .err(),
            Some(client::Error::Identity)
        );
        let ack = persist_ack(&retry, Phase::Prepared, None, 1);
        driver
            .complete(retry.id, ServiceReply::Persisted(ack))
            .unwrap();
        driver.poll().unwrap();
        let pre = driver.request().unwrap();
        let ack = persist_ack(&pre, Phase::Submitted, Some(1), 2);
        let transaction_id = ack.identity.transaction_id.clone();
        driver
            .complete(pre.id, ServiceReply::Persisted(ack))
            .unwrap();
        driver.poll().unwrap();
        let submit = driver.request().unwrap();
        assert!(
            matches!(&submit.data, RequestData::Submit(tx) if tx.transaction_id() == transaction_id)
        );
        driver
            .complete(submit.id, ServiceReply::Submitted(Submission::Broadcast))
            .unwrap();
        driver.poll().unwrap();
        let post = driver.request().unwrap();
        let ack = persist_ack(&post, Phase::Submitted, Some(2), 2);
        assert!(pre.private_bytes().unwrap() == post.private_bytes().unwrap());
        driver
            .complete(post.id, ServiceReply::Persisted(ack))
            .unwrap();
        driver.poll().unwrap();
        assert!(driver.request().is_none());
        assert!(driver.detachable());
        assert_eq!(driver.status()["status"], "step_done");
        assert_eq!(driver.status()["phase"], "Submitted");
        assert_eq!(driver.status()["durableAcknowledged"], true);
    }

    #[test]
    fn initial_persist_retry_stops_on_mismatched_ack_repeat_failure_or_later_write() {
        for outcome in [
            "crossed",
            "wrong_digest",
            "wrong_revision",
            "twice",
            "later",
        ] {
            let mut driver = begin_submission();
            let first = driver.request().unwrap();
            let mut ack = persist_ack(&first, Phase::Prepared, None, 1);
            match outcome {
                "crossed" => ack.identity.transaction_id = "0".repeat(64),
                "wrong_digest" => ack.record_sha256 = "0".repeat(64),
                "wrong_revision" => ack.revision = 2,
                _ => {}
            }
            let reply = if outcome == "twice" {
                ServiceReply::Failure
            } else {
                ServiceReply::Persisted(ack)
            };
            driver.complete(first.id, reply).unwrap();
            driver.poll().unwrap();
            if outcome == "twice" || outcome == "later" {
                let next = driver.request().unwrap();
                if outcome == "twice" {
                    persist_ack(&next, Phase::Prepared, None, 1);
                } else {
                    persist_ack(&next, Phase::Submitted, Some(1), 2);
                }
                driver.complete(next.id, ServiceReply::Failure).unwrap();
                driver.poll().unwrap();
            }
            assert!(driver.request().is_none(), "{outcome}");
            assert_eq!(driver.status()["status"], "step_error");
            assert_eq!(driver.status()["durableAcknowledged"], false);
            assert!(!driver.detachable());
        }
    }

    #[test]
    fn fresh_cancellation_requires_revision_one_and_explicit_retry() {
        let mut driver = prepared_driver();
        driver.command(Command::Cancel).unwrap();
        driver.poll().unwrap();
        let first = driver.request().unwrap();
        let ack = persist_ack(&first, Phase::Cancelled, None, 2);
        driver
            .complete(first.id, ServiceReply::Persisted(ack))
            .unwrap();
        driver.poll().unwrap();
        assert!(driver.request().is_none());
        assert_eq!(driver.status()["status"], "step_error");
        assert_eq!(driver.status()["phase"], "Cancelled");
        assert_eq!(driver.status()["durableAcknowledged"], false);
        assert!(!driver.detachable());
        assert_eq!(
            driver.command(Command::Submit).err(),
            Some(client::Error::State)
        );

        driver.command(Command::Cancel).unwrap();
        driver.poll().unwrap();
        let retry = driver.request().unwrap();
        assert_ne!(retry.id, first.id);
        assert!(first.private_bytes().unwrap() == retry.private_bytes().unwrap());
        let ack = persist_ack(&retry, Phase::Cancelled, None, 1);
        driver
            .complete(retry.id, ServiceReply::Persisted(ack))
            .unwrap();
        driver.poll().unwrap();
        assert!(driver.request().is_none());
        assert_eq!(driver.status()["phase"], "Cancelled");
        assert_eq!(driver.status()["durableAcknowledged"], true);
        assert!(driver.detachable());
    }

    #[test]
    fn cancellation_racing_completed_preparation_retries_undurable_terminal_record() {
        let mut driver = prepared_driver();
        let state = driver.state.take().unwrap();
        driver.task = Some(Box::pin(futures::future::ready((
            state,
            Ok(json!({"status":"step_done"})),
        ))));
        driver.mode = Some(Command::Prepare);
        driver.command(Command::Cancel).unwrap();
        driver.poll().unwrap();
        let request = driver.request().unwrap();
        assert!(matches!(request.data, RequestData::Persist { .. }));
        assert!(!driver.detachable());
        driver.complete(request.id, ServiceReply::Failure).unwrap();
        driver.poll().unwrap();
        assert_eq!(driver.status()["phase"], "Cancelled");
        assert_eq!(driver.status()["durableAcknowledged"], false);
        assert!(!driver.detachable());
        assert_eq!(
            driver.command(Command::Submit).err(),
            Some(client::Error::State)
        );
        driver.command(Command::Cancel).unwrap();
        driver.poll().unwrap();
        let request = driver.request().unwrap();
        let RequestData::Persist { record, .. } = &request.data else {
            panic!("cancellation must only persist")
        };
        let ack = StoreAcknowledgement {
            identity: record.identity().clone(),
            record_sha256: crate::artifacts::digest(&record.private_bytes().unwrap()),
            revision: 1,
        };
        driver
            .complete(request.id, ServiceReply::Persisted(ack))
            .unwrap();
        driver.poll().unwrap();
        assert_eq!(driver.status()["phase"], "Cancelled");
        assert_eq!(driver.status()["durableAcknowledged"], true);
        assert!(driver.detachable());
        assert!(driver.request().is_none());
    }
}
