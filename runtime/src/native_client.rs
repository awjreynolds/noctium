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
pub(crate) use restored_runtime as restore_test_runtime;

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

#[cfg(test)]
pub(crate) mod tests;

mod driver;
pub(crate) use driver::Driver;
mod step;
