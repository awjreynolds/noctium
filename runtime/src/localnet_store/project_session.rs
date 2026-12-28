use super::*;
use crate::client::{
    ChainAdapter, ContractEvent, NetworkPolicy, ObservedReceipt, SubmissionAttempt, canonical_hash,
};
use crate::host;
use zeroize::Zeroize;

#[path = "config.rs"]
mod config;
pub use config::{Command, Network, Result};

const STORE: &str = "Project journal unavailable or inconsistent.";
const RESET: &str = "Local network or finalized history changed. Refusing this deployment.";
const PENDING: &str = "Unsettled attempt. Run read to observe the original transaction.";
const MISMATCH: &str = "Deployment identity mismatch.";
const EMPTY: &str = "No deployment.";
const ACCOUNT: &str = "dev-genesis";

#[derive(Clone, Serialize, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct Anchor {
    pub height: u64,
    pub hash: String,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Deployment {
    pub address: String,
    pub transaction: String,
    pub attempt: String,
    pub origin: Anchor,
    pub latest: Anchor,
    pub last_attempt: String,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Pending {
    blocked: Option<Blocked>,
    attempt: String,
    transaction: String,
    address: String,
    event: ContractEvent,
    before: Anchor,
    context: Vec<u8>,
}
#[derive(Clone, Copy, Serialize, Deserialize)]
enum Blocked {
    FailedInPart,
    Merged,
    Superseded,
}
impl Blocked {
    fn reason(self) -> &'static str {
        match self {
            Self::FailedInPart => "Failed in part. Reconciliation required.",
            Self::Merged => "Merged transaction. Reconciliation required.",
            Self::Superseded => "State superseded. Reconciliation required.",
        }
    }
}
impl Drop for Pending {
    fn drop(&mut self) {
        self.context.zeroize();
    }
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Record {
    network: Network,
    bundle: String,
    authority: String,
    account: String,
    deployment: Option<Deployment>,
    pending: Option<Pending>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Checked {
    record: Record,
    digest: String,
}

impl Checked {
    pub(super) fn new(record: Record) -> std::result::Result<Self, HostFailure> {
        let digest = hash(&private_json_bytes(&record).map_err(|_| HostFailure)?);
        Ok(Self { record, digest })
    }
    pub(super) fn verify(&self) -> std::result::Result<(), HostFailure> {
        if self.digest != hash(&private_json_bytes(&self.record).map_err(|_| HostFailure)?) {
            return Err(HostFailure);
        }
        Ok(())
    }
}

pub struct PrivateState<'a>(&'a DirectoryJournal);
impl PrivateState<'_> {
    pub fn revision(&self, namespace: &str) -> Result<String> {
        self.0.revision(namespace).map_err(|_| STORE)
    }
    pub fn value(&self, namespace: &str, key: &str) -> Result<Option<Json>> {
        self.0.private_value(namespace, key).map_err(|_| STORE)
    }
}

pub struct Quote<'a> {
    pub account: &'static str,
    pub authority: &'static str,
    pub transaction: &'a str,
    pub dust: u128,
    pub cap: u128,
}

pub trait ProjectAdapter: ChainAdapter {
    fn network(&self) -> Result<Network>;
    fn runtime_hashes(&self) -> Result<(String, String)>;
    fn finalized_hash(&self, height: u64) -> Result<String>;
    fn public_state(&self, deployment: &Deployment) -> Result<Vec<u8>>;
    fn prepare(
        &self,
        command: &Command,
        bundle: &str,
        deployment: Option<&Deployment>,
        journal: PrivateState<'_>,
    ) -> Result<(SubmissionAttempt, host::Runtime)>;
    fn approve(&self, quote: Quote<'_>) -> bool;
}

pub struct View {
    pub deployment: Deployment,
    pub public_state: Vec<u8>,
}

fn check_anchor(chain: &impl ProjectAdapter, anchor: &Anchor) -> Result<()> {
    if !canonical_hash(&anchor.hash)
        || chain.finalized_hash(anchor.height).map_err(|_| RESET)? != anchor.hash
    {
        return Err(RESET);
    }
    Ok(())
}

async fn check_network(chain: &impl ProjectAdapter, network: &Network) -> Result<Anchor> {
    if chain.network().map_err(|_| RESET)? != *network {
        return Err(RESET);
    }
    let (code, metadata) = chain.runtime_hashes().map_err(|_| RESET)?;
    let pinned = &*crate::localnet::DEVELOPMENT_RUNTIME;
    if code != pinned.code || metadata != pinned.metadata {
        return Err(RESET);
    }
    let snapshot = chain.snapshot().await.map_err(|_| RESET)?;
    snapshot
        .validate(&NetworkPolicy {
            network_id: "undeployed".into(),
            genesis: network.genesis.clone(),
            spec_version: 3_000_000,
            transaction_version: 4,
            profile: crate::profile::NAME.into(),
            max_dust: 10u128.pow(22),
        })
        .map_err(|_| RESET)?;
    let before = Anchor {
        height: snapshot.height,
        hash: snapshot.finalized_hash,
    };
    check_anchor(chain, &before)?;
    Ok(before)
}

impl Record {
    async fn check(&self, chain: &impl ProjectAdapter, store: &DirectoryJournal) -> Result<()> {
        if let Some(d) = &self.deployment {
            check_anchor(chain, &d.origin)?;
            check_anchor(chain, &d.latest)?;
            for id in [&d.attempt, &d.last_attempt] {
                let saved = SubmissionAttempt::recover(store, id)
                    .await
                    .map_err(|_| STORE)?;
                let tx = saved.transaction();
                let receipt = saved.record().cas_receipt().ok_or(STORE)?;
                store
                    .with_state(false, |state| {
                        let known = state.receipts.get(id).ok_or(HostFailure)?;
                        if !known.committed
                            || known.identity != *saved.record().identity()
                            || known.identity != receipt.identity
                            || known.revision != receipt.revision
                            || !receipt.committed
                        {
                            return Err(HostFailure);
                        }
                        if id == &d.last_attempt && self.pending.is_none() {
                            let journal: Private<Json> =
                                serde_json::from_slice(saved.record().journal_bytes())
                                    .map_err(|_| HostFailure)?;
                            let namespace = journal["namespace"].as_str().ok_or(HostFailure)?;
                            if known.revision
                                != format!(
                                    "r{}",
                                    state.namespaces.get(namespace).ok_or(HostFailure)?.revision
                                )
                            {
                                return Err(HostFailure);
                            }
                        }
                        Ok(())
                    })
                    .map_err(|_| STORE)?;
                if saved.record().phase() != Phase::Committed
                    || tx.contract_address() != d.address
                    || tx.policy().genesis != self.network.genesis
                    || (id == &d.attempt
                        && (tx.event() != ContractEvent::Deploy
                            || tx.transaction_id() != d.transaction))
                {
                    return Err(MISMATCH);
                }
            }
        }
        if let Some(pending) = &self.pending {
            check_anchor(chain, &pending.before)?;
        }
        Ok(())
    }

    fn finish(&mut self, store: &DirectoryJournal) -> Result<()> {
        self.pending = None;
        self.save(store)
    }

    fn block(&mut self, store: &DirectoryJournal, outcome: Blocked) -> Result<()> {
        self.pending.as_mut().ok_or(STORE)?.blocked = Some(outcome);
        self.save(store)?;
        Err(outcome.reason())
    }

    fn save(&self, store: &DirectoryJournal) -> Result<()> {
        store
            .with_state(true, |state| {
                state.project = Some(Checked::new(self.clone())?);
                Ok(())
            })
            .map_err(|_| STORE)
    }

    async fn settle(
        &mut self,
        chain: &impl ProjectAdapter,
        store: &DirectoryJournal,
    ) -> Result<()> {
        let pending = self.pending.as_ref().ok_or(STORE)?;
        let mut attempt = SubmissionAttempt::recover(store, &pending.attempt)
            .await
            .map_err(|_| STORE)?;
        let tx = attempt.transaction();
        if pending.transaction != tx.transaction_id()
            || pending.address != tx.contract_address()
            || pending.event != tx.event()
            || tx.policy().genesis != self.network.genesis
        {
            return Err(MISMATCH);
        }
        let mut runtime = crate::native_client::restored_runtime(&pending.context, &attempt)
            .map_err(|_| STORE)?;
        match attempt.record().phase() {
            Phase::Prepared => attempt
                .cancel(&mut runtime, store)
                .await
                .map_err(|_| STORE)?,
            Phase::Cancelled | Phase::Rejected => (),
            Phase::Submitted | Phase::Uncertain | Phase::AwaitingCas | Phase::Committed => {
                let result = attempt.observe_once(&mut runtime, chain, store).await;
                if attempt.record().phase() == Phase::Rejected {
                    self.finish(store)?;
                    return Err("Transaction rejected.");
                }
                let receipt = match result {
                    Ok(Some(ObservedReceipt::Full(receipt))) => receipt,
                    Ok(Some(ObservedReceipt::Partial(_))) => {
                        return Err("Partial acceptance. Reconciliation required.");
                    }
                    Err(crate::client::Error::FailedInPart) => {
                        return self.block(store, Blocked::FailedInPart);
                    }
                    Err(crate::client::Error::IncludedElsewhere) => {
                        return self.block(store, Blocked::Merged);
                    }
                    Err(crate::client::Error::StateSuperseded) => {
                        return self.block(store, Blocked::Superseded);
                    }
                    _ => return Err(PENDING),
                };
                let latest = Anchor {
                    height: receipt.height,
                    hash: receipt.block_hash,
                };
                check_anchor(chain, &latest)?;
                check_anchor(
                    chain,
                    &Anchor {
                        height: receipt.finalized_height,
                        hash: receipt.finalized_hash,
                    },
                )?;
                self.check(chain, store).await?;
                if !attempt
                    .commit_private(&mut runtime, store, 1)
                    .await
                    .map_err(|_| STORE)?
                    .committed
                {
                    return Err(STORE);
                }
                if let Some(d) = &mut self.deployment {
                    d.latest = latest;
                    d.last_attempt = pending.attempt.clone();
                } else {
                    self.deployment = Some(Deployment {
                        address: pending.address.clone(),
                        transaction: pending.transaction.clone(),
                        attempt: pending.attempt.clone(),
                        origin: latest.clone(),
                        latest,
                        last_attempt: pending.attempt.clone(),
                    });
                }
                return self.finish(store);
            }
            Phase::PartiallyAccepted => return Err("Partial acceptance. Reconciliation required."),
            Phase::Conflicted => return Err("Private state conflict. Reconciliation required."),
            _ => return Err(STORE),
        }
        self.finish(store)?;
        Err("Attempt cancelled or rejected.")
    }
}

pub async fn run(
    project: &Path,
    directory: &Path,
    bundle: &str,
    args: &[&str],
    chain: &impl ProjectAdapter,
) -> Result<View> {
    let command = Command::parse(args)?;
    if !matches!(
        command,
        Command::DeployLocked | Command::Call(_) | Command::Read
    ) {
        return Err("Node management requires the local supervisor.");
    }
    let network = Network::load(project)?;
    if command != Command::Read && !canonical_hash(bundle) {
        return Err(MISMATCH);
    }
    let mut store = DirectoryJournal::new(directory, Duration::from_secs(1)).map_err(|_| STORE)?;
    let lock = store
        .open_private(&store.root.join("project.lock"), false)
        .map_err(|_| STORE)?;
    lock.try_lock().map_err(|_| "Project writer busy.")?;
    store.project_writer = Some(lock);
    let mut record = store
        .with_state(false, |state| match &state.project {
            Some(saved) => Ok(saved.record.clone()),
            None if state.attempts.is_empty()
                && state.namespaces.is_empty()
                && state.receipts.is_empty() =>
            {
                Ok(Record {
                    network: network.clone(),
                    bundle: bundle.into(),
                    authority: "locked".into(),
                    account: ACCOUNT.into(),
                    deployment: None,
                    pending: None,
                })
            }
            None => Err(HostFailure),
        })
        .map_err(|_| STORE)?;
    if record.network != network
        || (command != Command::Read && record.deployment.is_some() && record.bundle != bundle)
        || record.authority != "locked"
        || record.account != ACCOUNT
    {
        return Err(MISMATCH);
    }
    let before = check_network(chain, &network).await?;
    record.check(chain, &store).await?;
    if let Some(blocked) = record.pending.as_ref().and_then(|p| p.blocked) {
        return Err(blocked.reason());
    }
    if record.pending.is_some() {
        if command != Command::Read {
            return Err(PENDING);
        }
        record.settle(chain, &store).await?;
    } else if command != Command::Read {
        let event = match (&command, &record.deployment) {
            (Command::DeployLocked, None) => ContractEvent::Deploy,
            (Command::Call(_), Some(_)) => ContractEvent::Call,
            (_, Some(_)) => return Err("Already deployed."),
            _ => return Err(EMPTY),
        };
        if store
            .with_state(false, |state| {
                Ok(state.attempts.len() >= super::MAX_ATTEMPTS)
            })
            .map_err(|_| STORE)?
        {
            return Err("Journal full. No transaction prepared. Preserve this session.");
        }
        record.bundle = bundle.into();
        let (mut attempt, mut runtime) = chain
            .prepare(
                &command,
                bundle,
                record.deployment.as_ref(),
                PrivateState(&store),
            )
            .map_err(|_| "Preparation refused.")?;
        let tx = attempt.transaction();
        let id = attempt.record().identity();
        let journal: Private<Json> =
            serde_json::from_slice(attempt.record().journal_bytes()).map_err(|_| STORE)?;
        let dust = tx.dust_paid().map_err(|_| STORE)?;
        if tx.event() != event
            || (event == ContractEvent::Deploy && tx.locked_deployment().is_err())
            || tx.policy().genesis != network.genesis
            || tx.after_height() < before.height
            || dust > tx.policy().max_dust
            || tx.policy().max_dust > 10u128.pow(22)
            || record
                .deployment
                .as_ref()
                .is_some_and(|d| d.address != tx.contract_address())
            || matches!(&command, Command::Call(op) if journal["entrypoint"].as_str() != Some(op))
            || store
                .revision(journal["namespace"].as_str().ok_or(STORE)?)
                .map_err(|_| STORE)?
                != id.base_revision
            || !store.is_absent(&id.attempt_id).await
        {
            return Err(MISMATCH);
        }
        let bound = Anchor {
            height: tx.after_height(),
            hash: chain.finalized_hash(tx.after_height()).map_err(|_| RESET)?,
        };
        check_anchor(chain, &before)?;
        check_anchor(chain, &bound)?;
        if !chain.approve(Quote {
            account: ACCOUNT,
            authority: "locked",
            transaction: tx.transaction_id(),
            dust,
            cap: tx.policy().max_dust,
        }) {
            return Err("Dispatch refused.");
        }
        check_network(chain, &network).await?;
        check_anchor(chain, &before)?;
        check_anchor(chain, &bound)?;
        record.check(chain, &store).await?;
        let context = Private::new(runtime.recovery_context().map_err(|_| STORE)?);
        record.pending = Some(Pending {
            blocked: None,
            attempt: id.attempt_id.clone(),
            transaction: tx.transaction_id().into(),
            address: tx.contract_address().into(),
            event,
            before: bound,
            context: private_json_bytes(&*context).map_err(|_| STORE)?.to_vec(),
        });
        store.checkpoint = Some(record.clone());
        if attempt
            .submit_once(&mut runtime, chain, &store)
            .await
            .is_err()
        {
            return Err(
                if store
                    .is_absent(&record.pending.as_ref().ok_or(STORE)?.attempt)
                    .await
                {
                    "Attempt not stored. Nothing sent."
                } else {
                    PENDING
                },
            );
        }
        record.settle(chain, &store).await?;
    }
    let deployment = record.deployment.ok_or(EMPTY)?;
    let public_state = chain.public_state(&deployment).map_err(|_| RESET)?;
    check_anchor(chain, &deployment.origin)?;
    check_anchor(chain, &deployment.latest)?;
    Ok(View {
        deployment,
        public_state,
    })
}

#[cfg(all(test, unix))]
thread_local! {
    pub(crate) static KILL_AFTER: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(all(test, unix))]
pub(super) fn after_write() {
    KILL_AFTER.with(|count| {
        if count.get() == 1 {
            unsafe { libc::raise(libc::SIGKILL) };
        }
        count.set(count.get().saturating_sub(1));
    });
}
