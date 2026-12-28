use super::*;
use crate::client::{
    ChainAdapter, ContractEvent, NetworkPolicy, ObservedReceipt, SubmissionAttempt, canonical_hash,
};
use crate::host;
use zeroize::Zeroize;

#[path = "config.rs"]
mod config;
pub use config::{Authority, Command, Network, Result};

const STORE: &str = "Project journal unavailable or inconsistent.";
const RESET: &str = "Local network or finalized history changed. Check local pins, then use deploy --new for a fresh deployment.";
const PENDING: &str = "Unsettled attempt. Run read to observe the original transaction.";
const MISMATCH: &str = "Deployment identity mismatch.";
const EMPTY: &str = "No deployment.";
const SOURCE: &str = "Contract.lean differs from the built contract. Build it again. Nothing sent.";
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
    pub revisions: Vec<Revision>,
    pub address: String,
    pub transaction: String,
    pub attempt: String,
    pub origin: Anchor,
    pub latest: Anchor,
    pub finalized: Anchor,
    pub last_attempt: String,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Revision {
    pub source: String,
    pub bundle: String,
    pub authority: Authority,
    pub transaction: String,
    pub block: Anchor,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Terminal {
    attempt: String,
    transaction: String,
    outcome: Outcome,
    #[serde(deserialize_with = "Deserialize::deserialize")]
    unchanged: Option<Anchor>,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Pending {
    source: String,
    bundle: String,
    authority: Authority,
    attempt: String,
    transaction: String,
    address: String,
    event: ContractEvent,
    before: Anchor,
    context: Vec<u8>,
}
#[derive(Clone, Copy, Serialize, Deserialize)]
enum Outcome {
    Partial,
    Conflict,
    FailedInPart,
    Merged,
    Superseded,
}
impl Outcome {
    fn reason(self) -> &'static str {
        match self {
            Self::Partial => "Partial acceptance. Reconciliation required.",
            Self::Conflict => "Private state conflict. Reconciliation required.",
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
    outcomes: Vec<Terminal>,
    account: String,
    #[serde(deserialize_with = "Deserialize::deserialize")]
    deployment: Option<Deployment>,
    #[serde(deserialize_with = "Deserialize::deserialize")]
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
    pub(super) async fn attempt(&self, id: &str) -> Result<SubmissionAttempt> {
        SubmissionAttempt::recover(self.0, id)
            .await
            .map_err(|_| STORE)
    }
}

pub(super) fn recorded_bundle(directory: &Path) -> Result<Option<String>> {
    DirectoryJournal::new(directory, Duration::from_secs(1))
        .and_then(|store| {
            store.with_state(false, |state| {
                let deployment = state
                    .project
                    .as_ref()
                    .and_then(|saved| saved.record.deployment.as_ref());
                Ok(deployment
                    .and_then(|deployment| deployment.revisions.last())
                    .map(|revision| revision.bundle.clone()))
            })
        })
        .map_err(|_| STORE)
}

pub struct Quote<'a> {
    pub account: &'static str,
    pub authority: &'a Authority,
    pub transaction: &'a str,
    pub dust: u128,
    pub cap: u128,
}

pub enum PreparationFailure<'a> {
    Assertion(&'a str),
    Internal,
}

pub trait ProjectAdapter: ChainAdapter {
    fn finalized_no_effect(&self, _transaction: &str) -> Option<Anchor> {
        None
    }

    fn network(&self) -> Result<Network>;
    fn runtime_hashes(&self) -> Result<(String, String)>;
    fn finalized_hash(&self, height: u64) -> Result<String>;
    fn public_state(&self, deployment: &Deployment) -> Result<Vec<u8>>;
    fn source(&self) -> Result<String>;
    fn retain(&self, session: &Path) -> Result<()>;
    #[expect(
        async_fn_in_trait,
        reason = "one command awaits its adapter on the calling thread"
    )]
    async fn prepare(
        &self,
        command: &Command,
        bundle: &str,
        deployment: Option<&Deployment>,
        journal: PrivateState<'_>,
    ) -> std::result::Result<(SubmissionAttempt, host::Runtime), PreparationFailure<'_>>;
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
    let pinned = &*crate::localnet::image::DEVELOPMENT_RUNTIME;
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
        for terminal in &self.outcomes {
            if let Some(anchor) = &terminal.unchanged {
                check_anchor(chain, anchor)?;
            }
        }
        if let Some(d) = &self.deployment {
            for revision in &d.revisions {
                check_anchor(chain, &revision.block)?;
            }
            check_anchor(chain, &d.latest)?;
            check_anchor(chain, &d.finalized)?;
        }
        if let Some(pending) = &self.pending {
            check_anchor(chain, &pending.before)?;
        }
        self.check_offline(store).await
    }

    async fn check_offline(&self, store: &DirectoryJournal) -> Result<()> {
        if let Some(d) = &self.deployment {
            let first = d.revisions.first().ok_or(STORE)?;
            if first.transaction != d.transaction
                || first.block != d.origin
                || d.finalized.height < d.latest.height
            {
                return Err(STORE);
            }
            for (index, revision) in d.revisions.iter().enumerate() {
                if !canonical_hash(&revision.source)
                    || !canonical_hash(&revision.bundle)
                    || revision.authority.counter as usize != index
                {
                    return Err(STORE);
                }
            }
            for id in [&d.attempt, &d.last_attempt] {
                let saved = SubmissionAttempt::recover(store, id)
                    .await
                    .map_err(|_| STORE)?;
                let tx = saved.transaction();
                if id == &d.attempt {
                    tx.check_deployment_authority(&first.authority.native()?)
                        .map_err(|_| STORE)?;
                }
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
        Ok(())
    }

    fn finish(&mut self, store: &DirectoryJournal) -> Result<()> {
        self.pending = None;
        self.save(store)
    }

    fn terminal(
        &mut self,
        store: &DirectoryJournal,
        chain: &impl ProjectAdapter,
        outcome: Outcome,
    ) -> Result<()> {
        let p = self.pending.as_ref().ok_or(STORE)?;
        let unchanged = if matches!(outcome, Outcome::FailedInPart) {
            chain.finalized_no_effect(&p.transaction)
        } else {
            None
        };
        if let Some(anchor) = &unchanged {
            if anchor.height <= p.before.height {
                return Err(STORE);
            }
            check_anchor(chain, anchor)?;
            check_anchor(chain, &p.before)?;
        }
        self.outcomes.push(Terminal {
            attempt: p.attempt.clone(),
            transaction: p.transaction.clone(),
            outcome,
            unchanged: unchanged.clone(),
        });
        self.finish(store)?;
        if unchanged.is_some() {
            Err("Failed in part. Finalized without contract changes.")
        } else {
            Err(outcome.reason())
        }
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
                        return self.terminal(store, chain, Outcome::Partial);
                    }
                    Err(crate::client::Error::FailedInPart) => {
                        return self.terminal(store, chain, Outcome::FailedInPart);
                    }
                    Err(crate::client::Error::IncludedElsewhere) => {
                        return self.terminal(store, chain, Outcome::Merged);
                    }
                    Err(crate::client::Error::StateSuperseded) => {
                        return self.terminal(store, chain, Outcome::Superseded);
                    }
                    _ => return Err(PENDING),
                };
                let latest = Anchor {
                    height: receipt.height,
                    hash: receipt.block_hash,
                };
                check_anchor(chain, &latest)?;
                let finalized = Anchor {
                    height: receipt.finalized_height,
                    hash: receipt.finalized_hash,
                };
                check_anchor(chain, &finalized)?;
                self.check(chain, store).await?;
                if !attempt
                    .commit_private(&mut runtime, store, 1)
                    .await
                    .map_err(|_| STORE)?
                    .committed
                {
                    return self.terminal(store, chain, Outcome::Conflict);
                }
                if let Some(d) = &mut self.deployment {
                    d.latest = latest;
                    d.finalized = finalized;
                    d.last_attempt = pending.attempt.clone();
                } else {
                    self.deployment = Some(Deployment {
                        revisions: vec![Revision {
                            source: pending.source.clone(),
                            bundle: pending.bundle.clone(),
                            authority: pending.authority.clone(),
                            transaction: pending.transaction.clone(),
                            block: latest.clone(),
                        }],
                        address: pending.address.clone(),
                        transaction: pending.transaction.clone(),
                        attempt: pending.attempt.clone(),
                        origin: latest.clone(),
                        finalized,
                        latest,
                        last_attempt: pending.attempt.clone(),
                    });
                }
                self.pending = None;
                self.check_offline(store).await?;
                return self.save(store);
            }
            Phase::PartiallyAccepted => return self.terminal(store, chain, Outcome::Partial),
            Phase::Conflicted => return self.terminal(store, chain, Outcome::Conflict),
            _ => return Err(STORE),
        }
        self.finish(store)?;
        Err("Attempt cancelled or rejected.")
    }
}

fn open_writer(directory: &Path) -> Result<DirectoryJournal> {
    let mut store = DirectoryJournal::new(directory, Duration::from_secs(1)).map_err(|_| STORE)?;
    let lock = store
        .open_private(&store.root.join("project.lock"), false)
        .map_err(|_| STORE)?;
    lock.try_lock().map_err(|_| "Project writer busy.")?;
    store.project_writer = Some(lock);
    Ok(store)
}

struct Staged {
    path: PathBuf,
    replaced: DirectoryJournal,
}

impl Drop for Staged {
    fn drop(&mut self) {
        if self.path.exists()
            && let Err(error) = fs::remove_dir_all(&self.path)
        {
            eprintln!("Cannot remove {}: {error}", self.path.display());
        }
    }
}

impl Staged {
    fn new(store: &mut DirectoryJournal, parent: &Path, name: &str) -> Result<Self> {
        let path = parent.join(format!(".{name}.staged-{:032x}", rand::random::<u128>()));
        let replaced = std::mem::replace(store, open_writer(&path)?);
        Ok(Self { path, replaced })
    }

    fn publish(self, store: &mut DirectoryJournal, parent: &Path, name: &str) -> Result<()> {
        let current = self.replaced.root.clone();
        let archived = parent.join(format!("{name}.archive-{:032x}", rand::random::<u128>()));
        if archived.try_exists().map_err(|_| STORE)? {
            return Err(STORE);
        }
        fs::rename(&current, &archived).map_err(|_| STORE)?;
        if let Err(error) = fs::rename(&self.path, &current) {
            fs::rename(&archived, &current).map_err(|_| STORE)?;
            eprintln!("Cannot start the new session: {error}. The old session stays in place.");
            return Err(STORE);
        }
        eprintln!(
            "Archived {}. The old deployment and its private state are no longer used.",
            archived.display()
        );
        sync_directory(parent).map_err(|_| STORE)?;
        store.root = current;
        Ok(())
    }
}

fn fresh(network: &Network) -> Record {
    Record {
        network: network.clone(),
        outcomes: Vec::new(),
        account: ACCOUNT.into(),
        deployment: None,
        pending: None,
    }
}

pub async fn run<'a>(
    project: &Path,
    directory: &Path,
    bundle: &str,
    args: &[&str],
    chain: &'a impl ProjectAdapter,
) -> std::result::Result<View, &'a str> {
    let command = Command::parse(args)?;
    if !matches!(
        command,
        Command::Deploy { .. } | Command::Call(_) | Command::Read
    ) {
        return Err("Node management requires the local supervisor.");
    }
    let network = Network::load(project)?;
    if command != Command::Read && !canonical_hash(bundle) {
        return Err(MISMATCH);
    }
    let mut store = open_writer(directory)?;
    let name = store
        .root
        .file_name()
        .and_then(|v| v.to_str())
        .ok_or(STORE)?
        .to_owned();
    let parent = store.root.parent().ok_or(STORE)?.to_owned();
    let guard = store
        .open_private(&parent.join(format!(".{name}.writer")), false)
        .map_err(|_| STORE)?;
    guard.try_lock().map_err(|_| "Project writer busy.")?;
    let mut record = store
        .with_state(false, |state| match &state.project {
            Some(saved) => Ok(saved.record.clone()),
            None if state.attempts.is_empty()
                && state.namespaces.is_empty()
                && state.receipts.is_empty() =>
            {
                Ok(fresh(&network))
            }
            None => Err(HostFailure),
        })
        .map_err(|_| STORE)?;
    if record.network != network || record.account != ACCOUNT {
        return Err(MISMATCH);
    }
    let before = check_network(chain, &network).await?;
    let archive = matches!(command, Command::Deploy { new: true, .. });
    let mut staged = None;
    if archive {
        if record.deployment.is_none()
            && record.pending.is_none()
            && record.outcomes.is_empty()
            && store
                .with_state(false, |s| Ok(s.project.is_none()))
                .map_err(|_| STORE)?
        {
            return Err("No existing project session to archive.");
        }
        if let Some(pending) = &record.pending {
            let diverged = std::iter::once(&pending.before)
                .chain(
                    record
                        .deployment
                        .iter()
                        .flat_map(|d| [&d.origin, &d.latest, &d.finalized]),
                )
                .any(|a| {
                    chain
                        .finalized_hash(a.height)
                        .is_ok_and(|h| canonical_hash(&h) && h != a.hash)
                });
            if !diverged {
                return Err(PENDING);
            }
        }
        staged = Some(Staged::new(&mut store, &parent, &name)?);
        record = fresh(&network);
    }
    record.check(chain, &store).await?;
    if let Some(terminal) = record.outcomes.iter().find(|t| t.unchanged.is_none()) {
        return Err(terminal.outcome.reason());
    }
    if record.pending.is_some() {
        if command != Command::Read {
            return Err(PENDING);
        }
        record.settle(chain, &store).await?;
    } else if command != Command::Read {
        let source = hash(
            &fs::read(project.join("Contract.lean")).map_err(|_| "Cannot read Contract.lean.")?,
        );
        let authority = match &command {
            Command::Deploy { authority, .. } => authority.clone(),
            _ => record
                .deployment
                .as_ref()
                .ok_or(EMPTY)?
                .revisions
                .last()
                .ok_or(STORE)?
                .authority
                .clone(),
        };
        if let Some(d) = &record.deployment {
            let revision = d.revisions.last().ok_or(STORE)?;
            if revision.bundle != bundle || revision.source != source {
                return Err(if revision.authority.committee.is_empty() {
                    "Locked deployment differs from source. Use deploy --new to archive and redeploy."
                } else {
                    "Deployment differs from source. Restore the recorded revision or use deploy --new."
                });
            }
        }
        let event = match (&command, &record.deployment) {
            (Command::Deploy { .. }, None) => ContractEvent::Deploy,
            (Command::Call(_), Some(_)) => ContractEvent::Call,
            (_, Some(_)) => return Err("Already deployed."),
            _ => return Err(EMPTY),
        };
        if chain.source()? != source {
            return Err(SOURCE);
        }
        if store
            .with_state(false, |state| {
                Ok(state.attempts.len() >= super::MAX_ATTEMPTS)
            })
            .map_err(|_| STORE)?
        {
            return Err("Journal full. No transaction prepared. Preserve this session.");
        }

        let (mut attempt, mut runtime) = chain
            .prepare(
                &command,
                bundle,
                record.deployment.as_ref(),
                PrivateState(&store),
            )
            .await
            .map_err(|error| match error {
                PreparationFailure::Assertion(message) => message,
                PreparationFailure::Internal => "Preparation refused.",
            })?;
        let tx = attempt.transaction();
        let id = attempt.record().identity();
        let journal: Private<Json> =
            serde_json::from_slice(attempt.record().journal_bytes()).map_err(|_| STORE)?;
        let dust = tx.dust_paid().map_err(|_| STORE)?;
        if tx.event() != event {
            return Err(MISMATCH);
        }
        if event == ContractEvent::Deploy {
            tx.check_deployment_authority(&authority.native()?)
                .map_err(|_| MISMATCH)?;
        }
        if tx.policy().genesis != network.genesis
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
            authority: &authority,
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
            source,
            bundle: bundle.into(),
            authority,
            attempt: id.attempt_id.clone(),
            transaction: tx.transaction_id().into(),
            address: tx.contract_address().into(),
            event,
            before: bound,
            context: private_json_bytes(&*context).map_err(|_| STORE)?.to_vec(),
        });
        let recovery = attempt.record().settlement_bound().map_err(|_| STORE)?;
        let writes = attempt.record().journal_bytes().len();
        let fits = store
            .with_state(false, |state| {
                state.project = Some(Checked::new(record.clone())?);
                let pending_size = private_json_bytes(state).map_err(|_| HostFailure)?.len();
                let json_byte_array = 4 * recovery;
                let receipt_and_project_fields = 8192;
                Ok(
                    pending_size + json_byte_array + writes + receipt_and_project_fields
                        <= byte_limit(),
                )
            })
            .map_err(|_| STORE)?;
        if !fits {
            return Err("Journal lacks space for settlement. Nothing sent.");
        }
        if event == ContractEvent::Deploy {
            chain.retain(&store.root)?;
        }
        if let Some(staged) = staged.take() {
            staged.publish(&mut store, &parent, &name)?;
        }
        store.checkpoint = Some(record.clone());
        match attempt.submit_once(&mut runtime, chain, &store).await {
            Ok(_) => record.settle(chain, &store).await?,
            Err(_) => {
                let pending = record.pending.as_ref().ok_or(STORE)?;
                return Err(if store.is_absent(&pending.attempt).await {
                    "Attempt not stored. Nothing sent."
                } else {
                    PENDING
                });
            }
        }
    }
    let head = check_network(chain, &network).await?;
    let deployment = record.deployment.as_mut().ok_or(EMPTY)?;
    if head.height < deployment.finalized.height {
        return Err(RESET);
    }
    let advance = head.height > deployment.finalized.height;
    check_anchor(chain, &deployment.finalized)?;
    deployment.finalized = head;
    let public_state = chain.public_state(deployment)?;
    check_anchor(chain, &deployment.origin)?;
    check_anchor(chain, &deployment.latest)?;
    check_anchor(chain, &deployment.finalized)?;
    if advance {
        record.save(&store)?;
    }
    let deployment = record.deployment.ok_or(EMPTY)?;
    Ok(View {
        deployment,
        public_state,
    })
}

#[cfg(all(test, unix))]
thread_local! {
    pub(crate) static BYTE_LIMIT: std::cell::Cell<usize> = const { std::cell::Cell::new(super::MAX_FILE) };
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
pub async fn audit_record(directory: &Path) -> Result<Json> {
    let store = open_writer(directory)?;
    let record = store
        .with_state(false, |state| {
            if state.project.is_none() && !state.attempts.is_empty() {
                return Err(HostFailure);
            }
            Ok(state.project.as_ref().map(|checked| checked.record.clone()))
        })
        .map_err(|_| STORE)?;
    let Some(record) = record else {
        return Ok(Json::Null);
    };
    if record.network != Network::default()
        || record.account != ACCOUNT
        || record.pending.is_some()
        || record.outcomes.iter().any(|t| t.unchanged.is_none())
    {
        return Err(STORE);
    }
    record.check_offline(&store).await?;
    let Some(deployment) = record.deployment else {
        return Ok(Json::Null);
    };
    let mut revisions = Vec::new();
    for (index, rev) in deployment.revisions.iter().enumerate() {
        if rev.authority.counter as usize != index
            || !canonical_hash(&rev.transaction)
            || !canonical_hash(&rev.source)
            || !canonical_hash(&rev.bundle)
            || !canonical_hash(&rev.block.hash)
        {
            return Err(STORE);
        }
        rev.authority.native()?;
        revisions.push(serde_json::json!({"source":rev.source,"bundle":rev.bundle,"transaction":rev.transaction,
            "block":{"height":rev.block.height.to_string(),"hash":rev.block.hash},"authority":rev.authority}));
    }
    Ok(serde_json::json!({"address":deployment.address,"revisions":revisions}))
}
