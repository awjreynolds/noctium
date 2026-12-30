pub use super::project_config::{Authority, Command, Network, Result};
pub use super::store::{Anchor, Deployment, EqualSource, Revision};
#[cfg(all(test, unix))]
pub(crate) use super::store::{BYTE_LIMIT, FAIL_PHASE, KILL_AFTER};
use super::store::{
    Checked, DirectoryJournal, FileLock, MAX_ATTEMPTS, Outcome, Pending, Record, Terminal,
    byte_limit, hash, sync_directory,
};
use crate::client::{
    ChainAdapter, ContractEvent, JournalStore, NetworkPolicy, ObservedReceipt, SubmissionAttempt,
    canonical_hash,
};
use crate::host;
use crate::{
    client::HostFailure,
    host::private_json::{Private, private_json_bytes},
    lifecycle::Phase,
};
use serde_json::Value as Json;
use std::{
    fs,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

const STORE: &str = "Project journal unavailable or inconsistent.";
const RESET: &str = "Local network or finalized history changed. Check local pins, then use deploy --new for a fresh deployment.";
const PENDING: &str = "Unsettled attempt. Run read to observe the original transaction.";
const MISMATCH: &str = "Deployment identity mismatch.";
const EMPTY: &str = "No deployment.";
const SOURCE: &str = "Contract.lean differs from the built contract. Build it again. Nothing sent.";
const ACCOUNT: &str = "dev-genesis";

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

pub(super) struct Recorded {
    pub(super) bundle: String,
    pub(super) source: String,
    pub(super) equal_source: Option<EqualSource>,
    pub(super) unsettled: bool,
    pub(super) locked: bool,
}

impl Recorded {
    /// Whether a call with this source text needs a comparison with the recorded bundle.
    pub(super) fn needs_comparison(&self, source: &str) -> bool {
        !self.unsettled && !self.knows(source)
    }

    /// Whether this source text is the recorded one or was compared with it.
    pub(super) fn knows(&self, source: &str) -> bool {
        self.source == source || is_noted(self.equal_source.as_ref(), &self.bundle, source)
    }

    /// Returns the refusal of a source text that gives another contract.
    pub(super) fn differs(&self) -> &'static str {
        differs(self.locked)
    }
}

/// Returns the refusal of another contract for a locked or an owned deployment.
fn differs(locked: bool) -> &'static str {
    if locked {
        "Locked deployment differs from source. Use deploy --new to archive and redeploy."
    } else {
        "Deployment differs from source. Restore the recorded revision or use deploy --new."
    }
}

fn is_noted(note: Option<&EqualSource>, bundle: &str, source: &str) -> bool {
    note.is_some_and(|note| note.bundle == bundle && note.source == source)
}

/// Returns the last recorded revision, or nothing before the first deployment.
pub(super) fn recorded_bundle(directory: &Path, preview: bool) -> Result<Option<Recorded>> {
    let (_guard, store) = open_session_mode(directory, preview)?;
    store
        .with_state(false, |state| {
            let Some(record) = state.project.as_ref().map(|saved| &saved.record) else {
                return Ok(None);
            };
            let revision = record.deployment.as_ref().and_then(|d| d.revisions.last());
            Ok(revision.map(|revision| Recorded {
                bundle: revision.bundle.clone(),
                source: revision.source.clone(),
                equal_source: record.equal_source.clone(),
                unsettled: record.pending.is_some(),
                locked: revision.authority.committee.is_empty(),
            }))
        })
        .map_err(|_| STORE)
}

pub struct Quote<'a> {
    pub address: &'a str,
    pub source: &'a str,
    pub equal_source: Option<&'a str>,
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
    /// Another source text whose build equals a recorded bundle.
    fn equal_source(&self) -> Option<&EqualSource>;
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
    pub latest_transaction: String,
    pub deployment: Deployment,
    pub equal_source: Option<String>,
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

impl Pending {
    fn revision(&self, block: &Anchor) -> Revision {
        Revision {
            source: self.source.clone(),
            bundle: self.bundle.clone(),
            authority: self.authority.clone(),
            transaction: self.transaction.clone(),
            block: block.clone(),
        }
    }
}

impl Record {
    fn latest_bundle(&self) -> Option<&str> {
        let revision = self.deployment.as_ref()?.revisions.last()?;
        Some(&revision.bundle)
    }

    /// Returns the noted source text of the latest revision.
    fn equal_source(&self) -> Option<&str> {
        let note = self.equal_source.as_ref()?;
        (self.latest_bundle() == Some(&note.bundle)).then_some(&note.source)
    }

    /// Saves a new equal text only when it was compared with the latest revision.
    fn note(&mut self, equal: Option<&EqualSource>, store: &DirectoryJournal) -> Result<()> {
        let Some(equal) = equal.filter(|equal| self.latest_bundle() == Some(&equal.bundle)) else {
            return Ok(());
        };
        self.equal_source = Some(equal.clone());
        self.save(store)
    }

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
                    || (index > 0
                        && revision.authority != d.revisions[index - 1].authority.successor()?)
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
                let receipt = match result {
                    Err(crate::client::Error::Rejected) => {
                        self.finish(store)?;
                        return Err("Transaction rejected.");
                    }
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
                    if pending.event == ContractEvent::Maintain {
                        if pending.authority
                            != d.revisions.last().ok_or(STORE)?.authority.successor()?
                        {
                            return Err(MISMATCH);
                        }
                        d.revisions.push(pending.revision(&latest));
                    }
                    d.latest = latest;
                    d.finalized = finalized;
                    d.last_attempt = pending.attempt.clone();
                } else {
                    self.deployment = Some(Deployment {
                        revisions: vec![pending.revision(&latest)],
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

fn lock_writer(path: &Path) -> Result<FileLock> {
    let file = DirectoryJournal::open_private(path, false).map_err(|_| STORE)?;
    FileLock::exclusive(file, Instant::now()).map_err(|_| "Project writer busy.")
}

fn open_writer(directory: &Path) -> Result<DirectoryJournal> {
    let mut store = DirectoryJournal::new(directory, Duration::from_secs(1)).map_err(|_| STORE)?;
    store.project_writer = Some(lock_writer(&store.root.join("project.lock"))?);
    Ok(store)
}

#[cfg(all(test, unix))]
thread_local! {
    pub(crate) static STOP_AFTER_RENAME: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn rename_session(from: &Path, to: &Path) -> std::io::Result<()> {
    fs::rename(from, to)?;
    #[cfg(all(test, unix))]
    if STOP_AFTER_RENAME.replace(STOP_AFTER_RENAME.get().saturating_sub(1)) == 1 {
        std::process::exit(72);
    }
    Ok(())
}

fn recover_swap(parent: &Path, name: &str) -> Result<()> {
    let swap = parent.join(format!(".{name}.swap"));
    if !swap.try_exists().map_err(|_| STORE)? {
        return Ok(());
    }
    sync_directory(&swap).map_err(|_| STORE)?;
    let previous = swap.join("previous");
    let current = parent.join(name);
    if previous.try_exists().map_err(|_| STORE)? {
        if !previous.join("state.json").is_file() || !previous.join("project.lock").is_file() {
            return Err(STORE);
        }
        let destination = if current.try_exists().map_err(|_| STORE)? {
            if !current.join("state.json").is_file() {
                return Err(STORE);
            }
            parent.join(format!("{name}.archive-{:032x}", rand::random::<u128>()))
        } else {
            current
        };
        if destination.try_exists().map_err(|_| STORE)? {
            return Err(STORE);
        }
        rename_session(&previous, &destination).map_err(|_| STORE)?;
        if destination.file_name() != Some(name.as_ref()) {
            eprintln!(
                "Archived {}. The old deployment and its private state are no longer used.",
                destination.display()
            );
        }
        sync_directory(parent).map_err(|_| STORE)?;
        sync_directory(&swap).map_err(|_| STORE)?;
    }
    fs::remove_dir(&swap).map_err(|_| STORE)?;
    sync_directory(parent).map_err(|_| STORE)
}

fn open_session(directory: &Path) -> Result<(FileLock, DirectoryJournal)> {
    open_session_mode(directory, false)
}

fn open_session_mode(directory: &Path, preview: bool) -> Result<(FileLock, DirectoryJournal)> {
    if !directory.is_absolute() {
        return Err(STORE);
    }
    let parent = directory.parent().ok_or(STORE)?;
    let name = directory
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or(STORE)?;
    if preview && !parent.is_dir() {
        return Err(EMPTY);
    }
    super::store::provision_directory(parent).map_err(|_| STORE)?;
    let guard = lock_writer(&parent.join(format!(".{name}.writer")))?;
    if preview {
        if parent
            .join(format!(".{name}.swap"))
            .try_exists()
            .map_err(|_| STORE)?
        {
            return Err("Interrupted deployment. Run read first.");
        }
        if !directory.join("state.json").is_file() {
            return Err(EMPTY);
        }
    } else {
        recover_swap(parent, name)?;
    }
    Ok((guard, open_writer(directory)?))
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
        let swap = parent.join(format!(".{name}.swap"));
        super::store::provision_directory(&swap).map_err(|_| STORE)?;
        sync_directory(parent).map_err(|_| STORE)?;
        rename_session(&current, &swap.join("previous")).map_err(|_| STORE)?;
        sync_directory(&swap).map_err(|_| STORE)?;
        sync_directory(parent).map_err(|_| STORE)?;
        let published = rename_session(&self.path, &current);
        sync_directory(parent).map_err(|_| STORE)?;
        recover_swap(parent, name)?;
        published.map_err(|_| STORE)?;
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
        equal_source: None,
    }
}

struct Authorized {
    source: String,
    authority: Authority,
    event: ContractEvent,
}

struct PreparedSession {
    pending: Pending,
    attempt: SubmissionAttempt,
    runtime: host::Runtime,
}

fn request(project: &Path, bundle: &str, args: &[&str]) -> Result<(Command, Network)> {
    let command = Command::parse(args)?;
    if !matches!(
        command,
        Command::Deploy { .. } | Command::Upgrade | Command::Call(_) | Command::Read
    ) {
        return Err("Node management requires the local supervisor.");
    }
    let network = Network::load(project)?;
    if command != Command::Read && !canonical_hash(bundle) {
        return Err(MISMATCH);
    }
    Ok((command, network))
}

fn read_record(store: &DirectoryJournal, network: &Network) -> Result<Record> {
    store
        .with_state(false, |state| match &state.project {
            Some(saved) => Ok(saved.record.clone()),
            None if state.attempts.is_empty()
                && state.namespaces.is_empty()
                && state.receipts.is_empty() =>
            {
                Ok(fresh(network))
            }
            None => Err(HostFailure),
        })
        .map_err(|_| STORE)
}

fn check_archivable(
    store: &DirectoryJournal,
    record: &Record,
    chain: &impl ProjectAdapter,
) -> Result<()> {
    if record.deployment.is_none()
        && record.pending.is_none()
        && record.outcomes.is_empty()
        && store
            .with_state(false, |state| Ok(state.project.is_none()))
            .map_err(|_| STORE)?
    {
        return Err("No existing project session to archive.");
    }
    if let Some(pending) = &record.pending {
        let diverged = std::iter::once(&pending.before)
            .chain(record.deployment.iter().flat_map(|deployment| {
                [
                    &deployment.origin,
                    &deployment.latest,
                    &deployment.finalized,
                ]
            }))
            .any(|anchor| {
                chain
                    .finalized_hash(anchor.height)
                    .is_ok_and(|hash| canonical_hash(&hash) && hash != anchor.hash)
            });
        if !diverged {
            return Err(PENDING);
        }
    }
    Ok(())
}

fn authorize_session_command(
    project: &Path,
    bundle: &str,
    command: &Command,
    record: &Record,
    store: &DirectoryJournal,
    chain: &impl ProjectAdapter,
) -> Result<Authorized> {
    let mut source =
        hash(&fs::read(project.join("Contract.lean")).map_err(|_| "Cannot read Contract.lean.")?);
    let mut authority = match command {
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
    if let Some(deployment) = &record.deployment {
        let revision = deployment.revisions.last().ok_or(STORE)?;
        if matches!(command, Command::Call(_))
            && (is_noted(chain.equal_source(), &revision.bundle, &source)
                || is_noted(record.equal_source.as_ref(), &revision.bundle, &source))
        {
            source.clone_from(&revision.source);
        }
        if *command == Command::Upgrade {
            authority = revision.authority.successor()?;
        } else if revision.bundle != bundle || revision.source != source {
            return Err(differs(revision.authority.committee.is_empty()));
        }
    }
    let event = match (command, &record.deployment) {
        (Command::Deploy { .. }, None) => ContractEvent::Deploy,
        (Command::Upgrade, Some(_)) => ContractEvent::Maintain,
        (Command::Call(_), Some(_)) => ContractEvent::Call,
        (_, Some(_)) => return Err("Already deployed."),
        _ => return Err(EMPTY),
    };
    if chain.source()? != source {
        return Err(SOURCE);
    }
    if store
        .with_state(false, |state| Ok(state.attempts.len() >= MAX_ATTEMPTS))
        .map_err(|_| STORE)?
    {
        return Err("Journal full. No transaction prepared. Preserve this session.");
    }
    Ok(Authorized {
        source,
        authority,
        event,
    })
}

async fn prepare_session_attempt<'a>(
    command: &Command,
    bundle: &str,
    authorized: Authorized,
    before: &Anchor,
    record: &Record,
    store: &DirectoryJournal,
    chain: &'a impl ProjectAdapter,
) -> std::result::Result<PreparedSession, &'a str> {
    let Authorized {
        source,
        authority,
        event,
    } = authorized;
    let (attempt, runtime) = chain
        .prepare(
            command,
            bundle,
            record.deployment.as_ref(),
            PrivateState(store),
        )
        .await
        .map_err(|error| match error {
            PreparationFailure::Assertion(message) => message,
            PreparationFailure::Internal => "Preparation refused.",
        })?;
    let transaction = attempt.transaction();
    let id = attempt.record().identity();
    let journal: Private<Json> =
        serde_json::from_slice(attempt.record().journal_bytes()).map_err(|_| STORE)?;
    let dust = transaction.dust_paid().map_err(|_| STORE)?;
    if transaction.event() != event {
        return Err(MISMATCH);
    }
    if event == ContractEvent::Deploy {
        transaction
            .check_deployment_authority(&authority.native()?)
            .map_err(|_| MISMATCH)?;
    }
    if event == ContractEvent::Maintain {
        let expected: onchain_runtime::state::ContractState<crate::Db> =
            serialize::tagged_deserialize(transaction.expected_state()).map_err(|_| MISMATCH)?;
        if expected.maintenance_authority != authority.native()?
            || journal["entrypoint"] != "__noctium_maintenance"
        {
            return Err(MISMATCH);
        }
    }
    if transaction.policy().genesis != record.network.genesis
        || transaction.after_height() < before.height
        || dust > transaction.policy().max_dust
        || transaction.policy().max_dust > 10u128.pow(22)
        || record
            .deployment
            .as_ref()
            .is_some_and(|deployment| deployment.address != transaction.contract_address())
        || matches!(command, Command::Call(operation) if journal["entrypoint"].as_str() != Some(operation))
        || store
            .revision(journal["namespace"].as_str().ok_or(STORE)?)
            .map_err(|_| STORE)?
            != id.base_revision
        || !store.is_absent(&id.attempt_id).await
    {
        return Err(MISMATCH);
    }
    let bound = Anchor {
        height: transaction.after_height(),
        hash: chain
            .finalized_hash(transaction.after_height())
            .map_err(|_| RESET)?,
    };
    check_anchor(chain, before)?;
    check_anchor(chain, &bound)?;
    if !chain.approve(Quote {
        address: transaction.contract_address(),
        source: &source,
        equal_source: record.equal_source(),
        account: ACCOUNT,
        authority: &authority,
        transaction: transaction.transaction_id(),
        dust,
        cap: transaction.policy().max_dust,
    }) {
        return Err("Dispatch refused.");
    }
    check_network(chain, &record.network).await?;
    check_anchor(chain, before)?;
    check_anchor(chain, &bound)?;
    record.check(chain, store).await?;
    let context = Private::new(runtime.recovery_context().map_err(|_| STORE)?);
    let pending = Pending {
        source,
        bundle: bundle.into(),
        authority,
        attempt: id.attempt_id.clone(),
        transaction: transaction.transaction_id().into(),
        address: transaction.contract_address().into(),
        event,
        before: bound,
        context: private_json_bytes(&*context).map_err(|_| STORE)?.to_vec(),
    };
    Ok(PreparedSession {
        pending,
        attempt,
        runtime,
    })
}

fn reserve_session_settlement(
    record: &Record,
    store: &DirectoryJournal,
    attempt: &SubmissionAttempt,
) -> Result<()> {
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
    Ok(())
}

async fn submit_session_attempt<'a>(
    record: &mut Record,
    attempt: &mut SubmissionAttempt,
    runtime: &mut host::Runtime,
    store: &DirectoryJournal,
    chain: &'a impl ProjectAdapter,
) -> std::result::Result<(), &'a str> {
    match attempt.submit_once(runtime, chain, store).await {
        Ok(_) => record.settle(chain, store).await,
        Err(_) => {
            let pending = record.pending.as_ref().ok_or(STORE)?;
            Err(if store.is_absent(&pending.attempt).await {
                "Attempt not stored. Nothing sent."
            } else {
                PENDING
            })
        }
    }
}

async fn finish_session<'a>(
    mut record: Record,
    store: &DirectoryJournal,
    network: &Network,
    chain: &'a impl ProjectAdapter,
) -> std::result::Result<View, &'a str> {
    let head = check_network(chain, network).await?;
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
        record.save(store)?;
    }
    let equal_source = record.equal_source().map(str::to_owned);
    let deployment = record.deployment.ok_or(EMPTY)?;
    let latest = SubmissionAttempt::recover(store, &deployment.last_attempt)
        .await
        .map_err(|_| STORE)?;
    Ok(View {
        latest_transaction: latest.transaction().transaction_id().to_owned(),
        equal_source,
        deployment,
        public_state,
    })
}

async fn checked_record(
    store: &mut DirectoryJournal,
    network: &Network,
    command: &Command,
    chain: &impl ProjectAdapter,
) -> Result<(Record, Anchor, Option<Staged>)> {
    let mut record = read_record(store, network)?;
    if record.network != *network || record.account != ACCOUNT {
        return Err(MISMATCH);
    }
    let before = check_network(chain, network).await?;
    let mut staged = None;
    if matches!(command, Command::Deploy { new: true, .. }) {
        let name = store
            .root
            .file_name()
            .and_then(|n| n.to_str())
            .ok_or(STORE)?
            .to_owned();
        let parent = store.root.parent().ok_or(STORE)?.to_owned();
        check_archivable(store, &record, chain)?;
        staged = Some(Staged::new(store, &parent, &name)?);
        record = fresh(network);
    }
    record.check(chain, store).await?;
    if let Some(terminal) = record.outcomes.iter().find(|t| t.unchanged.is_none()) {
        return Err(terminal.outcome.reason());
    }
    Ok((record, before, staged))
}

pub(crate) async fn preview<T>(
    project: &Path,
    directory: &Path,
    bundle: &str,
    operation: &str,
    chain: &impl ProjectAdapter,
    prepare: impl AsyncFnOnce(&Deployment, PrivateState<'_>) -> T,
) -> Result<T> {
    let (command, network) = request(project, bundle, &["call", operation])?;
    let (_guard, mut store) = open_session_mode(directory, true)?;
    let (record, before, _) = checked_record(&mut store, &network, &command, chain).await?;
    if record.pending.is_some() {
        return Err(PENDING);
    }
    authorize_session_command(project, bundle, &command, &record, &store, chain)?;
    let deployment = record.deployment.as_ref().ok_or(EMPTY)?;
    if before.height < deployment.finalized.height {
        return Err(RESET);
    }
    Ok(prepare(deployment, PrivateState(&store)).await)
}

pub async fn run<'a>(
    project: &Path,
    directory: &Path,
    bundle: &str,
    args: &[&str],
    chain: &'a impl ProjectAdapter,
) -> std::result::Result<View, &'a str> {
    let (command, network) = request(project, bundle, args)?;
    let (_guard, mut store) = open_session(directory)?;
    let name = store
        .root
        .file_name()
        .and_then(|v| v.to_str())
        .ok_or(STORE)?
        .to_owned();
    let parent = store.root.parent().ok_or(STORE)?.to_owned();
    let (mut record, before, mut staged) =
        checked_record(&mut store, &network, &command, chain).await?;
    if record.pending.is_some() {
        if command != Command::Read {
            return Err(PENDING);
        }
        record.settle(chain, &store).await?;
    } else if command != Command::Read {
        let authorized =
            authorize_session_command(project, bundle, &command, &record, &store, chain)?;
        record.note(chain.equal_source(), &store)?;
        let event = authorized.event;
        let mut prepared = prepare_session_attempt(
            &command, bundle, authorized, &before, &record, &store, chain,
        )
        .await?;
        record.pending = Some(prepared.pending);
        reserve_session_settlement(&record, &store, &prepared.attempt)?;
        if matches!(event, ContractEvent::Deploy | ContractEvent::Maintain) {
            chain.retain(&store.root)?;
        }
        store.checkpoint = Some(record.clone());
        if let Some(staged) = staged.take() {
            prepared
                .attempt
                .persist_for_submission(&store)
                .await
                .map_err(|_| STORE)?;
            staged.publish(&mut store, &parent, &name)?;
        }
        submit_session_attempt(
            &mut record,
            &mut prepared.attempt,
            &mut prepared.runtime,
            &store,
            chain,
        )
        .await?;
    }
    if command == Command::Read {
        record.note(chain.equal_source(), &store)?;
    }
    finish_session(record, &store, &network, chain).await
}

pub async fn audit_record(directory: &Path) -> Result<Json> {
    let (_guard, store) = open_session(directory)?;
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
