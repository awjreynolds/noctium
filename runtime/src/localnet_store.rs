//! Development-host filesystem journal and private-state CAS. The directory is a trusted
//! host capability. Hashes detect corruption and correlate records, not malicious disk edits.
use crate::{
    client::{
        CasReceipt, HostFailure, JournalIdentity, JournalStore, RecoveryRecord,
        StoreAcknowledgement, StoredRecord,
    },
    host::private_json::{Private, Wipe, private_json_bytes},
    lifecycle::Phase,
};
use serde::{Deserialize, Serialize};
use serde_json::Value as Json;
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs::{self, File, OpenOptions},
    io::{Read, Write},
    path::{Path, PathBuf},
    time::{Duration, Instant},
};
use zeroize::Zeroizing;

use super::project_config::{Authority, Network};
use crate::client::ContractEvent;
use zeroize::Zeroize;

#[path = "localnet_store/file_lock.rs"]
mod file_lock;
pub(super) use file_lock::FileLock;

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
pub(super) struct Terminal {
    pub(super) attempt: String,
    pub(super) transaction: String,
    pub(super) outcome: Outcome,
    #[serde(deserialize_with = "Deserialize::deserialize")]
    pub(super) unchanged: Option<Anchor>,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Pending {
    pub(super) source: String,
    pub(super) bundle: String,
    pub(super) authority: Authority,
    pub(super) attempt: String,
    pub(super) transaction: String,
    pub(super) address: String,
    pub(super) event: ContractEvent,
    pub(super) before: Anchor,
    pub(super) context: Vec<u8>,
}
#[derive(Clone, Copy, Serialize, Deserialize)]
pub(super) enum Outcome {
    Partial,
    Conflict,
    FailedInPart,
    Merged,
    Superseded,
}
impl Outcome {
    pub(super) fn reason(self) -> &'static str {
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
    pub(super) network: Network,
    pub(super) outcomes: Vec<Terminal>,
    pub(super) account: String,
    #[serde(deserialize_with = "Deserialize::deserialize")]
    pub(super) deployment: Option<Deployment>,
    #[serde(deserialize_with = "Deserialize::deserialize")]
    pub(super) pending: Option<Pending>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) equal_source: Option<EqualSource>,
}

#[derive(Clone, Serialize, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub(super) struct EqualSource {
    pub(super) bundle: String,
    pub(super) source: String,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Checked {
    pub(super) record: Record,
    digest: String,
}

impl Checked {
    pub(super) fn new(record: Record) -> std::result::Result<Self, HostFailure> {
        let digest = hash(&private_json_bytes(&record).map_err(|_| HostFailure)?);
        Ok(Self { record, digest })
    }
    fn verify(&self) -> std::result::Result<(), HostFailure> {
        if self.digest != hash(&private_json_bytes(&self.record).map_err(|_| HostFailure)?) {
            return Err(HostFailure);
        }
        Ok(())
    }
}

#[cfg(all(test, unix))]
thread_local! {
    pub(crate) static FAIL_PHASE: std::cell::Cell<Option<Phase>> = const { std::cell::Cell::new(None) };
    pub(crate) static BYTE_LIMIT: std::cell::Cell<usize> = const { std::cell::Cell::new(MAX_FILE) };
    pub(crate) static KILL_AFTER: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(all(test, unix))]
fn after_write() {
    KILL_AFTER.with(|count| {
        if count.get() == 1 {
            unsafe { libc::raise(libc::SIGKILL) };
        }
        count.set(count.get().saturating_sub(1));
    });
}

pub(super) const MAX_ATTEMPTS: usize = 256;
const MAX_FILE: usize = 128 * 1024 * 1024;

pub(super) fn byte_limit() -> usize {
    #[cfg(all(test, unix))]
    return BYTE_LIMIT.get();
    #[cfg(not(all(test, unix)))]
    MAX_FILE
}
/// Names of uncommitted state files. A name never depends on the process, so a restarted host
/// that receives an old process number cannot collide with a file it left behind.
const TEMPORARY_PREFIX: &str = "write-";
fn temporary_write(name: &str) -> bool {
    let Some(suffix) = name.strip_prefix(TEMPORARY_PREFIX) else {
        return false;
    };
    if let Some((pid, sequence)) = suffix.split_once('-') {
        return pid
            .parse::<u32>()
            .is_ok_and(|n| n != 0 && n.to_string() == pid)
            && sequence
                .parse::<u64>()
                .is_ok_and(|n| n.to_string() == sequence);
    }
    suffix.len() == 32
        && suffix
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

pub(super) fn hash(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}
#[derive(Serialize, Deserialize)]
pub(super) struct StoredAttempt {
    revision: u64,
    body: String,
    digest: String,
    bytes: Vec<u8>,
    phase: String,
}
#[derive(Default, Serialize, Deserialize)]
pub(super) struct Namespace {
    pub(super) revision: u64,
    values: BTreeMap<String, Json>,
}
impl Drop for Namespace {
    fn drop(&mut self) {
        self.values.wipe();
    }
}
#[derive(Serialize, Deserialize)]
pub(super) struct State {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) project: Option<Checked>,
    version: u32,
    pub(super) attempts: BTreeMap<String, StoredAttempt>,
    pub(super) namespaces: BTreeMap<String, Namespace>,
    pub(super) receipts: BTreeMap<String, CasReceipt>,
}
impl Default for State {
    fn default() -> Self {
        Self {
            project: None,
            version: 1,
            attempts: BTreeMap::new(),
            namespaces: BTreeMap::new(),
            receipts: BTreeMap::new(),
        }
    }
}
impl Drop for StoredAttempt {
    fn drop(&mut self) {
        use zeroize::Zeroize;
        self.bytes.zeroize();
    }
}

#[cfg(unix)]
pub(super) fn sync_directory(path: &Path) -> Result<(), HostFailure> {
    use std::os::unix::fs::OpenOptionsExt;
    let directory = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK | libc::O_DIRECTORY)
        .open(path)
        .map_err(|_| HostFailure)?;
    if !directory.metadata().map_err(|_| HostFailure)?.is_dir() {
        return Err(HostFailure);
    }
    directory.sync_all().map_err(|_| HostFailure)
}
#[cfg(not(unix))]
pub(super) fn sync_directory(_: &Path) -> Result<(), HostFailure> {
    Err(HostFailure)
}

#[cfg(unix)]
pub(super) fn provision_directory(path: &Path) -> Result<(), HostFailure> {
    use std::os::unix::fs::DirBuilderExt;
    match fs::symlink_metadata(path) {
        Ok(metadata) => {
            if !metadata.is_dir() {
                return Err(HostFailure);
            }
            return Ok(());
        }
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(_) => return Err(HostFailure),
    }
    let parent = path.parent().ok_or(HostFailure)?;
    provision_directory(parent)?;
    match fs::DirBuilder::new().mode(0o700).create(path) {
        Ok(()) => {}
        Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {
            if !fs::symlink_metadata(path)
                .map_err(|_| HostFailure)?
                .is_dir()
            {
                return Err(HostFailure);
            }
        }
        Err(_) => return Err(HostFailure),
    }
    // Persist the new directory and its link before any record acknowledgement.
    sync_directory(path)?;
    sync_directory(parent)
}

pub struct DirectoryJournal {
    pub(super) project_writer: Option<FileLock>,
    pub(super) checkpoint: Option<Record>,
    pub(super) root: PathBuf,
    timeout: Duration,
}
impl DirectoryJournal {
    pub fn new(root: &Path, timeout: Duration) -> Result<Self, HostFailure> {
        if timeout.is_zero() || timeout > Duration::from_secs(10) {
            return Err(HostFailure);
        }
        #[cfg(unix)]
        {
            if !root.is_absolute() {
                return Err(HostFailure);
            }
            provision_directory(root)?;
            use std::os::unix::fs::PermissionsExt;
            let metadata = fs::symlink_metadata(root).map_err(|_| HostFailure)?;
            if !metadata.is_dir() || metadata.permissions().mode() & 0o077 != 0 {
                return Err(HostFailure);
            }
            sync_directory(root)?;
            sync_directory(root.parent().ok_or(HostFailure)?)?;
        }
        #[cfg(not(unix))]
        {
            return Err(HostFailure);
        }
        Ok(Self {
            project_writer: None,
            checkpoint: None,
            root: fs::canonicalize(root).map_err(|_| HostFailure)?,
            timeout,
        })
    }
    pub(super) fn open_private(path: &Path, exclusive: bool) -> Result<File, HostFailure> {
        let mut options = OpenOptions::new();
        options.read(true).write(true);
        if exclusive {
            options.create_new(true);
        } else {
            options.create(true).truncate(false);
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            // Reject links atomically, and never block opening a FIFO or device.
            options
                .mode(0o600)
                .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
        }
        let file = options.open(path).map_err(|_| HostFailure)?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let metadata = file.metadata().map_err(|_| HostFailure)?;
            if !metadata.is_file() || metadata.permissions().mode() & 0o077 != 0 {
                return Err(HostFailure);
            }
        }
        Ok(file)
    }
    /// Remove private bytes that a stopped process left in an uncommitted file. Call this only
    /// while holding the lock, because then no other writer can own such a file.
    fn remove_stale_writes(&self) -> Result<(), HostFailure> {
        for entry in fs::read_dir(&self.root).map_err(|_| HostFailure)? {
            let entry = entry.map_err(|_| HostFailure)?;
            let stale = entry.file_name().to_str().is_some_and(temporary_write);
            if stale && entry.file_type().map_err(|_| HostFailure)?.is_file() {
                fs::remove_file(entry.path()).map_err(|_| HostFailure)?;
            }
        }
        Ok(())
    }
    pub(super) fn with_state<T>(
        &self,
        write: bool,
        action: impl FnOnce(&mut State) -> Result<T, HostFailure>,
    ) -> Result<T, HostFailure> {
        let lock = FileLock::exclusive(
            Self::open_private(&self.root.join("lock"), false)?,
            Instant::now() + self.timeout,
        )?;
        if write
            && self.project_writer.is_none()
            && self
                .root
                .join("project.lock")
                .try_exists()
                .map_err(|_| HostFailure)?
        {
            FileLock::shared(Self::open_private(&self.root.join("project.lock"), false)?)?;
        }
        let path = self.root.join("state.json");
        let exists = match fs::symlink_metadata(&path) {
            Ok(_) => true,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => false,
            Err(_) => return Err(HostFailure),
        };
        let mut state = if exists {
            let file = Self::open_private(&path, false)?;
            let length = file.metadata().map_err(|_| HostFailure)?.len();
            let length = usize::try_from(length).map_err(|_| HostFailure)?;
            if length > MAX_FILE {
                return Err(HostFailure);
            }
            // Reserve the complete size, so that growth leaves no private copy behind.
            let mut bytes = Zeroizing::new(Vec::with_capacity(length));
            file.take(MAX_FILE as u64 + 1)
                .read_to_end(&mut bytes)
                .map_err(|_| HostFailure)?;
            if bytes.len() > MAX_FILE {
                return Err(HostFailure);
            }
            serde_json::from_slice::<State>(&bytes).map_err(|_| HostFailure)?
        } else {
            State::default()
        };
        if state.version != 1 {
            return Err(HostFailure);
        }
        if let Some(project) = &state.project {
            project.verify()?;
            if write && self.project_writer.is_none() {
                return Err(HostFailure);
            }
        }
        let result = action(&mut state)?;
        if write {
            let bytes = private_json_bytes(&state).map_err(|_| HostFailure)?;
            if bytes.len() > byte_limit() {
                return Err(HostFailure);
            }
            self.remove_stale_writes()?;
            let suffix = rand::random::<u128>();
            let temporary = self.root.join(format!("{TEMPORARY_PREFIX}{suffix:032x}"));
            let mut file = Self::open_private(&temporary, true)?;
            let written = (|| {
                file.write_all(&bytes).map_err(|_| HostFailure)?;
                file.sync_all().map_err(|_| HostFailure)?;
                fs::rename(&temporary, &path).map_err(|_| HostFailure)?;
                sync_directory(&self.root)
            })();
            if written.is_err() {
                let _ = fs::remove_file(&temporary);
            }
            written?;
            #[cfg(all(test, unix))]
            after_write();
        }
        drop(lock);
        Ok(result)
    }
    pub fn revision(&self, namespace: &str) -> Result<String, HostFailure> {
        self.with_state(false, |state| {
            Ok(format!(
                "r{}",
                state.namespaces.get(namespace).map_or(0, |ns| ns.revision)
            ))
        })
    }
    pub fn private_value(&self, namespace: &str, key: &str) -> Result<Option<Json>, HostFailure> {
        self.with_state(false, |state| {
            Ok(state
                .namespaces
                .get(namespace)
                .and_then(|ns| ns.values.get(key))
                .cloned())
        })
    }
}
fn phase_name(phase: Phase) -> String {
    format!("{phase:?}")
}
fn valid_step(old: &str, new: Phase) -> bool {
    match old {
        "Prepared" => matches!(new, Phase::Prepared | Phase::Submitted | Phase::Cancelled),
        "Submitted" | "Uncertain" => matches!(
            new,
            Phase::Submitted
                | Phase::Uncertain
                | Phase::AwaitingCas
                | Phase::PartiallyAccepted
                | Phase::Rejected
        ),
        "AwaitingCas" => matches!(
            new,
            Phase::AwaitingCas | Phase::Committed | Phase::Conflicted
        ),
        "Committed" => new == Phase::Committed,
        "Conflicted" => new == Phase::Conflicted,
        "PartiallyAccepted" => new == Phase::PartiallyAccepted,
        "Cancelled" => new == Phase::Cancelled,
        "Rejected" => new == Phase::Rejected,
        _ => false,
    }
}
impl JournalStore for DirectoryJournal {
    async fn load(&self, attempt_id: &str) -> Result<StoredRecord, HostFailure> {
        self.with_state(false, |state| {
            let record = state.attempts.get(attempt_id).ok_or(HostFailure)?;
            if hash(&record.bytes) != record.digest {
                return Err(HostFailure);
            }
            Ok(StoredRecord {
                private_bytes: Zeroizing::new(record.bytes.clone()),
                revision: record.revision,
            })
        })
    }
    async fn is_absent(&self, attempt_id: &str) -> bool {
        self.with_state(false, |state| Ok(!state.attempts.contains_key(attempt_id)))
            .unwrap_or(false)
    }
    async fn persist(
        &self,
        record: &RecoveryRecord,
        expected_revision: Option<u64>,
    ) -> Result<StoreAcknowledgement, HostFailure> {
        #[cfg(all(test, unix))]
        if FAIL_PHASE.get() == Some(record.phase()) {
            FAIL_PHASE.set(None);
            return Err(HostFailure);
        }
        let bytes = record.private_bytes().map_err(|_| HostFailure)?;
        let digest = hash(&bytes);
        let body = record.immutable_digest().map_err(|_| HostFailure)?;
        let id = record.identity();
        self.with_state(true, |state| {
            let previous = state.attempts.get(&id.attempt_id);
            if previous.is_none()
                && let Some(checkpoint) = &self.checkpoint
            {
                state.project = Some(Checked::new(checkpoint.clone())?);
            }
            let revision = if let Some(old) = previous {
                if old.revision == 0
                    || old.body != body
                    || !valid_step(&old.phase, record.phase())
                    || (old.phase == "PartiallyAccepted" && old.digest != digest)
                {
                    return Err(HostFailure);
                }
                // A lost first acknowledgement retries with no revision. Zero is never a token.
                let predecessor = (old.revision > 1).then(|| old.revision - 1);
                // The pre-broadcast Submitted write grants one writer permission to dispatch.
                let predecessor_retry =
                    expected_revision == predecessor && record.phase() != Phase::Submitted;
                if old.digest == digest
                    && (expected_revision == Some(old.revision) || predecessor_retry)
                {
                    old.revision
                } else {
                    if expected_revision != Some(old.revision) {
                        return Err(HostFailure);
                    }
                    old.revision.checked_add(1).ok_or(HostFailure)?
                }
            } else {
                if expected_revision.is_some()
                    || state.attempts.len() >= MAX_ATTEMPTS
                    || !matches!(record.phase(), Phase::Prepared | Phase::Cancelled)
                {
                    return Err(HostFailure);
                }
                1
            };
            if matches!(record.phase(), Phase::Committed | Phase::Conflicted) {
                let known = state.receipts.get(&id.attempt_id).ok_or(HostFailure)?;
                let claimed = record.cas_receipt().ok_or(HostFailure)?;
                if known.identity != *id
                    || known.identity != claimed.identity
                    || known.revision != claimed.revision
                    || known.committed != claimed.committed
                    || known.committed != (record.phase() == Phase::Committed)
                {
                    return Err(HostFailure);
                }
            }
            state.attempts.insert(
                id.attempt_id.clone(),
                StoredAttempt {
                    revision,
                    body,
                    digest: digest.clone(),
                    bytes: bytes.to_vec(),
                    phase: phase_name(record.phase()),
                },
            );
            Ok(StoreAcknowledgement {
                identity: id.clone(),
                record_sha256: digest,
                revision,
            })
        })
    }
    async fn compare_exchange(&self, record: &RecoveryRecord) -> Result<CasReceipt, HostFailure> {
        let id = record.identity();
        let digest = hash(&record.private_bytes().map_err(|_| HostFailure)?);
        self.with_state(true, |state| {
            if let Some(receipt) = state.receipts.get(&id.attempt_id) {
                if receipt.identity != *id {
                    return Err(HostFailure);
                }
                return Ok(receipt.clone());
            }
            let stored = state.attempts.get(&id.attempt_id).ok_or(HostFailure)?;
            if stored.digest != digest || record.phase() != Phase::AwaitingCas {
                return Err(HostFailure);
            }
            let journal: Private<Json> =
                serde_json::from_slice(record.journal_bytes()).map_err(|_| HostFailure)?;
            let namespace = journal["namespace"].as_str().ok_or(HostFailure)?;
            let private = state.namespaces.entry(namespace.into()).or_default();
            let committed = id.base_revision == format!("r{}", private.revision);
            if committed {
                for (key, value) in journal["writes"].as_object().ok_or(HostFailure)? {
                    let replaced = private.values.insert(key.clone(), value.clone());
                    drop(replaced.map(Private::new));
                }
                private.revision = private.revision.checked_add(1).ok_or(HostFailure)?;
            }
            let receipt = CasReceipt {
                identity: JournalIdentity {
                    attempt_id: id.attempt_id.clone(),
                    transaction_id: id.transaction_id.clone(),
                    base_revision: id.base_revision.clone(),
                    journal_digest: id.journal_digest.clone(),
                },
                revision: format!("r{}", private.revision),
                committed,
            };
            state
                .receipts
                .insert(id.attempt_id.clone(), receipt.clone());
            Ok(receipt)
        })
    }
}
