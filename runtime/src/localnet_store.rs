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
fn provision_directory(path: &Path) -> Result<(), HostFailure> {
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
    pub(super) project_writer: Option<File>,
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
    pub(super) fn open_private(&self, path: &Path, exclusive: bool) -> Result<File, HostFailure> {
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
            let stale = entry
                .file_name()
                .to_str()
                .is_some_and(|name| name.starts_with(TEMPORARY_PREFIX));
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
        let lock = self.open_private(&self.root.join("lock"), false)?;
        let deadline = Instant::now() + self.timeout;
        while lock.try_lock().is_err() {
            if Instant::now() >= deadline {
                return Err(HostFailure);
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        if write
            && self.project_writer.is_none()
            && self
                .root
                .join("project.lock")
                .try_exists()
                .map_err(|_| HostFailure)?
        {
            let guard = self.open_private(&self.root.join("project.lock"), false)?;
            guard.try_lock_shared().map_err(|_| HostFailure)?;
        }
        let path = self.root.join("state.json");
        let exists = match fs::symlink_metadata(&path) {
            Ok(_) => true,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => false,
            Err(_) => return Err(HostFailure),
        };
        let mut state = if exists {
            let file = self.open_private(&path, false)?;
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
            let mut file = self.open_private(&temporary, true)?;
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

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use crate::client::{BoundTransaction, SubmissionAttempt, tests::prepared_driver_fixture};
    use crate::host;
    use futures::executor::block_on;
    use std::{
        ffi::CString,
        os::unix::{
            ffi::OsStrExt,
            fs::{PermissionsExt, symlink},
        },
    };
    fn temporary() -> PathBuf {
        std::env::temp_dir().join(format!(
            "noctium-journal-files-{}-{}",
            std::process::id(),
            rand::random::<u64>()
        ))
    }

    struct TemporaryJournal(PathBuf);
    impl TemporaryJournal {
        fn open(&self) -> DirectoryJournal {
            DirectoryJournal::new(&self.0, Duration::from_secs(1)).unwrap()
        }
    }
    impl Drop for TemporaryJournal {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    const KEY: &str = "claims/used";

    async fn accepted_write(
        store: &DirectoryJournal,
        transaction: BoundTransaction,
        attempt: char,
        namespace: &str,
        base_revision: &str,
        value: &str,
    ) -> JournalIdentity {
        let attempt_id = attempt.to_string().repeat(64);
        let context = serde_json::from_value(serde_json::json!({
            "protocolVersion": 1,
            "attemptId": attempt_id,
            "namespace": namespace,
            "baseRevision": base_revision,
            "capabilities": [{
                "id": "store", "namespace": namespace, "keyPrefix": "claims/",
                "operations": [host::STAGE, host::CAS]
            }],
            "operations": [],
            "providers": [],
            "commitCapability": "store"
        }))
        .unwrap();
        let mut runtime = host::Runtime::new(
            context,
            &BTreeMap::new(),
            transaction.contract_address().into(),
            "claim".into(),
        )
        .unwrap();
        runtime
            .stage(host::Stage {
                abi_version: 1,
                operation: host::STAGE.into(),
                capability: "store".into(),
                key: KEY.into(),
                ty: "Native".into(),
                value: serde_json::json!(value),
            })
            .unwrap();
        runtime.execution_finished(true).unwrap();
        let prepared = SubmissionAttempt::new(transaction, &attempt_id, &mut runtime).unwrap();
        let mut revision = store
            .persist(prepared.record(), None)
            .await
            .unwrap()
            .revision;
        // Supply the store's normal durable phases directly. These tests exercise local
        // CAS and receipt retention with host-bound journals and fixture acceptance.
        let mut encoded = serde_json::to_value(prepared.record()).unwrap();
        for phase in ["Submitted", "Accepted"] {
            encoded["phase"] = serde_json::json!(phase);
            let record = serde_json::from_value(encoded.clone()).unwrap();
            revision = store
                .persist(&record, Some(revision))
                .await
                .unwrap()
                .revision;
        }
        prepared.record().identity().clone()
    }

    async fn exchange_saved(store: &DirectoryJournal, identity: &JournalIdentity) -> CasReceipt {
        let stored = store.load(&identity.attempt_id).await.unwrap();
        let record: RecoveryRecord = serde_json::from_slice(&stored.private_bytes).unwrap();
        assert!(record.identity() == identity);
        assert_eq!(record.phase(), Phase::AwaitingCas);
        store.compare_exchange(&record).await.unwrap()
    }

    fn check_receipt(receipt: &CasReceipt, identity: &JournalIdentity, committed: bool) {
        assert!(receipt.identity == *identity);
        assert_eq!(receipt.committed, committed);
        assert_eq!(receipt.revision, "r1");
    }

    fn check_value(store: &DirectoryJournal, namespace: &str, revision: &str, value: &str) {
        assert_eq!(store.revision(namespace).unwrap(), revision);
        assert_eq!(
            store.private_value(namespace, KEY).unwrap(),
            Some(serde_json::json!({"type": "Native", "value": value}))
        );
    }

    async fn accepted_pair(
        store: &DirectoryJournal,
    ) -> (BoundTransaction, JournalIdentity, JournalIdentity) {
        let transaction = prepared_driver_fixture().0.transaction();
        let caller = accepted_write(store, transaction.clone(), 'a', "caller", "r0", "11").await;
        let callee = accepted_write(store, transaction.clone(), 'b', "callee", "r0", "12").await;
        assert_eq!(caller.transaction_id, callee.transaction_id);
        assert_ne!(caller.attempt_id, callee.attempt_id);
        assert_ne!(caller.journal_digest, callee.journal_digest);
        (transaction, caller, callee)
    }

    #[test]
    fn a_reused_process_id_and_stale_private_files_do_not_block_the_journal() {
        let directory = TemporaryJournal(temporary());
        let store = directory.open();
        for sequence in 0..4_096 {
            let name = format!("write-{}-{sequence}", std::process::id());
            fs::write(directory.0.join(name), b"private").unwrap();
        }
        fs::create_dir(directory.0.join("write-directory")).unwrap();
        fs::write(directory.0.join("notes"), b"keep").unwrap();
        let (attempt, _) = prepared_driver_fixture();
        let saved = block_on(store.persist(attempt.record(), None));
        assert_eq!(saved.map(|ack| ack.revision).ok(), Some(1));
        let mut names: Vec<_> = fs::read_dir(&directory.0)
            .unwrap()
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .collect();
        names.sort();
        assert_eq!(names, ["lock", "notes", "state.json", "write-directory"]);
    }

    #[test]
    fn recovery_tells_an_absent_record_from_an_unreadable_journal() {
        let directory = TemporaryJournal(temporary());
        let store = directory.open();
        let recover = |id: &str| {
            block_on(SubmissionAttempt::recover(&store, id))
                .err()
                .map(|error| error.to_string())
        };
        let id = "a".repeat(64);
        assert_eq!(recover(&id).as_deref(), Some("noctium_client_NoRecord"));
        let (attempt, _) = prepared_driver_fixture();
        block_on(store.persist(attempt.record(), None)).unwrap();
        assert_eq!(recover(&id), None);
        assert_eq!(
            recover(&"b".repeat(64)).as_deref(),
            Some("noctium_client_NoRecord")
        );
        fs::write(directory.0.join("state.json"), b"{").unwrap();
        assert_eq!(recover(&id).as_deref(), Some("noctium_client_Persistence"));
    }

    #[test]
    fn same_transaction_namespaces_recover_independent_commits() {
        let directory = TemporaryJournal(temporary());
        block_on(async {
            let store = directory.open();
            let (_, caller, callee) = accepted_pair(&store).await;
            // Lose the first response after the store has applied the batch.
            drop(exchange_saved(&store, &caller).await);
            drop(store);

            let store = directory.open();
            check_value(&store, "caller", "r1", "11");
            assert_eq!(store.revision("callee").unwrap(), "r0");
            assert!(store.private_value("callee", KEY).unwrap().is_none());
            check_receipt(&exchange_saved(&store, &caller).await, &caller, true);
            check_receipt(&exchange_saved(&store, &callee).await, &callee, true);
            drop(store);

            let store = directory.open();
            check_receipt(&exchange_saved(&store, &callee).await, &callee, true);
            check_receipt(&exchange_saved(&store, &caller).await, &caller, true);
            check_value(&store, "caller", "r1", "11");
            check_value(&store, "callee", "r1", "12");
        });
    }

    #[test]
    fn same_transaction_namespaces_recover_mixed_outcomes() {
        let directory = TemporaryJournal(temporary());
        block_on(async {
            let store = directory.open();
            let (transaction, caller, callee) = accepted_pair(&store).await;
            drop(exchange_saved(&store, &caller).await);
            drop(store);

            let store = directory.open();
            check_value(&store, "caller", "r1", "11");
            let competing =
                accepted_write(&store, transaction.clone(), 'c', "callee", "r0", "13").await;
            check_receipt(&exchange_saved(&store, &competing).await, &competing, true);
            check_receipt(&exchange_saved(&store, &caller).await, &caller, true);
            check_receipt(&exchange_saved(&store, &callee).await, &callee, false);
            check_value(&store, "callee", "r1", "13");

            let later = accepted_write(&store, transaction, 'd', "callee", "r1", "14").await;
            let later_receipt = exchange_saved(&store, &later).await;
            assert!(later_receipt.identity == later && later_receipt.committed);
            assert_eq!(later_receipt.revision, "r2");
            drop(store);

            let store = directory.open();
            check_receipt(&exchange_saved(&store, &callee).await, &callee, false);
            check_receipt(&exchange_saved(&store, &caller).await, &caller, true);
            check_value(&store, "caller", "r1", "11");
            check_value(&store, "callee", "r2", "14");
        });
    }

    fn fifo(path: &Path) {
        let path = CString::new(path.as_os_str().as_bytes()).unwrap();
        assert_eq!(unsafe { libc::mkfifo(path.as_ptr(), 0o600) }, 0);
    }
    #[test]
    fn links_fifos_and_nonregular_files_reject_without_blocking_or_external_creation() {
        let base = temporary();
        let store = DirectoryJournal::new(&base, Duration::from_millis(50)).unwrap();
        let external = base.with_extension("outside");
        for name in ["lock", "state.json"] {
            let path = base.join(name);
            symlink(&external, &path).unwrap();
            let start = Instant::now();
            assert!(store.revision("test").is_err());
            assert!(start.elapsed() < Duration::from_secs(1));
            assert!(!external.exists());
            fs::remove_file(&path).unwrap();
            fifo(&path);
            let start = Instant::now();
            assert!(store.revision("test").is_err());
            assert!(start.elapsed() < Duration::from_secs(1));
            fs::remove_file(&path).unwrap();
            fs::create_dir(&path).unwrap();
            assert!(store.revision("test").is_err());
            fs::remove_dir(&path).unwrap();
        }
        let root_link = base.with_extension("link");
        symlink(&external, &root_link).unwrap();
        assert!(DirectoryJournal::new(&root_link, Duration::from_millis(50)).is_err());
        fs::remove_file(&root_link).unwrap();
        symlink(&base, &root_link).unwrap();
        assert!(DirectoryJournal::new(&root_link, Duration::from_millis(50)).is_err());
        fs::remove_file(&root_link).unwrap();
        let root_fifo = base.with_extension("fifo");
        fifo(&root_fifo);
        assert!(DirectoryJournal::new(&root_fifo, Duration::from_millis(50)).is_err());
        fs::remove_file(root_fifo).unwrap();
        fs::remove_dir_all(base).unwrap();
    }
    #[test]
    fn fresh_nested_directories_are_private_and_synced_before_use() {
        let base = temporary();
        let root = base.join("first").join("journal");
        let store = DirectoryJournal::new(&root, Duration::from_millis(50)).unwrap();
        for path in [&base, &base.join("first"), &root] {
            assert_eq!(
                fs::metadata(path).unwrap().permissions().mode() & 0o777,
                0o700
            );
            sync_directory(path).unwrap();
        }
        assert_eq!(store.revision("test").unwrap(), "r0");
        // Provisioning never treats an existing link as a newly created directory.
        let link = base.join("linked-parent");
        symlink(base.join("first"), &link).unwrap();
        assert!(DirectoryJournal::new(&link.join("absent"), Duration::from_millis(50)).is_err());
        fs::remove_dir_all(base).unwrap();
    }
}
