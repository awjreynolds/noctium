use super::*;
use std::{
    fs::{self, File, OpenOptions},
    io::{ErrorKind, Write},
    path::{Path, PathBuf},
};

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Record {
    bound: BoundData,
    finalized_hash: String,
    calls: [(String, String); 2],
}

impl Record {
    fn reference(&self) -> Result<PublicTransactionReference> {
        let data = &self.bound;
        let [(caller, first), (callee, second)] = &self.calls;
        let reference = PublicTransactionReference::from_composed_calls(
            data.policy.clone(),
            &data.transaction,
            data.after_height,
            [
                (
                    &hex::decode(caller).map_err(|_| Error::Identity)?,
                    first.as_bytes(),
                    &data.expected_state,
                ),
                (
                    &hex::decode(callee).map_err(|_| Error::Identity)?,
                    second.as_bytes(),
                    data.secondary_states.get(callee).ok_or(Error::Identity)?,
                ),
            ],
        )?;
        require(
            canonical_hash(&self.finalized_hash)
                && reference.transaction_id() == data.transaction_id
                && reference.data.intent_id == data.intent_id,
            Error::Identity,
        )?;
        Ok(reference)
    }
}

pub struct PublicPairStore {
    records: PathBuf,
    trusted: PathBuf,
}

fn create(directory: &Path, name: &str, bytes: &[u8]) -> Result<()> {
    let mut options = OpenOptions::new();
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    let mut file = options
        .write(true)
        .create_new(true)
        .open(directory.join(name))
        .map_err(|e| {
            if e.kind() == ErrorKind::AlreadyExists {
                Error::StorageConflict
            } else {
                Error::Persistence
            }
        })?;
    file.write_all(bytes)
        .and_then(|()| file.sync_all())
        .and_then(|()| File::open(directory)?.sync_all())
        .map_err(|_| Error::Persistence)
}

impl PublicPairStore {
    pub fn new(records: &Path, trusted: &Path) -> Result<Self> {
        let records = records.canonicalize().map_err(|_| Error::Persistence)?;
        let trusted = trusted.canonicalize().map_err(|_| Error::Persistence)?;
        require(
            records.is_dir() && trusted.is_dir() && !trusted.starts_with(&records),
            Error::Persistence,
        )?;
        Ok(Self { records, trusted })
    }

    pub(super) fn persist(&self, tx: &BoundTransaction, hosts: [&host::Runtime; 2]) -> Result<()> {
        let native = tagged_deserialize(tx.bytes()).map_err(|_| Error::InvalidTransaction)?;
        let calls = super::attempt::composed_subjects(&tx.data, &native)?;
        for (runtime, (address, method)) in hosts.into_iter().zip(&calls) {
            require(runtime.has_target(address, method), Error::Identity)?;
            require(runtime.prepared_without_writes(), Error::State)?;
        }
        let record = Record {
            bound: tx.data.clone(),
            finalized_hash: tx.finalized_hash.clone().ok_or(Error::State)?,
            calls,
        };
        record.reference()?;
        let bytes = serde_json::to_vec(&record).map_err(|_| Error::Persistence)?;
        create(&self.records, tx.transaction_id(), &bytes)?;
        create(&self.trusted, tx.transaction_id(), hash(&bytes).as_bytes())
    }

    pub(super) fn mark(&self, id: &str) -> Result<()> {
        create(&self.trusted, &format!("{id}.dispatched"), id.as_bytes())
    }

    pub async fn submit_once(
        &self,
        chain: &impl ChainAdapter,
        tx: BoundTransaction,
        hosts: [host::Runtime; 2],
    ) -> Result<Submission> {
        chain
            .snapshot()
            .await
            .map_err(|_| Error::Network)?
            .validate(&tx.data.policy)?;
        self.persist(&tx, hosts.each_ref())?;
        self.mark(tx.transaction_id())?;
        Ok(chain.submit(&tx).await.unwrap_or(Submission::Uncertain))
    }

    pub async fn observe(
        &self,
        chain: &impl ChainAdapter,
        id: &str,
    ) -> Result<Option<FinalizedReceipt>> {
        require(canonical_hash(id), Error::Identity)?;
        let digest = fs::read(self.trusted.join(id)).map_err(|e| {
            if e.kind() == ErrorKind::NotFound {
                Error::NoRecord
            } else {
                Error::Persistence
            }
        })?;
        let bytes = fs::read(self.records.join(id)).map_err(|_| Error::Persistence)?;
        require(hash(&bytes).as_bytes() == digest, Error::Identity)?;
        let record: Record = serde_json::from_slice(&bytes).map_err(|_| Error::Identity)?;
        let reference = record.reference()?;
        require(reference.transaction_id() == id, Error::Identity)?;
        match chain
            .observe(&reference.bound_view())
            .await
            .map_err(|_| Error::Network)?
        {
            Observation::Pending => Ok(None),
            Observation::Finalized(receipt) => {
                reference.check_receipt(&receipt)?;
                Ok(Some(receipt))
            }
            Observation::Rejected => Err(Error::Rejected),
            Observation::ReportedExpired => Err(Error::ReportedExpired),
            Observation::Partial(_) => Err(Error::Receipt),
            Observation::Superseded => Err(Error::StateSuperseded),
            Observation::FailedInPart => Err(Error::FailedInPart),
            Observation::Merged => Err(Error::IncludedElsewhere),
        }
    }
}
