//! Opt-in host adapter. Every endpoint, network policy, deadline and wallet seed is explicit.
#[path = "localnet_store.rs"]
pub mod journal;
#[cfg(test)]
mod observation_tests;
mod shielded_call;
#[cfg(test)]
pub(crate) mod stub_node;
#[cfg(test)]
mod tests;
use crate::{
    Db,
    client::{
        Absence, BLOCK_TIME_ERROR, BoundTransaction, ChainIdentity, CheckpointEvidence,
        FinalizedReceipt, Inclusion, NetworkPolicy, Observation, ObservationReport,
        OutcomeEvidence, PartialReceipt, ReceiptCheckReason, Snapshot,
    },
};
use base_crypto::{
    cost_model::{FixedPoint, SyntheticCost},
    hash::HashOutput,
    time::Timestamp,
};
use coin_structure::contract::ContractAddress;
use frame_metadata::{RuntimeMetadata, RuntimeMetadataPrefixed, v16::RuntimeMetadataV16};
#[cfg(test)]
use ledger::events::EventDetails;
use ledger::{
    dust::{DustLocalState, DustSecretKey},
    semantics::{TransactionContext, TransactionResult},
    structure::{LedgerState, SystemTransaction},
    verify::WellFormedStrictness,
};
use onchain_runtime::context::BlockContext;
use parity_scale_codec::{Compact, Decode, Encode};
use reqwest::blocking::Client;
use scale_info::{PortableRegistry, TypeDef, TypeDefPrimitive};
use scale_value::{Composite, Value as ScaleValue, ValueDef};
use serde_json::{Value as Json, json};
use serialize::{Deserializable, Serializable, Tagged, tagged_deserialize};
use std::{cell::RefCell, collections::BTreeMap, io::Read, sync::LazyLock, time::Duration};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    Policy,
    Transport,
    Limit,
    Response,
    Network,
    Metadata,
    State,
    Replay,
    ReceiptRejected(ReceiptCheckReason),
    Proof,
    Storage,
}
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ReceiptRejected(reason) => write!(f, "noctium_localnet_receipt_{reason:?}"),
            _ => write!(f, "noctium_localnet_{self:?}"),
        }
    }
}
impl std::error::Error for Error {}

#[derive(Debug)]
pub enum WitnessPreparationError {
    Node(Error),
    Witness(crate::witness_execution::Error),
}
impl std::fmt::Display for WitnessPreparationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Node(error) => error.fmt(f),
            Self::Witness(error) => error.fmt(f),
        }
    }
}
impl std::error::Error for WitnessPreparationError {}
type Result<T> = std::result::Result<T, Error>;
fn check(value: bool, error: Error) -> Result<()> {
    if value { Ok(()) } else { Err(error) }
}
fn hex_bytes(value: &Json) -> Result<Vec<u8>> {
    hex::decode(
        value
            .as_str()
            .ok_or(Error::Response)?
            .strip_prefix("0x")
            .unwrap_or(value.as_str().ok_or(Error::Response)?),
    )
    .map_err(|_| Error::Response)
}
fn hash_text(value: &Json) -> Result<String> {
    let bytes = hex_bytes(value)?;
    check(bytes.len() == 32, Error::Response)?;
    Ok(hex::encode(bytes))
}

pub const DEVELOPMENT_GENESIS: &str =
    "1a98988ebd844e322d50552ea465acf51868267e53b0fc6b3a77b16be2ff50cf";

#[derive(serde::Deserialize)]
struct DevelopmentRuntime {
    code: String,
    metadata: String,
}
static DEVELOPMENT_RUNTIME: LazyLock<DevelopmentRuntime> = LazyLock::new(|| {
    let list: Json = serde_json::from_str(include_str!("../../midnight-releases.json"))
        .expect("the release list is JSON");
    let node = list["releases"]
        .as_array()
        .and_then(|releases| releases.iter().find(|release| release["name"] == "node"))
        .expect("the release list names the node");
    serde_json::from_value(node["developmentRuntime"].clone())
        .expect("the node release has a development runtime")
});

pub struct Rpc {
    client: Client,
    endpoint: reqwest::Url,
    max_response: usize,
}
/// Read-only host-selected cache. The native provider checks its pinned official hashes.
/// Synchronous mode rejects missing files and never fetches from the supplied source URL.
pub struct ProofCache {
    provider: base_crypto::data_provider::MidnightDataProvider,
}
impl ProofCache {
    pub fn new(directory: std::path::PathBuf, parameter_source: reqwest::Url) -> Result<Self> {
        check(
            matches!(parameter_source.scheme(), "http" | "https"),
            Error::Policy,
        )?;
        Ok(Self {
            provider: base_crypto::data_provider::MidnightDataProvider {
                fetch_mode: base_crypto::data_provider::FetchMode::Synchronous,
                base_url: parameter_source,
                output_mode: base_crypto::data_provider::OutputMode::Log,
                expected_data: ledger::dust::DUST_EXPECTED_FILES.to_vec(),
                dir: directory,
            },
        })
    }
    async fn read(&self, path: &str, limit: usize) -> Result<Vec<u8>> {
        let file = self
            .provider
            .get_file(path, "native cache material missing")
            .await
            .map_err(|_| Error::Proof)?;
        let mut bytes = Vec::new();
        file.take(limit as u64 + 1)
            .read_to_end(&mut bytes)
            .map_err(|_| Error::Proof)?;
        check(bytes.len() <= limit, Error::Limit)?;
        Ok(bytes)
    }
    pub async fn dust(&self) -> Result<crate::funding::DustMaterial> {
        let mut values = Vec::new();
        for suffix in ["spend.prover", "spend.verifier", "spend.bzkir"] {
            let (path, _, _) = ledger::dust::DUST_EXPECTED_FILES
                .iter()
                .find(|(path, _, _)| path.ends_with(suffix))
                .ok_or(Error::Proof)?;
            values.push(self.read(path, 16 * 1024 * 1024).await?);
        }
        crate::funding::DustMaterial::from_bytes(&values[0], &values[1], &values[2])
            .map_err(|_| Error::Proof)
    }
    pub async fn parameters(&self, k: u8) -> Result<crate::proof::TrustedParameters> {
        check((1..=crate::circuit_keys::MAX_K).contains(&k), Error::Proof)?;
        let bytes = self
            .read(
                &base_crypto::data_provider::MidnightDataProvider::name_k(k),
                crate::proof::TrustedParameters::MAX_BYTES,
            )
            .await?;
        use sha2::Digest;
        let digest = hex::encode(sha2::Sha256::digest(&bytes));
        crate::proof::TrustedParameters::from_bytes(&bytes, k, &digest).map_err(|_| Error::Proof)
    }
}
impl Rpc {
    pub fn new(endpoint: &str, timeout: Duration, max_response: usize) -> Result<Self> {
        let endpoint = reqwest::Url::parse(endpoint).map_err(|_| Error::Policy)?;
        check(
            matches!(endpoint.scheme(), "http" | "https")
                && endpoint.username().is_empty()
                && endpoint.password().is_none()
                && timeout >= Duration::from_millis(1)
                && timeout <= Duration::from_secs(120)
                && (1024..=64 * 1024 * 1024).contains(&max_response),
            Error::Policy,
        )?;
        let client = Client::builder()
            .no_proxy()
            .redirect(reqwest::redirect::Policy::none())
            .timeout(timeout)
            .build()
            .map_err(|_| Error::Transport)?;
        Ok(Self {
            client,
            endpoint,
            max_response,
        })
    }
    fn send(&self, body: &Json) -> Result<Json> {
        let response = self
            .client
            .post(self.endpoint.clone())
            .json(body)
            .send()
            .map_err(|_| Error::Transport)?
            .error_for_status()
            .map_err(|_| Error::Transport)?;
        if response
            .content_length()
            .is_some_and(|len| len > self.max_response as u64)
        {
            return Err(Error::Limit);
        }
        let mut bytes = Vec::new();
        response
            .take(self.max_response as u64 + 1)
            .read_to_end(&mut bytes)
            .map_err(|_| Error::Transport)?;
        check(bytes.len() <= self.max_response, Error::Limit)?;
        serde_json::from_slice(&bytes).map_err(|_| Error::Response)
    }
    pub fn call(&self, method: &str, params: Json) -> Result<Json> {
        let response =
            self.send(&json!({"jsonrpc":"2.0","id":1,"method":method,"params":params}))?;
        check(
            response["jsonrpc"] == "2.0" && response["id"] == 1 && response.get("error").is_none(),
            Error::Response,
        )?;
        response.get("result").cloned().ok_or(Error::Response)
    }
    fn batch(&self, calls: &[(String, Json)]) -> Result<Vec<Json>> {
        check(!calls.is_empty() && calls.len() <= 128, Error::Limit)?;
        let request = calls.iter().enumerate().map(|(id, (method, params))| json!({"jsonrpc":"2.0","id":id,"method":method,"params":params})).collect::<Vec<_>>();
        let response = self.send(&Json::Array(request))?;
        let rows = response.as_array().ok_or(Error::Response)?;
        check(rows.len() == calls.len(), Error::Response)?;
        let mut out = vec![None; calls.len()];
        for row in rows {
            let id = row["id"].as_u64().ok_or(Error::Response)? as usize;
            check(
                id < out.len()
                    && out[id].is_none()
                    && row["jsonrpc"] == "2.0"
                    && row.get("error").is_none(),
                Error::Response,
            )?;
            out[id] = Some(row.get("result").cloned().ok_or(Error::Response)?);
        }
        out.into_iter()
            .map(|row| row.ok_or(Error::Response))
            .collect()
    }
    pub fn chain_identity(&self, at: &str, profile: &str) -> Result<ChainIdentity> {
        let genesis = hash_text(&self.call("chain_getBlockHash", json!([0]))?)?;
        let runtime = self.call("state_getRuntimeVersion", json!([format!("0x{at}")]))?;
        check(runtime["specName"] == "midnight", Error::Network)?;
        let network = hex_bytes(&self.call(
            "state_call",
            json!(["MidnightRuntimeApi_get_network_id", "0x", format!("0x{at}")]),
        )?)?;
        let mut reader = network.as_slice();
        let network_id = String::decode(&mut reader).map_err(|_| Error::Response)?;
        check(reader.is_empty(), Error::Response)?;
        Ok(ChainIdentity {
            network_id,
            genesis,
            spec_version: runtime["specVersion"]
                .as_u64()
                .and_then(|n| u32::try_from(n).ok())
                .ok_or(Error::Response)?,
            transaction_version: runtime["transactionVersion"]
                .as_u64()
                .and_then(|n| u32::try_from(n).ok())
                .ok_or(Error::Response)?,
            profile: profile.into(),
        })
    }
    pub fn metadata(&self, at: &str) -> Result<Metadata> {
        let negotiated = hex_bytes(&self.call(
            "state_call",
            json!([
                "Metadata_metadata_at_version",
                "0x10000000",
                format!("0x{at}")
            ]),
        )?)?;
        let mut outer = negotiated.as_slice();
        check(
            u8::decode(&mut outer).map_err(|_| Error::Metadata)? == 1,
            Error::Metadata,
        )?;
        let length = Compact::<u32>::decode(&mut outer)
            .map_err(|_| Error::Metadata)?
            .0 as usize;
        check(
            length == outer.len() && length <= 2 * 1024 * 1024,
            Error::Metadata,
        )?;
        let RuntimeMetadataPrefixed(magic, metadata) =
            RuntimeMetadataPrefixed::decode(&mut outer).map_err(|_| Error::Metadata)?;
        check(
            magic == frame_metadata::META_RESERVED && outer.is_empty(),
            Error::Metadata,
        )?;
        let RuntimeMetadata::V16(metadata) = metadata else {
            return Err(Error::Metadata);
        };
        Metadata::new(metadata)
    }
}

pub struct Metadata {
    native: RuntimeMetadataV16,
    pub pallet: u8,
    pub call: u8,
    events_type: u32,
    fingerprint: Vec<u8>,
}
impl Metadata {
    fn variants(
        registry: &PortableRegistry,
        id: u32,
    ) -> Result<&scale_info::TypeDefVariant<scale_info::form::PortableForm>> {
        let ty = registry.resolve(id).ok_or(Error::Metadata)?;
        if let TypeDef::Variant(variants) = &ty.type_def {
            Ok(variants)
        } else {
            Err(Error::Metadata)
        }
    }
    fn bytes_type(registry: &PortableRegistry, id: u32, depth: usize) -> bool {
        if depth > 8 {
            return false;
        }
        let Some(ty) = registry.resolve(id) else {
            return false;
        };
        match &ty.type_def {
            TypeDef::Sequence(sequence) => registry
                .resolve(sequence.type_param.id)
                .is_some_and(|ty| ty.type_def == TypeDef::Primitive(TypeDefPrimitive::U8)),
            TypeDef::Composite(composite) if composite.fields.len() == 1 => {
                Self::bytes_type(registry, composite.fields[0].ty.id, depth + 1)
            }
            _ => false,
        }
    }
    pub fn new(native: RuntimeMetadataV16) -> Result<Self> {
        check(native.extrinsic.versions.contains(&4), Error::Metadata)?;
        let pallet = native
            .pallets
            .iter()
            .find(|p| p.name == "Midnight")
            .ok_or(Error::Metadata)?;
        let calls = Self::variants(
            &native.types,
            pallet.calls.as_ref().ok_or(Error::Metadata)?.ty.id,
        )?;
        let call = calls
            .variants
            .iter()
            .find(|c| c.name == "send_mn_transaction")
            .ok_or(Error::Metadata)?;
        check(
            call.fields.len() == 1
                && call.fields[0].name.as_deref() == Some("midnight_tx")
                && Self::bytes_type(&native.types, call.fields[0].ty.id, 0),
            Error::Metadata,
        )?;
        let system = native
            .pallets
            .iter()
            .find(|p| p.name == "System")
            .ok_or(Error::Metadata)?;
        let events = system
            .storage
            .as_ref()
            .ok_or(Error::Metadata)?
            .entries
            .iter()
            .find(|e| e.name == "Events")
            .ok_or(Error::Metadata)?;
        let frame_metadata::v14::StorageEntryType::Plain(events_type) = &events.ty else {
            return Err(Error::Metadata);
        };
        use sha2::Digest;
        let fingerprint = sha2::Sha256::digest(native.encode()).to_vec();
        let result = Self {
            fingerprint,
            pallet: pallet.index,
            call: call.index,
            events_type: events_type.id,
            native,
        };
        result.validate_events()?;
        Ok(result)
    }
    fn validate_events(&self) -> Result<()> {
        let pallet = self
            .native
            .pallets
            .iter()
            .find(|p| p.name == "Midnight")
            .ok_or(Error::Metadata)?;
        let events = Self::variants(
            &self.native.types,
            pallet.event.as_ref().ok_or(Error::Metadata)?.ty.id,
        )?;
        for name in [
            "ContractCall",
            "ContractDeploy",
            "TxApplied",
            "TxPartialSuccess",
        ] {
            check(
                events.variants.iter().any(|v| v.name == name),
                Error::Metadata,
            )?;
        }
        Ok(())
    }
    pub fn extrinsic(&self, native_transaction: &[u8]) -> Result<Vec<u8>> {
        check(
            !native_transaction.is_empty() && native_transaction.len() <= 4 * 1024 * 1024,
            Error::Limit,
        )?;
        let mut payload = vec![4, self.pallet, self.call];
        Compact(u32::try_from(native_transaction.len()).map_err(|_| Error::Limit)?)
            .encode_to(&mut payload);
        payload.extend_from_slice(native_transaction);
        let mut out = Compact(u32::try_from(payload.len()).map_err(|_| Error::Limit)?).encode();
        out.extend(payload);
        Ok(out)
    }
    pub fn events(&self, encoded: &[u8]) -> Result<scale_value::Value<u32>> {
        check(encoded.len() <= 4 * 1024 * 1024, Error::Limit)?;
        let mut reader = encoded;
        let events =
            scale_value::scale::decode_as_type(&mut reader, self.events_type, &self.native.types)
                .map_err(|_| Error::Metadata)?;
        check(reader.is_empty(), Error::Metadata)?;
        Ok(events)
    }
    fn call_value(&self, extrinsic: &[u8]) -> Result<Option<ScaleValue<u32>>> {
        let mut reader = extrinsic;
        let len = Compact::<u32>::decode(&mut reader)
            .map_err(|_| Error::Metadata)?
            .0 as usize;
        check(len == reader.len(), Error::Metadata)?;
        let version = u8::decode(&mut reader).map_err(|_| Error::Metadata)?;
        if version & 128 != 0 {
            return Ok(None);
        }
        check(
            (version == 4 || version == 5) && self.native.extrinsic.versions.contains(&version),
            Error::Metadata,
        )?;
        let value = scale_value::scale::decode_as_type(
            &mut reader,
            self.native.extrinsic.call_ty.id,
            &self.native.types,
        )
        .map_err(|_| Error::Metadata)?;
        check(reader.is_empty(), Error::Metadata)?;
        Ok(Some(value))
    }
}

fn field<'a>(value: &'a ScaleValue<u32>, name: &str) -> Option<&'a ScaleValue<u32>> {
    let fields = match &value.value {
        ValueDef::Composite(c) => c,
        ValueDef::Variant(v) => &v.values,
        _ => return None,
    };
    if let Composite::Named(values) = fields
        && let Some((_, value)) = values.iter().find(|(key, _)| key == name)
    {
        return Some(value);
    }
    if fields.len() == 1 {
        field(fields.values().next()?, name)
    } else {
        None
    }
}
fn variant(value: &ScaleValue<u32>) -> Result<(&str, &Composite<u32>)> {
    match &value.value {
        ValueDef::Variant(v) => Ok((&v.name, &v.values)),
        ValueDef::Composite(c) if c.len() == 1 => {
            variant(c.values().next().ok_or(Error::Metadata)?)
        }
        _ => Err(Error::Metadata),
    }
}
fn scale_bytes(value: &ScaleValue<u32>) -> Result<Vec<u8>> {
    let ValueDef::Composite(composite) = &value.value else {
        return Err(Error::Metadata);
    };
    if composite.len() == 1
        && matches!(
            composite.values().next().map(|v| &v.value),
            Some(ValueDef::Composite(_))
        )
    {
        return scale_bytes(composite.values().next().ok_or(Error::Metadata)?);
    }
    composite
        .values()
        .map(|v| {
            v.as_u128()
                .and_then(|n| u8::try_from(n).ok())
                .ok_or(Error::Metadata)
        })
        .collect()
}
fn phase(value: &ScaleValue<u32>) -> Result<u32> {
    let (name, values) = variant(value)?;
    match name {
        "ApplyExtrinsic" => values
            .values()
            .next()
            .and_then(ScaleValue::as_u128)
            .and_then(|n| u32::try_from(n).ok())
            .ok_or(Error::Metadata),
        "Initialization" => Ok(0),
        "Finalization" => Ok(u32::MAX),
        _ => Err(Error::Metadata),
    }
}
fn native_decode<T: Deserializable + Tagged>(bytes: &[u8]) -> Result<T> {
    tagged_deserialize(bytes).map_err(|_| Error::State)
}
fn native_bytes<T: Serializable>(value: &T) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    Serializable::serialize(value, &mut bytes).map_err(|_| Error::State)?;
    Ok(bytes)
}

enum ReplayTransaction {
    Native(Vec<u8>),
    System(Vec<u8>),
}
#[derive(Clone)]
struct ReplayCache {
    state: LedgerState<Db>,
    dust: DustLocalState<Db>,
    height: u64,
    hash: String,
    block: BlockContext,
}
struct PartialReplay<'a> {
    transaction: &'a [u8],
    address: ContractAddress,
    partial: bool,
    result: Option<(BTreeMap<u16, bool>, Vec<u8>)>,
    #[cfg(test)]
    logs: Option<Vec<FinalizedContractLog>>,
}
#[cfg(test)]
#[derive(Clone, Debug, Eq, PartialEq)]
struct FinalizedContractLog {
    address: ContractAddress,
    entry_point: onchain_runtime::state::EntryPointBuf,
    item: onchain_runtime::ops::VersionedLogItem<Db>,
}
/// Development-node trust is explicit: finalized RPC history is replayed locally and
/// the resulting native ledger root must match the finalized runtime API root.
pub struct Node {
    observer: std::sync::Arc<()>,
    rpc: Rpc,
    policy: NetworkPolicy,
    metadata: Metadata,
    runtime_code: String,
    cache: RefCell<Option<ReplayCache>>,
    dust_secret: RefCell<Option<DustSecretKey>>,
    max_replay_blocks: u64,
}
pub struct ObservedSnapshot {
    observer: std::sync::Arc<()>,
    snapshot: Snapshot,
}

impl std::ops::Deref for ObservedSnapshot {
    type Target = Snapshot;

    fn deref(&self) -> &Snapshot {
        &self.snapshot
    }
}

#[derive(Clone)]
pub struct ObservedInclusion {
    observer: std::sync::Arc<()>,
    receipt: std::sync::Arc<FinalizedReceipt>,
}

impl std::ops::Deref for ObservedInclusion {
    type Target = FinalizedReceipt;

    fn deref(&self) -> &FinalizedReceipt {
        &self.receipt
    }
}

impl ObservedInclusion {
    pub(crate) fn matches(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.observer, &other.observer) && self.receipt == other.receipt
    }

    pub(crate) fn included_in(&self, snapshot: &ObservedSnapshot) -> bool {
        std::sync::Arc::ptr_eq(&self.observer, &snapshot.observer)
            && snapshot.height >= self.height
            && (snapshot.height != self.height || snapshot.finalized_hash == self.block_hash)
            && (snapshot.height != self.finalized_height
                || snapshot.finalized_hash == self.finalized_hash)
    }
}

pub struct FinalizedContractState {
    pub chain: ChainIdentity,
    pub block_hash: String,
    pub height: u64,
    pub bytes: Vec<u8>,
}

const MAX_FINALIZED_STATE_BYTES: usize = 1_048_576;

fn decode_finalized_contract_state(
    bytes: &[u8],
) -> Result<onchain_runtime::state::ContractState<Db>> {
    check(bytes.len() <= MAX_FINALIZED_STATE_BYTES, Error::Limit)?;
    let state: onchain_runtime::state::ContractState<Db> = native_decode(bytes)?;
    let mut canonical = Vec::new();
    serialize::tagged_serialize(&state, &mut canonical).map_err(|_| Error::State)?;
    check(bytes == canonical, Error::State)?;
    Ok(state)
}

impl Node {
    pub fn connect(
        endpoint: &str,
        policy: NetworkPolicy,
        timeout: Duration,
        max_response: usize,
        max_replay_blocks: u64,
    ) -> Result<Self> {
        policy.validate().map_err(|_| Error::Policy)?;
        check((1..=100_000).contains(&max_replay_blocks), Error::Policy)?;
        let rpc = Rpc::new(endpoint, timeout, max_response)?;
        check(
            matches!(
                rpc.endpoint.host_str(),
                Some("127.0.0.1" | "localhost" | "[::1]" | "::1")
            ),
            Error::Policy,
        )?;
        let at = hash_text(&rpc.call("chain_getFinalizedHead", json!([]))?)?;
        policy
            .check(&rpc.chain_identity(&at, &policy.profile)?)
            .map_err(|_| Error::Network)?;
        let metadata = rpc.metadata(&at)?;
        let runtime_code = hash_text(&rpc.call(
            "state_getStorageHash",
            json!(["0x3a636f6465", format!("0x{at}")]),
        )?)?;
        Ok(Self {
            observer: std::sync::Arc::new(()),
            rpc,
            policy,
            metadata,
            runtime_code,
            cache: RefCell::new(None),
            dust_secret: RefCell::new(None),
            max_replay_blocks,
        })
    }
    pub(crate) fn check_runtime(&self, at: &str) -> Result<()> {
        let code = hash_text(&self.rpc.call(
            "state_getStorageHash",
            json!(["0x3a636f6465", format!("0x{at}")]),
        )?)?;
        check(code == self.runtime_code, Error::Metadata)?;
        check(
            self.rpc.metadata(at)?.fingerprint == self.metadata.fingerprint,
            Error::Metadata,
        )
    }
    /// Refuse a node whose runtime differs from the published development image.
    pub fn check_development_runtime(&self) -> Result<()> {
        let (code, metadata) = self.runtime_fingerprint();
        check(
            DEVELOPMENT_RUNTIME.code == code && DEVELOPMENT_RUNTIME.metadata == metadata,
            Error::Metadata,
        )
    }
    /// Public runtime identity, distinct from the selected contract compiler profile.
    pub fn runtime_fingerprint(&self) -> (String, String) {
        (
            self.runtime_code.clone(),
            hex::encode(&self.metadata.fingerprint),
        )
    }
    /// Public auditing reuses receipt verification without creating a submitting attempt.
    pub fn observe_public_reference(
        &self,
        reference: &crate::client::PublicTransactionReference,
    ) -> Result<Option<crate::client::FinalizedReceipt>> {
        self.finalized_receipt(&reference.bound_view())
    }
    /// Submit the exact bytes already sealed by the development host's approval service.
    pub async fn submit_development_reference(
        &self,
        reference: &crate::client::PublicTransactionReference,
        approved: &crate::funding::SealedTransaction,
    ) -> std::result::Result<crate::client::Submission, crate::client::HostFailure> {
        use crate::client::HostFailure;

        if self.policy.genesis != DEVELOPMENT_GENESIS {
            return Err(HostFailure);
        }
        let bound = reference.development_submission_view()?;
        let mut sealed = Vec::new();
        serialize::tagged_serialize(approved, &mut sealed).map_err(|_| HostFailure)?;
        if bound.policy() != &self.policy || bound.bytes() != sealed.as_slice() {
            return Err(HostFailure);
        }
        crate::client::ChainAdapter::submit(self, &bound).await
    }
    pub fn finalized_contract_state(&self, address: &str) -> Result<FinalizedContractState> {
        check(
            address.len() == 64 && hex::decode(address).is_ok_and(|v| v.len() == 32),
            Error::Policy,
        )?;
        let hash = hash_text(&self.rpc.call("chain_getFinalizedHead", json!([]))?)?;
        let chain = self.rpc.chain_identity(&hash, &self.policy.profile)?;
        self.policy.check(&chain).map_err(|_| Error::Network)?;
        self.check_runtime(&hash)?;
        let header = self
            .rpc
            .call("chain_getHeader", json!([format!("0x{hash}")]))?;
        let height = u64::from_str_radix(
            header["number"]
                .as_str()
                .ok_or(Error::Response)?
                .trim_start_matches("0x"),
            16,
        )
        .map_err(|_| Error::Response)?;
        let bytes = hex_bytes(&self.rpc.call(
            "midnight_contractState",
            json!([address, format!("0x{hash}")]),
        )?)?;
        decode_finalized_contract_state(&bytes)?;
        Ok(FinalizedContractState {
            chain,
            block_hash: hash,
            height,
            bytes,
        })
    }
    /// Read exact native parameters at a block linked to the captured finalized head.
    pub fn finalized_ledger_parameters_at(&self, block_hash: &str, height: u64) -> Result<Vec<u8>> {
        check(
            block_hash.len() == 64 && hex::decode(block_hash).is_ok_and(|v| v.len() == 32),
            Error::Policy,
        )?;
        let tip = hash_text(&self.rpc.call("chain_getFinalizedHead", json!([]))?)?;
        let chain = self.rpc.chain_identity(&tip, &self.policy.profile)?;
        self.policy.check(&chain).map_err(|_| Error::Network)?;
        self.check_runtime(&tip)?;
        let header = self
            .rpc
            .call("chain_getHeader", json!([format!("0x{tip}")]))?;
        let tip_height = u64::from_str_radix(
            header["number"]
                .as_str()
                .ok_or(Error::Response)?
                .trim_start_matches("0x"),
            16,
        )
        .map_err(|_| Error::Response)?;
        check(
            height <= tip_height && tip_height - height <= self.max_replay_blocks,
            Error::Limit,
        )?;
        let mut previous = None;
        for numbers in (height..=tip_height).collect::<Vec<_>>().chunks(40) {
            let hashes = self
                .rpc
                .batch(
                    &numbers
                        .iter()
                        .map(|n| ("chain_getBlockHash".into(), json!([n])))
                        .collect::<Vec<_>>(),
                )?
                .iter()
                .map(hash_text)
                .collect::<Result<Vec<_>>>()?;
            let rows = self.rpc.batch(
                &hashes
                    .iter()
                    .flat_map(|h| {
                        [
                            ("chain_getHeader".into(), json!([format!("0x{h}")])),
                            (
                                "state_getStorageHash".into(),
                                json!(["0x3a636f6465", format!("0x{h}")]),
                            ),
                        ]
                    })
                    .collect::<Vec<_>>(),
            )?;
            for (index, rows) in rows.as_chunks::<2>().0.iter().enumerate() {
                if previous.is_none() {
                    check(hashes[index] == block_hash, Error::Replay)?;
                }
                check(hash_text(&rows[1])? == self.runtime_code, Error::Metadata)?;
                let number = u64::from_str_radix(
                    rows[0]["number"]
                        .as_str()
                        .ok_or(Error::Response)?
                        .trim_start_matches("0x"),
                    16,
                )
                .map_err(|_| Error::Response)?;
                check(number == numbers[index], Error::Replay)?;
                validate_parent(previous.as_deref(), &hash_text(&rows[0]["parentHash"])?)?;
                previous = Some(hashes[index].clone());
            }
        }
        validate_finalized_tip(previous.as_deref(), &tip)?;
        self.check_runtime(block_hash)?;
        let bytes = hex_bytes(&self.rpc.call(
            "state_call",
            json!([
                "MidnightRuntimeApi_get_ledger_parameters",
                "0x",
                format!("0x{block_hash}")
            ]),
        )?)?;
        let mut reader = bytes.as_slice();
        check(
            u8::decode(&mut reader).map_err(|_| Error::State)? == 0,
            Error::State,
        )?;
        let value = Vec::<u8>::decode(&mut reader).map_err(|_| Error::State)?;
        check(
            reader.is_empty() && value.len() <= 1024 * 1024,
            Error::State,
        )?;
        let native: ledger::structure::LedgerParameters = native_decode(&value)?;
        let mut canonical = Vec::new();
        serialize::tagged_serialize(&native, &mut canonical).map_err(|_| Error::State)?;
        check(canonical == value, Error::State)?;
        Ok(value)
    }
    /// Attach only before the first sync. The seed never leaves this host adapter.
    pub fn attach_dust_seed(&self, root_seed: &[u8]) -> Result<()> {
        check(
            self.cache.borrow().is_none()
                && self.dust_secret.borrow().is_none()
                && matches!(root_seed.len(), 16 | 32),
            Error::Policy,
        )?;
        let path = "m/44'/2400'/0'/2/0".parse().map_err(|_| Error::Policy)?;
        let private = bip32::XPrv::derive_from_path(root_seed, &path).map_err(|_| Error::Policy)?;
        let derived = zeroize::Zeroizing::new(<[u8; 32]>::from(private.private_key().to_bytes()));
        *self.dust_secret.borrow_mut() = Some(DustSecretKey::derive_secret_key(&derived));
        Ok(())
    }
    fn transactions(
        &self,
        extrinsics: &[Json],
        events: Option<&ScaleValue<u32>>,
        genesis: bool,
    ) -> Result<(Timestamp, Vec<ReplayTransaction>)> {
        let mut timestamp = None;
        let mut transactions = Vec::new();
        for (index, encoded) in extrinsics.iter().enumerate() {
            let Some(call) = self.metadata.call_value(&hex_bytes(encoded)?)? else {
                continue;
            };
            let (pallet, values) = variant(&call)?;
            let nested = values.values().next().ok_or(Error::Metadata)?;
            let (name, _) = variant(nested)?;
            match (pallet, name) {
                ("Timestamp", "set") => {
                    check(timestamp.is_none(), Error::Replay)?;
                    timestamp = Some(
                        field(nested, "now")
                            .and_then(ScaleValue::as_u128)
                            .and_then(|n| u64::try_from(n).ok())
                            .ok_or(Error::Metadata)?
                            / 1000,
                    );
                }
                ("Midnight", "send_mn_transaction") => transactions.push((
                    index as u32,
                    ReplayTransaction::Native(scale_bytes(
                        field(nested, "midnight_tx").ok_or(Error::Metadata)?,
                    )?),
                )),
                ("MidnightSystem", "send_mn_system_transaction") if genesis => transactions.push((
                    index as u32,
                    ReplayTransaction::System(scale_bytes(
                        field(nested, "midnight_system_tx").ok_or(Error::Metadata)?,
                    )?),
                )),
                _ => {}
            }
        }
        if let Some(events) = events {
            let ValueDef::Composite(rows) = &events.value else {
                return Err(Error::Metadata);
            };
            for record in rows.values() {
                let event = field(record, "event").ok_or(Error::Metadata)?;
                let (pallet, values) = variant(event)?;
                let nested = values.values().next().ok_or(Error::Metadata)?;
                let (name, _) = variant(nested)?;
                if pallet == "MidnightSystem" && name == "SystemTransactionApplied" {
                    let order = phase(field(record, "phase").ok_or(Error::Metadata)?)?;
                    let tx = scale_bytes(
                        field(nested, "serialized_system_transaction").ok_or(Error::Metadata)?,
                    )?;
                    transactions.push((order, ReplayTransaction::System(tx)));
                }
            }
        }
        transactions.sort_by_key(|(index, _)| *index);
        Ok((
            Timestamp::from_secs(timestamp.unwrap_or(0)),
            transactions.into_iter().map(|(_, tx)| tx).collect(),
        ))
    }
    fn apply_block(
        &self,
        cache: &mut ReplayCache,
        block: BlockContext,
        transactions: Vec<ReplayTransaction>,
        mut partial: Option<&mut PartialReplay<'_>>,
    ) -> Result<()> {
        let mut cost = SyntheticCost::ZERO;
        for transaction in transactions {
            let (next, events, spent) = match transaction {
                ReplayTransaction::System(bytes) => {
                    let tx: SystemTransaction = native_decode(&bytes)?;
                    let spent = tx.cost(&cache.state.parameters);
                    let (state, events) = cache
                        .state
                        .apply_system_tx(&tx, block.tblock)
                        .map_err(|_| Error::Replay)?;
                    (state, events, spent)
                }
                ReplayTransaction::Native(bytes) => {
                    let tx: crate::funding::SealedTransaction = native_decode(&bytes)?;
                    let context = TransactionContext {
                        ref_state: cache.state.clone(),
                        block_context: block.clone(),
                        whitelist: None,
                    };
                    let mut strictness = WellFormedStrictness::default();
                    // Finalized historical proofs were checked by the trusted node. The final
                    // native state-root comparison authenticates this bounded replay result.
                    strictness.verify_native_proofs = false;
                    strictness.verify_contract_proofs = false;
                    strictness.verify_signatures = false;
                    strictness.enforce_balancing = false;
                    let Ok(verified) =
                        tx.erase_proofs()
                            .well_formed(&cache.state, strictness, block.tblock)
                    else {
                        continue;
                    };
                    let spent = tx
                        .cost(&cache.state.parameters, false)
                        .map_err(|_| Error::Replay)?;
                    let (state, outcome) = cache.state.apply(&verified, &context);
                    if let Some(replay) = partial.as_deref_mut()
                        && bytes == replay.transaction
                    {
                        if replay.partial {
                            let TransactionResult::PartialSuccess(segments, _) = &outcome else {
                                return Err(Error::Replay);
                            };
                            check(replay.result.is_none(), Error::Replay)?;
                            let contract =
                                state.contract.get(&replay.address).ok_or(Error::State)?;
                            let mut bytes = Vec::new();
                            serialize::tagged_serialize(contract, &mut bytes)
                                .map_err(|_| Error::State)?;
                            replay.result = Some((
                                segments
                                    .iter()
                                    .map(|(&number, value)| (number, value.is_ok()))
                                    .collect(),
                                bytes,
                            ));
                        }
                        #[cfg(test)]
                        if !replay.partial {
                            let TransactionResult::Success(events) = &outcome else {
                                return Err(Error::Replay);
                            };
                            check(replay.logs.is_none(), Error::Replay)?;
                            replay.logs = Some(
                                events
                                    .iter()
                                    .filter_map(|event| match &event.content {
                                        EventDetails::ContractLog {
                                            address,
                                            entry_point,
                                            logged_item,
                                        } => Some(FinalizedContractLog {
                                            address: *address,
                                            entry_point: entry_point.clone(),
                                            item: logged_item.clone(),
                                        }),
                                        _ => None,
                                    })
                                    .collect(),
                            );
                        }
                    }
                    let events = match outcome {
                        TransactionResult::Success(events)
                        | TransactionResult::PartialSuccess(_, events) => events,
                        TransactionResult::Failure(_) => Vec::new(),
                    };
                    (state, events, spent)
                }
            };
            cost = cost + spent;
            cache.state = next;
            if let Some(secret) = self.dust_secret.borrow().as_ref() {
                cache.dust = cache
                    .dust
                    .replay_events(secret, events.iter())
                    .map_err(|_| Error::Replay)?;
            }
        }
        let normalized = cost
            .normalize(cache.state.parameters.limits.block_limits)
            .ok_or(Error::Replay)?;
        let fullness = FixedPoint::max(
            FixedPoint::max(normalized.read_time, normalized.compute_time),
            FixedPoint::max(
                normalized.block_usage,
                FixedPoint::max(normalized.bytes_written, normalized.bytes_churned),
            ),
        );
        cache.state = cache
            .state
            .post_block_update(block.tblock, normalized, fullness)
            .map_err(|_| Error::Replay)?;
        cache.dust = cache.dust.process_ttls(block.tblock);
        cache.block = block;
        Ok(())
    }
    pub fn observed_snapshot(&self) -> Result<ObservedSnapshot> {
        Ok(ObservedSnapshot {
            observer: self.observer.clone(),
            snapshot: self.sync()?,
        })
    }

    pub async fn observe_attempt_once(
        &self,
        attempt: &mut crate::client::SubmissionAttempt,
        runtime: &mut crate::host::Runtime,
        store: &impl crate::client::JournalStore,
    ) -> std::result::Result<
        Option<crate::client::ObservedReceipt<ObservedInclusion>>,
        crate::client::Error,
    > {
        use crate::client::ObservedReceipt;
        Ok(match attempt.observe_once(runtime, self, store).await? {
            Some(ObservedReceipt::Full(receipt)) => {
                let inclusion = ObservedInclusion {
                    observer: self.observer.clone(),
                    receipt: std::sync::Arc::new(receipt),
                };
                attempt.saved_inclusion = Some(inclusion.clone());
                Some(ObservedReceipt::Full(inclusion))
            }
            Some(ObservedReceipt::Partial(receipt)) => Some(ObservedReceipt::Partial(receipt)),
            None => None,
        })
    }

    pub fn sync(&self) -> Result<Snapshot> {
        let final_hash = hash_text(&self.rpc.call("chain_getFinalizedHead", json!([]))?)?;
        self.replay_to(&final_hash, &mut self.cache.borrow_mut(), None)
    }

    /// Prepare a completed typed witness against this node's verified finalized snapshot.
    /// The caller cannot supply a clock value or a replacement block context.
    pub fn prepare_contract_witness_proof(
        &self,
        execution: &mut crate::witness_execution::WitnessExecution,
        rng: &mut (impl rand::Rng + rand::CryptoRng),
    ) -> std::result::Result<crate::witness_execution::WitnessProof, WitnessPreparationError> {
        let snapshot = self.sync().map_err(WitnessPreparationError::Node)?;
        execution
            .prepare_contract_proof_with_snapshot(&snapshot, &self.policy, rng)
            .map_err(WitnessPreparationError::Witness)
    }

    fn replay_to(
        &self,
        final_hash: &str,
        cache: &mut Option<ReplayCache>,
        mut partial: Option<&mut PartialReplay<'_>>,
    ) -> Result<Snapshot> {
        let identity = self.rpc.chain_identity(final_hash, &self.policy.profile)?;
        self.policy.check(&identity).map_err(|_| Error::Network)?;
        self.check_runtime(final_hash)?;
        let header = self
            .rpc
            .call("chain_getHeader", json!([format!("0x{final_hash}")]))?;
        let height = u64::from_str_radix(
            header["number"]
                .as_str()
                .ok_or(Error::Response)?
                .trim_start_matches("0x"),
            16,
        )
        .map_err(|_| Error::Response)?;
        check(height <= self.max_replay_blocks, Error::Limit)?;
        let mut replay = if let Some(cached) = cache.as_ref() {
            cached.clone()
        } else {
            self.check_runtime(&self.policy.genesis)?;
            let properties = self.rpc.call("system_properties", json!([]))?;
            let initial: LedgerState<Db> =
                native_decode(&hex_bytes(&properties["genesis_state"])?)?;
            check(initial.network_id == self.policy.network_id, Error::Network)?;
            let genesis = properties["genesis_extrinsics"]
                .as_array()
                .ok_or(Error::Response)?;
            let (time, transactions) = self.transactions(genesis, None, true)?;
            let mut replay = ReplayCache {
                dust: DustLocalState::new(initial.parameters.dust),
                state: LedgerState::new(self.policy.network_id.clone()),
                height: 0,
                hash: self.policy.genesis.clone(),
                block: BlockContext::default(),
            };
            self.apply_block(
                &mut replay,
                BlockContext {
                    tblock: time,
                    ..Default::default()
                },
                transactions,
                None,
            )?;
            replay.state = initial;
            replay
        };
        check(height >= replay.height, Error::Replay)?;
        for heights in ((replay.height + 1)..=height)
            .collect::<Vec<_>>()
            .chunks(40)
        {
            let requests: Vec<_> = heights
                .iter()
                .map(|number| ("chain_getBlockHash".into(), json!([number])))
                .collect();
            let hashes = self
                .rpc
                .batch(&requests)?
                .iter()
                .map(hash_text)
                .collect::<Result<Vec<_>>>()?;
            let requests: Vec<_> = hashes.iter().flat_map(|hash| [("chain_getBlock".into(), json!([format!("0x{hash}")])), ("state_getStorage".into(), json!(["0x26aa394eea5630e07c48ae0c9558cef780d41e5e16056765bc8461851072c9d7",format!("0x{hash}")])), ("state_getStorageHash".into(),json!(["0x3a636f6465",format!("0x{hash}")]))]).collect();
            let rows = self.rpc.batch(&requests)?;
            for (index, hash) in hashes.iter().enumerate() {
                check(
                    hash_text(&rows[index * 3 + 2])? == self.runtime_code,
                    Error::Metadata,
                )?;
                let block = &rows[index * 3]["block"];
                check(
                    u64::from_str_radix(
                        block["header"]["number"]
                            .as_str()
                            .ok_or(Error::Response)?
                            .trim_start_matches("0x"),
                        16,
                    )
                    .map_err(|_| Error::Response)?
                        == heights[index],
                    Error::Replay,
                )?;
                check(
                    hash_text(&block["header"]["parentHash"])? == replay.hash,
                    Error::Replay,
                )?;
                let events = self.metadata.events(&hex_bytes(&rows[index * 3 + 1])?)?;
                let (time, transactions) = self.transactions(
                    block["extrinsics"].as_array().ok_or(Error::Response)?,
                    Some(&events),
                    false,
                )?;
                let context = BlockContext {
                    tblock: time,
                    tblock_err: BLOCK_TIME_ERROR,
                    parent_block_hash: HashOutput(
                        hex::decode(&replay.hash)
                            .map_err(|_| Error::Response)?
                            .try_into()
                            .map_err(|_| Error::Response)?,
                    ),
                    last_block_time: replay.block.tblock,
                };
                let capture = if heights[index] == height {
                    partial.as_deref_mut()
                } else {
                    None
                };
                self.apply_block(&mut replay, context, transactions, capture)?;
                replay.height = heights[index];
                replay.hash = hash.clone();
            }
        }
        check(replay.hash == final_hash, Error::Replay)?;
        let raw_root = hex_bytes(&self.rpc.call(
            "state_call",
            json!([
                "MidnightRuntimeApi_get_ledger_state_root",
                "0x",
                format!("0x{final_hash}")
            ]),
        )?)?;
        let mut reader = raw_root.as_slice();
        check(
            u8::decode(&mut reader).map_err(|_| Error::State)? == 0,
            Error::State,
        )?;
        let root = Vec::<u8>::decode(&mut reader).map_err(|_| Error::State)?;
        check(reader.is_empty(), Error::State)?;
        let stored = storage::storage::default_storage::<Db>()
            .arena
            .alloc(replay.state.clone());
        check(native_bytes(&stored.as_typed_key())? == root, Error::Replay)?;
        let snapshot = Snapshot {
            chain: identity,
            finalized_hash: final_hash.into(),
            height,
            state: replay.state.clone(),
            block: replay.block.clone(),
        };
        *cache = Some(replay);
        Ok(snapshot)
    }
    /// Observe a bound transaction at one canonical finalized block. `None` means that it can
    /// still land. Every other outcome without a complete receipt is an error, so that a caller
    /// never waits for a transaction that another one already carried into a block.
    pub fn finalized_receipt(
        &self,
        transaction: &BoundTransaction,
    ) -> Result<Option<FinalizedReceipt>> {
        match self.finalized_report(transaction)? {
            ObservationReport::Pending => Ok(None),
            ObservationReport::Finalized(receipt) => Ok(Some(receipt)),
            ObservationReport::Outcome(OutcomeEvidence::Superseded { receipt }) => transaction
                .check_receipt_detailed(&receipt)
                .map(|()| Some(receipt))
                .map_err(Error::ReceiptRejected),
            ObservationReport::Partial(_) | ObservationReport::Outcome(_) => Err(Error::Replay),
        }
    }
    /// Report a public transaction to a client in another process, with the evidence that the
    /// client checks. A report for a bare reference never holds a checkpoint result.
    pub fn report_public_reference(
        &self,
        reference: &crate::client::PublicTransactionReference,
    ) -> Result<ObservationReport> {
        self.finalized_report(&reference.bound_view())
    }
    fn finalized_observation(&self, transaction: &BoundTransaction) -> Result<Observation> {
        Ok(match self.finalized_report(transaction)? {
            ObservationReport::Pending => Observation::Pending,
            ObservationReport::Finalized(receipt) => Observation::Finalized(receipt),
            ObservationReport::Partial(receipt) => Observation::Partial(receipt),
            ObservationReport::Outcome(evidence) => transaction
                .check_outcome(&evidence)
                .map_err(|_| Error::Replay)?,
        })
    }
    /// Read the finalized blocks after the attempt's snapshot, up to the head or the first block
    /// that is too late for the attempt. Block times never decrease on one chain, so no later block
    /// can hold the attempt. A runtime upgrade after that block does not matter to this adapter,
    /// but an adapter that connects after the upgrade cannot observe the attempt at all.
    fn finalized_report(&self, transaction: &BoundTransaction) -> Result<ObservationReport> {
        let head = hash_text(&self.rpc.call("chain_getFinalizedHead", json!([]))?)?;
        let header = self
            .rpc
            .call("chain_getHeader", json!([format!("0x{head}")]))?;
        let height = block_number(&header)?;
        let known = self
            .cache
            .borrow()
            .as_ref()
            .map(|cache| (cache.height, cache.hash.clone()));
        check_observed_head(known, height, &head)?;
        let after = transaction.after_height();
        // The scan requires the same runtime code in every block that it reads.
        let first = if height > after {
            hash_text(&self.rpc.call("chain_getBlockHash", json!([after + 1]))?)?
        } else {
            head.clone()
        };
        let chain = self.rpc.chain_identity(&first, &self.policy.profile)?;
        transaction
            .policy()
            .check(&chain)
            .map_err(|_| Error::Network)?;
        self.check_runtime(&first)?;
        let expected = self.metadata.extrinsic(transaction.bytes())?;
        let last_time = transaction.last_block_time().map_err(|_| Error::State)?;
        let limit = height.min(after.saturating_add(self.max_replay_blocks));
        let mut previous = None;
        let mut exact = None;
        let mut search = IntentSearch::default();
        let mut expired = None;
        'scan: for numbers in ((after + 1)..=limit).collect::<Vec<_>>().chunks(40) {
            for (number, scanned) in numbers.iter().zip(self.scan_blocks(numbers)?) {
                let ScannedBlock {
                    hash,
                    block,
                    events,
                } = scanned?;
                check(
                    block_number(&block["block"]["header"])? == *number,
                    Error::Replay,
                )?;
                let parent = hash_text(&block["block"]["header"]["parentHash"])?;
                validate_parent(previous.as_deref(), &parent)?;
                previous = Some(hash.clone());
                let extrinsics = block["block"]["extrinsics"]
                    .as_array()
                    .ok_or(Error::Response)?;
                let inclusion = Inclusion {
                    chain: chain.clone(),
                    block_hash: hash.clone(),
                    height: *number,
                    finalized_hash: head.clone(),
                    finalized_height: height,
                };
                let applied =
                    self.exact_inclusion(transaction, &inclusion, extrinsics, &events, &expected)?;
                if let Some(report) = applied {
                    check(exact.replace(report).is_none(), Error::Replay)?;
                } else if exact.is_none() {
                    self.look_for_intent(&inclusion, extrinsics, &events, transaction, &mut search);
                }
                let time = self.block_time(extrinsics).map(|time| time.to_secs());
                if let Some(block_time) = time.filter(|time| *time > last_time) {
                    expired = Some(Absence {
                        chain: chain.clone(),
                        after_height: after,
                        finalized_hash: hash,
                        finalized_height: *number,
                        block_time,
                    });
                    break 'scan;
                }
            }
        }
        let last = match &expired {
            Some(absence) => absence.finalized_height,
            None => limit,
        };
        check(expired.is_some() || last == height, Error::Limit)?;
        if last == height {
            validate_finalized_tip(previous.as_deref(), &head)?;
        }
        settle_scan(exact, search, expired)
    }

    /// Classify the applied copy of the exact transaction in one block, if there is one.
    fn exact_inclusion(
        &self,
        transaction: &BoundTransaction,
        inclusion: &Inclusion,
        extrinsics: &[Json],
        events: &Json,
        expected: &[u8],
    ) -> Result<Option<ObservationReport>> {
        let copies = exact_copies(extrinsics, expected);
        if copies.is_empty() {
            return Ok(None);
        }
        let events = self.metadata.events(&hex_bytes(events)?)?;
        let Some(index) = applied_copy(&events, &copies)? else {
            return Ok(None);
        };
        self.classify_inclusion(transaction, inclusion.clone(), index, &events, expected)
            .map(Some)
    }

    /// The time that a block's ledger context has, in whole seconds. `None` when it is unreadable.
    fn block_time(&self, extrinsics: &[Json]) -> Option<Timestamp> {
        let (time, _) = self.transactions(extrinsics, None, false).ok()?;
        (time > Timestamp::from_secs(0)).then_some(time)
    }

    /// Fetch canonical blocks and their events by number. A block of another runtime is an error at
    /// its own place, because a scan can end before it.
    fn scan_blocks(&self, numbers: &[u64]) -> Result<Vec<Result<ScannedBlock>>> {
        let mut queries = Vec::new();
        for number in numbers {
            queries.push(("chain_getBlockHash".into(), json!([number])));
        }
        let hashes = self
            .rpc
            .batch(&queries)?
            .iter()
            .map(hash_text)
            .collect::<Result<Vec<_>>>()?;
        let mut queries = Vec::new();
        for hash in &hashes {
            queries.push(("chain_getBlock".into(), json!([format!("0x{hash}")])));
            queries.push((
                "state_getStorage".into(),
                json!([
                    "0x26aa394eea5630e07c48ae0c9558cef780d41e5e16056765bc8461851072c9d7",
                    format!("0x{hash}")
                ]),
            ));
            queries.push((
                "state_getStorageHash".into(),
                json!(["0x3a636f6465", format!("0x{hash}")]),
            ));
        }
        let rows = self.rpc.batch(&queries)?;
        let mut blocks = Vec::new();
        for (hash, rows) in hashes.into_iter().zip(rows.as_chunks::<3>().0) {
            let same_runtime = hash_text(&rows[2])? == self.runtime_code;
            blocks.push(check(same_runtime, Error::Metadata).map(|()| ScannedBlock {
                hash,
                block: rows[0].clone(),
                events: rows[1].clone(),
            }));
        }
        Ok(blocks)
    }

    /// Classify an applied copy of the exact transaction from its events and the block's states.
    fn classify_inclusion(
        &self,
        transaction: &BoundTransaction,
        inclusion: Inclusion,
        index: usize,
        events: &ScaleValue<u32>,
        extrinsic: &[u8],
    ) -> Result<ObservationReport> {
        let partial = check_outcome_events(transaction, events, index)?;
        let mut secondary_states = BTreeMap::new();
        for address in transaction.secondary_states().keys() {
            let state = self.contract_state_at(address, &inclusion.block_hash)?;
            secondary_states.insert(address.clone(), state);
        }
        use blake2::Digest;
        let digest = blake2::Blake2b::<blake2::digest::consts::U32>::digest(extrinsic);
        let receipt = FinalizedReceipt {
            chain: self
                .rpc
                .chain_identity(&inclusion.block_hash, &self.policy.profile)?,
            contract_state: self
                .contract_state_at(transaction.contract_address(), &inclusion.block_hash)?,
            block_hash: inclusion.block_hash,
            height: inclusion.height,
            finalized_hash: inclusion.finalized_hash,
            finalized_height: inclusion.finalized_height,
            extrinsic_hash: hex::encode(digest),
            extrinsic_index: index as u32,
            transaction_id: transaction.transaction_id().into(),
            intent_id: transaction.intent_id().into(),
            contract_address: transaction.contract_address().into(),
            event: transaction.event(),
            secondary_states,
        };
        if !partial {
            return applied_report(transaction, receipt);
        }
        let Some(entrypoint) = transaction.checkpoint_entrypoint() else {
            return Ok(ObservationReport::Outcome(OutcomeEvidence::FailedInPart {
                receipt,
                checkpoint: None,
            }));
        };
        let (segments, after_transaction) = self.replay_partial(transaction, &receipt)?;
        let partial = PartialReceipt {
            receipt,
            segments,
            entrypoint: entrypoint.to_vec(),
        };
        let classified = transaction
            .classify_partial(partial.clone(), &after_transaction)
            .map_err(|_| Error::Response)?;
        if let Observation::Partial(receipt) = classified {
            return Ok(ObservationReport::Partial(receipt));
        }
        Ok(ObservationReport::Outcome(OutcomeEvidence::FailedInPart {
            receipt: partial.receipt,
            checkpoint: Some(CheckpointEvidence {
                segments: partial.segments,
                entrypoint: partial.entrypoint,
                after_transaction,
            }),
        }))
    }

    fn contract_state_at(&self, address: &str, block_hash: &str) -> Result<Vec<u8>> {
        let bytes = hex_bytes(&self.rpc.call(
            "midnight_contractState",
            json!([address, format!("0x{block_hash}")]),
        )?)?;
        let state: onchain_runtime::state::ContractState<Db> = native_decode(&bytes)?;
        let mut canonical = Vec::new();
        serialize::tagged_serialize(&state, &mut canonical).map_err(|_| Error::State)?;
        check(canonical == bytes, Error::State)?;
        Ok(bytes)
    }

    /// The outcome event carries the transaction hash only. Replay the exact signed bytes in the
    /// canonical block to recover the segment results and the state directly after them.
    fn replay_partial(
        &self,
        transaction: &BoundTransaction,
        receipt: &FinalizedReceipt,
    ) -> Result<(BTreeMap<u16, bool>, Vec<u8>)> {
        let address = ContractAddress(HashOutput(
            hex::decode(transaction.contract_address())
                .map_err(|_| Error::Response)?
                .try_into()
                .map_err(|_| Error::Response)?,
        ));
        let mut replay = PartialReplay {
            transaction: transaction.bytes(),
            address,
            partial: true,
            result: None,
            #[cfg(test)]
            logs: None,
        };
        let mut cache = self
            .cache
            .borrow()
            .as_ref()
            .filter(|cache| cache.height < receipt.height)
            .cloned();
        self.replay_to(&receipt.block_hash, &mut cache, Some(&mut replay))?;
        replay.result.ok_or(Error::Replay)
    }

    /// Look in one block for transactions that carry the contract intent.
    fn look_for_intent(
        &self,
        inclusion: &Inclusion,
        extrinsics: &[Json],
        events: &Json,
        transaction: &BoundTransaction,
        search: &mut IntentSearch,
    ) {
        let events = match hex_bytes(events).and_then(|events| self.metadata.events(&events)) {
            Ok(events) => events,
            Err(error) => return search.note(Err(error)),
        };
        for (index, encoded) in extrinsics.iter().enumerate() {
            search.note(self.carried_intent(inclusion, index, encoded, &events, transaction));
        }
    }

    fn carried_intent(
        &self,
        inclusion: &Inclusion,
        index: usize,
        encoded: &Json,
        events: &ScaleValue<u32>,
        transaction: &BoundTransaction,
    ) -> Result<CarriedIntent> {
        let (_, native) = self.transactions(std::slice::from_ref(encoded), None, false)?;
        let [ReplayTransaction::Native(native)] = native.as_slice() else {
            // Another call or a signed extrinsic can carry an unread ledger transaction. It matters
            // only when the ledger reported an outcome for it.
            check(!took_effect(events, index)?, Error::Metadata)?;
            return Ok(CarriedIntent::No);
        };
        if !transaction.intent_is_in(&native_decode(native)?) {
            return Ok(CarriedIntent::No);
        }
        if took_effect(events, index)? {
            Ok(CarriedIntent::Applied(Box::new(OutcomeEvidence::Merged {
                transaction: hex::encode(native),
                inclusion: inclusion.clone(),
            })))
        } else {
            Ok(CarriedIntent::NotApplied)
        }
    }
}

/// One canonical block as the node returned it. Its events are still encoded.
struct ScannedBlock {
    hash: String,
    block: Json,
    events: Json,
}

/// Whether one extrinsic carries the contract intent, and whether the ledger applied it.
enum CarriedIntent {
    No,
    NotApplied,
    Applied(Box<OutcomeEvidence>),
}

/// The search for the contract intent in transactions other than an applied exact copy.
#[derive(Default)]
struct IntentSearch {
    merged: Option<OutcomeEvidence>,
    not_applied: bool,
    failure: Option<Error>,
}
impl IntentSearch {
    /// Add one extrinsic's result. An applied match is conclusive. The first failure remains
    /// otherwise, because an extrinsic that did not decode could hold the intent.
    fn note(&mut self, next: Result<CarriedIntent>) {
        match next {
            Ok(CarriedIntent::No) => {}
            Ok(CarriedIntent::NotApplied) => self.not_applied = true,
            Ok(CarriedIntent::Applied(evidence)) => self.merged = Some(*evidence),
            Err(error) => {
                self.failure.get_or_insert(error);
            }
        }
    }
}

fn block_number(header: &Json) -> Result<u64> {
    let number = header["number"].as_str().ok_or(Error::Response)?;
    u64::from_str_radix(number.trim_start_matches("0x"), 16).map_err(|_| Error::Response)
}

/// Refuse a finalized head that contradicts the snapshot this node already replayed. A node that
/// moved behind it could hide an inclusion and make a landed attempt look pending.
fn check_observed_head(known: Option<(u64, String)>, height: u64, hash: &str) -> Result<()> {
    let Some((known_height, known_hash)) = known else {
        return Ok(());
    };
    check(
        height > known_height || (height == known_height && hash == known_hash),
        Error::Replay,
    )
}

fn exact_copies(extrinsics: &[Json], expected: &[u8]) -> Vec<usize> {
    let mut copies = Vec::new();
    for (index, encoded) in extrinsics.iter().enumerate() {
        if hex_bytes(encoded).is_ok_and(|bytes| bytes == expected) {
            copies.push(index);
        }
    }
    copies
}

/// Select the copy that the ledger applied. A copy without `TxApplied` or `TxPartialSuccess`
/// changed no ledger state, so it is no inclusion, exactly as for a merged intent. Skipping it is
/// safe because the attempt stays pending: the same bytes may still be applied in a later block,
/// and ledger replay protection keeps them from being applied twice.
fn applied_copy(events: &ScaleValue<u32>, copies: &[usize]) -> Result<Option<usize>> {
    let mut applied = None;
    for &index in copies {
        if took_effect(events, index)? {
            check(applied.replace(index).is_none(), Error::Replay)?;
        }
    }
    Ok(applied)
}

/// An applied copy of the exact transaction settles the attempt. Other transactions, including
/// ones that this build cannot decode, matter only when there is no such copy. `expired` ends the
/// attempt only when every scanned extrinsic was read and none of them carries the intent.
fn settle_scan(
    exact: Option<ObservationReport>,
    search: IntentSearch,
    expired: Option<Absence>,
) -> Result<ObservationReport> {
    if let Some(report) = exact {
        return Ok(report);
    }
    if let Some(evidence) = search.merged {
        return Ok(ObservationReport::Outcome(evidence));
    }
    if let Some(error) = search.failure {
        return Err(error);
    }
    Ok(match expired {
        Some(absence) if !search.not_applied => {
            ObservationReport::Outcome(OutcomeEvidence::Expired { absence })
        }
        _ => ObservationReport::Pending,
    })
}

/// Check the pallet events of an applied transaction. Returns whether it succeeded only in part.
fn check_outcome_events(
    transaction: &BoundTransaction,
    events: &ScaleValue<u32>,
    index: usize,
) -> Result<bool> {
    let mut partial = None;
    let mut contract = transaction.contract_event_counts();
    for event in midnight_events(events, index)? {
        let (name, _) = variant(event)?;
        if name == "TxRejected" {
            return Err(Error::Replay);
        }
        if !matches!(
            name,
            "TxApplied" | "TxPartialSuccess" | "ContractCall" | "ContractDeploy"
        ) {
            continue;
        }
        let tx_hash = scale_bytes(field(event, "tx_hash").ok_or(Error::Metadata)?)?;
        check(
            hex::encode(tx_hash) == transaction.transaction_id(),
            Error::Response,
        )?;
        if matches!(name, "TxApplied" | "TxPartialSuccess") {
            check(
                partial.replace(name == "TxPartialSuccess").is_none(),
                Error::Replay,
            )?;
            continue;
        }
        let expected_event = match transaction.event() {
            crate::client::ContractEvent::Deploy => "ContractDeploy",
            crate::client::ContractEvent::Call => "ContractCall",
            crate::client::ContractEvent::Maintain => return Err(Error::Replay),
        };
        check(name == expected_event, Error::Response)?;
        let address: coin_structure::contract::ContractAddress = native_decode(&scale_bytes(
            field(event, "contract_address").ok_or(Error::Metadata)?,
        )?)?;
        let count = contract
            .get_mut(&hex::encode(address.0.0))
            .filter(|count| **count > 0)
            .ok_or(Error::Response)?;
        *count -= 1;
    }
    let partial = partial.ok_or(Error::Replay)?;
    if !partial {
        check(contract.values().all(|&count| count == 0), Error::Replay)?;
    }
    Ok(partial)
}

/// Whether the ledger applied at least the guaranteed part of an extrinsic's transaction.
fn took_effect(events: &ScaleValue<u32>, index: usize) -> Result<bool> {
    for event in midnight_events(events, index)? {
        if matches!(variant(event)?.0, "TxApplied" | "TxPartialSuccess") {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The Midnight pallet's events for one extrinsic of a block.
fn midnight_events(events: &ScaleValue<u32>, index: usize) -> Result<Vec<&ScaleValue<u32>>> {
    let ValueDef::Composite(rows) = &events.value else {
        return Err(Error::Metadata);
    };
    let mut found = Vec::new();
    for row in rows.values() {
        let (phase_name, phase_fields) = variant(field(row, "phase").ok_or(Error::Metadata)?)?;
        if phase_name != "ApplyExtrinsic"
            || phase_fields.values().next().and_then(ScaleValue::as_u128) != Some(index as u128)
        {
            continue;
        }
        let (pallet, nested) = variant(field(row, "event").ok_or(Error::Metadata)?)?;
        if pallet == "Midnight" {
            found.push(nested.values().next().ok_or(Error::Metadata)?);
        }
    }
    Ok(found)
}

fn validate_parent(previous: Option<&str>, parent: &str) -> Result<()> {
    check(previous.is_none_or(|hash| hash == parent), Error::Replay)
}
fn validate_finalized_tip(last: Option<&str>, finalized: &str) -> Result<()> {
    check(last.is_none_or(|hash| hash == finalized), Error::Replay)
}
fn cache_matches(cache: &ReplayCache, snapshot: &Snapshot) -> bool {
    cache.hash == snapshot.finalized_hash
        && cache.height == snapshot.height
        && cache.state == snapshot.state
        && cache.block.tblock == snapshot.block.tblock
        && cache.block.tblock_err == snapshot.block.tblock_err
        && cache.block.parent_block_hash == snapshot.block.parent_block_hash
        && cache.block.last_block_time == snapshot.block.last_block_time
}

// Pool refusal after an unknown broadcast does not establish absence of ledger effects.
fn pool_submission(
    code: Option<i64>,
    observe: impl FnOnce() -> Result<Observation>,
) -> crate::client::Submission {
    let landed = || {
        matches!(
            observe(),
            Ok(Observation::Finalized(_) | Observation::Partial(_))
        )
    };
    if code == Some(1013) || (matches!(code, Some(1010..=1016)) && landed()) {
        crate::client::Submission::Broadcast
    } else {
        crate::client::Submission::Uncertain
    }
}

impl crate::client::ChainAdapter for Node {
    async fn snapshot(&self) -> std::result::Result<Snapshot, crate::client::HostFailure> {
        self.sync().map_err(|_| crate::client::HostFailure)
    }
    async fn submit(
        &self,
        transaction: &crate::client::BoundTransaction,
    ) -> std::result::Result<crate::client::Submission, crate::client::HostFailure> {
        use crate::client::{HostFailure, Submission};
        let at = hash_text(
            &self
                .rpc
                .call("chain_getFinalizedHead", json!([]))
                .map_err(|_| HostFailure)?,
        )
        .map_err(|_| HostFailure)?;
        self.policy
            .check(
                &self
                    .rpc
                    .chain_identity(&at, &self.policy.profile)
                    .map_err(|_| HostFailure)?,
            )
            .map_err(|_| HostFailure)?;
        self.check_runtime(&at).map_err(|_| HostFailure)?;
        let metadata = self.rpc.metadata(&at).map_err(|_| HostFailure)?;
        let extrinsic = metadata
            .extrinsic(transaction.bytes())
            .map_err(|_| HostFailure)?;
        let response = match self.rpc.send(&json!({"jsonrpc":"2.0","id":1,"method":"author_submitExtrinsic","params":[format!("0x{}",hex::encode(&extrinsic))]})) { Ok(response) => response, Err(_) => return Ok(Submission::Uncertain) };
        if response["id"] != 1 || response["jsonrpc"] != "2.0" {
            return Ok(Submission::Uncertain);
        }
        if let Some(error) = response.get("error") {
            let code = error["code"].as_i64();
            return Ok(pool_submission(code, || {
                self.finalized_observation(transaction)
            }));
        }
        use blake2::Digest;
        let expected = hex::encode(blake2::Blake2b::<blake2::digest::consts::U32>::digest(
            &extrinsic,
        ));
        if hash_text(&response["result"]).ok().as_deref() == Some(expected.as_str()) {
            Ok(Submission::Broadcast)
        } else {
            Ok(Submission::Uncertain)
        }
    }
    async fn observe(
        &self,
        transaction: &crate::client::BoundTransaction,
    ) -> std::result::Result<crate::client::Observation, crate::client::HostFailure> {
        self.finalized_observation(transaction)
            .map_err(|_| crate::client::HostFailure)
    }
}

/// Every other receipt check has already passed when only a contract state differs, and the
/// transaction applied in full. The node reads each state at the end of the block, after any later
/// transaction in it.
fn applied_report(
    transaction: &BoundTransaction,
    receipt: FinalizedReceipt,
) -> Result<ObservationReport> {
    match transaction.check_receipt_detailed(&receipt) {
        Ok(()) => Ok(ObservationReport::Finalized(receipt)),
        Err(ReceiptCheckReason::PrimaryState | ReceiptCheckReason::SecondaryState) => {
            Ok(ObservationReport::Outcome(OutcomeEvidence::Superseded {
                receipt,
            }))
        }
        Err(reason) => Err(Error::ReceiptRejected(reason)),
    }
}

pub struct DevelopmentFunding<'a> {
    node: &'a Node,
    material: &'a crate::funding::DustMaterial,
    parameters: &'a crate::proof::TrustedParameters,
    policy: crate::funding::FeePolicy,
    rng: RefCell<Option<rand::rngs::StdRng>>,
    shielded: Option<shielded_call::ProvedOffers>,
}
impl<'a> DevelopmentFunding<'a> {
    pub fn new(
        node: &'a Node,
        material: &'a crate::funding::DustMaterial,
        parameters: &'a crate::proof::TrustedParameters,
        policy: crate::funding::FeePolicy,
        rng: rand::rngs::StdRng,
    ) -> Self {
        Self {
            node,
            material,
            parameters,
            policy,
            rng: RefCell::new(Some(rng)),
            shielded: None,
        }
    }
}
impl crate::client::FundingAdapter for DevelopmentFunding<'_> {
    async fn fund(
        &self,
        contract: &crate::proof::ProvedNativeIntent,
        snapshot: &Snapshot,
        policy: &NetworkPolicy,
    ) -> std::result::Result<crate::funding::UnsealedTransaction, crate::client::HostFailure> {
        use crate::client::HostFailure;
        policy.check(&snapshot.chain).map_err(|_| HostFailure)?;
        if *policy != self.node.policy {
            return Err(HostFailure);
        }
        let settle_mint = contract.guaranteed_unshielded_offer.is_some();
        if settle_mint {
            if self.shielded.is_some() {
                return Err(HostFailure);
            }
            crate::unshielded_mint::validate_user_output_offer(contract)
                .map_err(|_| HostFailure)?;
        }
        let state = {
            let cache = self.node.cache.borrow();
            let cache = cache.as_ref().ok_or(HostFailure)?;
            if !cache_matches(cache, snapshot) {
                return Err(HostFailure);
            }
            cache.dust.clone()
        };
        let secret = self
            .node
            .dust_secret
            .borrow()
            .as_ref()
            .ok_or(HostFailure)?
            .clone();
        let rng = self.rng.borrow_mut().take().ok_or(HostFailure)?;
        let wallet = crate::funding::DustFunding::new(secret, state);
        let funded = if let Some(shielded) = &self.shielded {
            wallet
                .fund_shielded_offers(
                    contract,
                    shielded.offers.clone(),
                    shielded.randomness,
                    &policy.network_id,
                    &snapshot.state.parameters,
                    self.material,
                    self.parameters,
                    snapshot.block.tblock,
                    self.policy,
                    rng,
                )
                .await
        } else if settle_mint {
            wallet
                .fund_unshielded_mint(
                    contract,
                    &policy.network_id,
                    &snapshot.state.parameters,
                    self.material,
                    self.parameters,
                    snapshot.block.tblock,
                    self.policy,
                    rng,
                )
                .await
        } else {
            wallet
                .fund(
                    contract,
                    &policy.network_id,
                    &snapshot.state.parameters,
                    self.material,
                    self.parameters,
                    snapshot.block.tblock,
                    self.policy,
                    rng,
                )
                .await
        }
        .map_err(|_| HostFailure)?;
        Ok(funded.native().clone())
    }

    async fn fund_unshielded_caller(
        &self,
        contract: &crate::proof::ProvedNativeIntent,
        snapshot: &Snapshot,
        policy: &NetworkPolicy,
    ) -> std::result::Result<crate::funding::UnsealedTransaction, crate::client::HostFailure> {
        use crate::client::HostFailure;

        if self.shielded.is_some() {
            return Err(HostFailure);
        }
        policy.check(&snapshot.chain).map_err(|_| HostFailure)?;
        if *policy != self.node.policy {
            return Err(HostFailure);
        }
        crate::unshielded_caller::validate_guaranteed_caller_offer(snapshot, contract)
            .map_err(|_| HostFailure)?;
        let state = {
            let cache = self.node.cache.borrow();
            let cache = cache.as_ref().ok_or(HostFailure)?;
            if !cache_matches(cache, snapshot) {
                return Err(HostFailure);
            }
            cache.dust.clone()
        };
        let secret = self
            .node
            .dust_secret
            .borrow()
            .as_ref()
            .ok_or(HostFailure)?
            .clone();
        let rng = self.rng.borrow_mut().take().ok_or(HostFailure)?;
        let wallet = crate::funding::DustFunding::new(secret, state);
        let funded = wallet
            .fund_unshielded_caller(
                contract,
                snapshot,
                &policy.network_id,
                &snapshot.state.parameters,
                self.material,
                self.parameters,
                snapshot.block.tblock,
                self.policy,
                rng,
            )
            .await
            .map_err(|_| HostFailure)?;
        Ok(funded.native().clone())
    }
}
/// The caller supplies an explicit approval function and a fresh entropy owner.
pub struct ExplicitSeal<F> {
    approve: F,
    rng: RefCell<Option<rand::rngs::StdRng>>,
    unshielded_caller_key: Option<ledger::structure::SigningKey>,
}
impl<F> ExplicitSeal<F> {
    pub fn new(approve: F, rng: rand::rngs::StdRng) -> Self {
        Self {
            approve,
            rng: RefCell::new(Some(rng)),
            unshielded_caller_key: None,
        }
    }

    /// Opt in to signing the snapshot-checked contract caller offer after approval.
    pub fn with_unshielded_caller_key(mut self, key: ledger::structure::SigningKey) -> Self {
        self.unshielded_caller_key = Some(key);
        self
    }
}

fn sign_guaranteed_caller_offer(
    transaction: &mut crate::funding::UnsealedTransaction,
    snapshot: &Snapshot,
    key: &ledger::structure::SigningKey,
    rng: &mut rand::rngs::StdRng,
) -> std::result::Result<(), crate::client::HostFailure> {
    use crate::funding::CONTRACT_SEGMENT;
    use ledger::structure::Transaction;

    let Transaction::Standard(standard) = transaction else {
        return Err(crate::client::HostFailure);
    };
    let mut contract = (*standard
        .intents
        .get(&CONTRACT_SEGMENT)
        .ok_or(crate::client::HostFailure)?)
    .clone();
    crate::unshielded_caller::validate_guaranteed_caller_offer(snapshot, &contract)
        .map_err(|_| crate::client::HostFailure)?;
    let signature_count = contract
        .guaranteed_unshielded_offer
        .as_deref()
        .ok_or(crate::client::HostFailure)?
        .inputs
        .len();
    let signing_keys = vec![key.clone(); signature_count];
    contract = contract
        .sign(rng, CONTRACT_SEGMENT, &signing_keys, &[], &[])
        .map_err(|_| crate::client::HostFailure)?;
    standard.intents = standard.intents.insert(CONTRACT_SEGMENT, contract);
    Ok(())
}

impl<F: Fn(&crate::funding::UnsealedTransaction, &NetworkPolicy) -> bool>
    crate::client::SigningAdapter for ExplicitSeal<F>
{
    async fn approve_and_sign(
        &self,
        transaction: &crate::funding::UnsealedTransaction,
        snapshot: &Snapshot,
        policy: &NetworkPolicy,
    ) -> std::result::Result<crate::funding::SealedTransaction, crate::client::HostFailure> {
        policy
            .check(&snapshot.chain)
            .map_err(|_| crate::client::HostFailure)?;
        if !(self.approve)(transaction, policy) {
            return Err(crate::client::HostFailure);
        }
        let mut rng = self
            .rng
            .borrow_mut()
            .take()
            .ok_or(crate::client::HostFailure)?;
        let mut transaction = transaction.clone();
        if let Some(key) = &self.unshielded_caller_key {
            sign_guaranteed_caller_offer(&mut transaction, snapshot, key, &mut rng)?;
        }
        Ok(transaction.seal(rng))
    }
}
