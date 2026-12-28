//! A loopback JSON-RPC node with scripted finalized blocks and synthetic runtime metadata.
use crate::client::BoundTransaction;
use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;
use frame_metadata::{
    RuntimeMetadata, RuntimeMetadataPrefixed,
    v16::{
        CustomMetadata, EnumDeprecationInfo, ExtrinsicMetadata, ItemDeprecationInfo, OuterEnums,
        PalletCallMetadata, PalletEventMetadata, PalletMetadata, PalletStorageMetadata,
        RuntimeMetadataV16, StorageEntryMetadata, StorageEntryModifier, StorageEntryType,
    },
};
use parity_scale_codec::Encode;
use scale_info::{TypeInfo, meta_type};
use serde_json::{Value as Json, json};
use std::{
    collections::BTreeMap,
    io::{BufRead, BufReader, Read, Write},
    net::{TcpListener, TcpStream},
    sync::{Arc, Mutex},
};

/// The height after which the fixture transactions can land.
pub(crate) const AFTER: u64 = 20;
const CODE: u8 = 0xc0;

#[derive(Clone, Encode, TypeInfo)]
struct TransactionDetails {
    tx_hash: [u8; 32],
}
#[derive(Clone, Encode, TypeInfo)]
struct ContractDetails {
    tx_hash: [u8; 32],
    contract_address: Vec<u8>,
}
#[derive(Clone, Encode, TypeInfo)]
enum MidnightEvent {
    TxApplied(TransactionDetails),
    TxPartialSuccess(TransactionDetails),
    #[allow(dead_code, reason = "the adapter requires this event in the metadata")]
    ContractCall(ContractDetails),
    ContractDeploy(ContractDetails),
}
#[derive(Clone, Encode, TypeInfo)]
enum RuntimeEvent {
    #[codec(index = 5)]
    Midnight(MidnightEvent),
}
#[derive(Clone, Encode, TypeInfo)]
enum EventPhase {
    ApplyExtrinsic(u32),
}
#[derive(Clone, Encode, TypeInfo)]
struct EventRecord {
    phase: EventPhase,
    event: RuntimeEvent,
    topics: Vec<[u8; 32]>,
}
#[allow(
    non_camel_case_types,
    reason = "the runtime metadata uses these call names"
)]
#[derive(Encode, TypeInfo)]
enum TimestampCall {
    set {
        #[codec(compact)]
        now: u64,
    },
}
#[allow(
    non_camel_case_types,
    reason = "the runtime metadata uses these call names"
)]
#[derive(Encode, TypeInfo)]
enum MidnightCall {
    send_mn_transaction {
        midnight_tx: Vec<u8>,
    },
    /// A call of a later runtime that also carries a ledger transaction.
    send_wrapped {
        inner: Vec<u8>,
    },
}
#[derive(Encode, TypeInfo)]
enum RuntimeCall {
    #[codec(index = 1)]
    Timestamp(TimestampCall),
    #[codec(index = 5)]
    Midnight(MidnightCall),
}

fn pallet(name: &'static str, index: u8) -> PalletMetadata {
    PalletMetadata {
        name,
        storage: None,
        calls: None,
        event: None,
        constants: vec![],
        error: None,
        associated_types: vec![],
        view_functions: vec![],
        index,
        docs: vec![],
        deprecation_info: ItemDeprecationInfo::NotDeprecated,
    }
}

fn metadata() -> Vec<u8> {
    let events = StorageEntryMetadata {
        name: "Events",
        modifier: StorageEntryModifier::Default,
        ty: StorageEntryType::Plain(meta_type::<Vec<EventRecord>>()),
        default: vec![0],
        docs: vec![],
        deprecation_info: ItemDeprecationInfo::NotDeprecated,
    };
    let system = PalletMetadata {
        storage: Some(PalletStorageMetadata {
            prefix: "System",
            entries: vec![events],
        }),
        ..pallet("System", 0)
    };
    let midnight = PalletMetadata {
        calls: Some(PalletCallMetadata {
            ty: meta_type::<MidnightCall>(),
            deprecation_info: EnumDeprecationInfo::nothing_deprecated(),
        }),
        event: Some(PalletEventMetadata {
            ty: meta_type::<MidnightEvent>(),
            deprecation_info: EnumDeprecationInfo::nothing_deprecated(),
        }),
        ..pallet("Midnight", 5)
    };
    let extrinsic = ExtrinsicMetadata {
        versions: vec![4],
        address_ty: meta_type::<()>(),
        call_ty: meta_type::<RuntimeCall>(),
        signature_ty: meta_type::<()>(),
        transaction_extensions_by_version: BTreeMap::new(),
        transaction_extensions: vec![],
    };
    let native = RuntimeMetadataV16::new(
        vec![system, midnight],
        extrinsic,
        vec![],
        OuterEnums {
            call_enum_ty: meta_type::<RuntimeCall>(),
            event_enum_ty: meta_type::<RuntimeEvent>(),
            error_enum_ty: meta_type::<()>(),
        },
        CustomMetadata {
            map: BTreeMap::new(),
        },
    );
    let prefixed =
        RuntimeMetadataPrefixed(frame_metadata::META_RESERVED, RuntimeMetadata::V16(native));
    Some(prefixed.encode()).encode()
}

/// What the ledger did with one extrinsic.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Outcome {
    None,
    Applied,
    Partial,
}

#[derive(Clone, Default)]
pub(crate) struct Block {
    extrinsics: Vec<Vec<u8>>,
    events: Vec<EventRecord>,
    unreadable_events: bool,
}
fn unsigned(call: RuntimeCall) -> Vec<u8> {
    let mut body = vec![4];
    call.encode_to(&mut body);
    body.encode()
}
impl Block {
    /// A block with only its time inherent.
    pub(crate) fn at_millis(now: u64) -> Self {
        Self::default().with(unsigned(RuntimeCall::Timestamp(TimestampCall::set { now })))
    }
    pub(crate) fn at(seconds: u64) -> Self {
        Self::at_millis(seconds * 1000)
    }
    pub(crate) fn with(mut self, extrinsic: Vec<u8>) -> Self {
        self.extrinsics.push(extrinsic);
        self
    }
    pub(crate) fn with_native(self, bytes: &[u8]) -> Self {
        let midnight_tx = bytes.to_vec();
        let call = MidnightCall::send_mn_transaction { midnight_tx };
        self.with(unsigned(RuntimeCall::Midnight(call)))
    }
    /// Another call that carries a ledger transaction, which this build does not read.
    pub(crate) fn with_wrapped(self, bytes: &[u8]) -> Self {
        let inner = bytes.to_vec();
        self.with(unsigned(RuntimeCall::Midnight(
            MidnightCall::send_wrapped { inner },
        )))
    }
    /// An extrinsic whose version byte says that it is signed.
    pub(crate) fn with_signed(self) -> Self {
        self.with(vec![0x84_u8, 1, 2, 3].encode())
    }
    /// A block whose events this build cannot decode.
    pub(crate) fn with_unreadable_events(mut self) -> Self {
        self.unreadable_events = true;
        self
    }
    fn encoded_events(&self) -> Vec<u8> {
        if self.unreadable_events {
            vec![0xff]
        } else {
            self.events.encode()
        }
    }
    fn event(&mut self, event: MidnightEvent) {
        let index = u32::try_from(self.extrinsics.len()).unwrap() - 1;
        self.events.push(EventRecord {
            phase: EventPhase::ApplyExtrinsic(index),
            event: RuntimeEvent::Midnight(event),
            topics: vec![],
        });
    }
    /// The ledger outcome of the last extrinsic.
    pub(crate) fn outcome(mut self, tx_hash: [u8; 32], outcome: Outcome) -> Self {
        let details = TransactionDetails { tx_hash };
        match outcome {
            Outcome::None => {}
            Outcome::Applied => self.event(MidnightEvent::TxApplied(details)),
            Outcome::Partial => self.event(MidnightEvent::TxPartialSuccess(details)),
        }
        self
    }
    /// The bound deployment as the last extrinsic, with its ledger outcome.
    pub(crate) fn with_deployment(self, transaction: &BoundTransaction, outcome: Outcome) -> Self {
        let hash = |text: &str| <[u8; 32]>::try_from(hex::decode(text).unwrap()).unwrap();
        let tx_hash = hash(transaction.transaction_id());
        let mut block = self
            .with_native(transaction.bytes())
            .outcome(tx_hash, outcome);
        if outcome == Outcome::Applied {
            let address = ContractAddress(HashOutput(hash(transaction.contract_address())));
            let mut contract_address = Vec::new();
            serialize::tagged_serialize(&address, &mut contract_address).unwrap();
            block.event(MidnightEvent::ContractDeploy(ContractDetails {
                tx_hash,
                contract_address,
            }));
        }
        block
    }
}

/// The finalized chain that the stub serves. Block 21 is `blocks[0]`.
#[derive(Clone, Default)]
pub(crate) struct Chain {
    pub(crate) genesis: String,
    pub(crate) blocks: Vec<Option<Block>>,
    /// The contract state at the end of every block.
    pub(crate) state: Vec<u8>,
    /// The first block of a later runtime version.
    pub(crate) upgraded_at: Option<u64>,
    /// The runtime has other code under the same version.
    pub(crate) recoded: bool,
    /// The node names another finalized head than its canonical block at that height.
    pub(crate) forked_head: bool,
    /// The error code with which the pool refuses every transaction.
    pub(crate) refusal: i64,
    /// How many HTTP requests the node answered. A batch is one request.
    pub(crate) requests: usize,
}
/// Marks the hash of a forked block. The low bits still hold its number.
const FORK: u64 = 1 << 48;
impl Chain {
    fn hash(&self, number: u64) -> String {
        if number == 0 {
            self.genesis.clone()
        } else {
            format!("{number:064x}")
        }
    }
    fn head(&self) -> u64 {
        AFTER + self.blocks.len() as u64
    }
    fn number(at: &Json) -> u64 {
        let hash = at.as_str().unwrap().trim_start_matches("0x");
        u64::from_str_radix(hash, 16).unwrap() & !FORK
    }
    fn header(&self, number: u64) -> Json {
        json!({"number": format!("0x{number:x}"), "parentHash": self.hash(number - 1)})
    }
    fn block(&self, number: u64) -> Option<&Block> {
        let index = usize::try_from(number.checked_sub(AFTER + 1)?).unwrap();
        self.blocks.get(index)?.as_ref()
    }
    fn upgraded(&self, at: &Json) -> u8 {
        self.upgraded_at
            .is_some_and(|first| Self::number(at) >= first)
            .into()
    }
    /// The RPC result, or `None` for an RPC error.
    fn answer(&self, method: &str, params: &Json) -> Option<Json> {
        let bytes = |bytes: &[u8]| json!(format!("0x{}", hex::encode(bytes)));
        Some(match method {
            "chain_getFinalizedHead" if self.forked_head => {
                json!(format!("{:064x}", self.head() | FORK))
            }
            "chain_getFinalizedHead" => json!(self.hash(self.head())),
            "chain_getBlockHash" => json!(self.hash(params[0].as_u64()?)),
            "state_getRuntimeVersion" => {
                let version = 3_000_000 + u32::from(self.upgraded(&params[0]));
                json!({"specName": "midnight", "specVersion": version, "transactionVersion": 4})
            }
            "state_call" if params[0] == "MidnightRuntimeApi_get_network_id" => {
                bytes(&"undeployed".encode())
            }
            "state_call" => bytes(&metadata()),
            "state_getStorageHash" => {
                let changed = self.upgraded(&params[1]) + 2 * u8::from(self.recoded);
                bytes(&[CODE + changed; 32])
            }
            "chain_getHeader" => self.header(Self::number(&params[0])),
            "chain_getBlock" => {
                let number = Self::number(&params[0]);
                let extrinsics = self.block(number)?.extrinsics.iter();
                let extrinsics = extrinsics.map(|value| bytes(value)).collect::<Vec<_>>();
                json!({"block": {"header": self.header(number), "extrinsics": extrinsics}})
            }
            "state_getStorage" => bytes(&self.block(Self::number(&params[1]))?.encoded_events()),
            "midnight_contractState" => bytes(&self.state),
            // The pool refuses every transaction.
            "author_submitExtrinsic" => return None,
            _ => panic!("unexpected RPC method {method}"),
        })
    }
    fn reply(&self, call: &Json) -> Json {
        match self.answer(call["method"].as_str().unwrap(), &call["params"]) {
            Some(result) => json!({"jsonrpc": "2.0", "id": call["id"], "result": result}),
            None => json!({"jsonrpc": "2.0", "id": call["id"], "error": {"code": self.refusal}}),
        }
    }
}

/// Serve `chain` until the process ends. Later changes to it apply to later requests.
pub(crate) fn serve(chain: Arc<Mutex<Chain>>) -> String {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let endpoint = format!("http://{}", listener.local_addr().unwrap());
    std::thread::spawn(move || {
        for stream in listener.incoming() {
            respond(stream.unwrap(), &chain);
        }
    });
    endpoint
}
fn respond(stream: TcpStream, chain: &Mutex<Chain>) {
    let mut reader = BufReader::new(stream);
    let mut length = 0;
    loop {
        let mut line = String::new();
        reader.read_line(&mut line).unwrap();
        let line = line.trim().to_ascii_lowercase();
        if line.is_empty() {
            break;
        }
        if let Some(value) = line.strip_prefix("content-length:") {
            length = value.trim().parse().unwrap();
        }
    }
    let mut body = vec![0; length];
    reader.read_exact(&mut body).unwrap();
    let request: Json = serde_json::from_slice(&body).unwrap();
    let chain = {
        let mut chain = chain.lock().unwrap();
        chain.requests += 1;
        chain.clone()
    };
    let reply = match request.as_array() {
        Some(calls) => calls.iter().map(|call| chain.reply(call)).collect(),
        None => chain.reply(&request),
    };
    let reply = serde_json::to_vec(&reply).unwrap();
    let mut stream = reader.into_inner();
    let head = format!(
        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        reply.len()
    );
    stream.write_all(head.as_bytes()).unwrap();
    stream.write_all(&reply).unwrap();
}
