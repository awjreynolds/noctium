use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
use noctium_runtime::Db;
use noctium_runtime::native_ffi::{MAX_BYTES, MAX_CONTRACT_STATE_BYTES};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use serialize::{tagged_deserialize, tagged_serialize};
use storage::{arena::Sp, storage::HashMap};

const RAW_VALUE_BYTES: usize = 1_048_576;
const MAX_COMPRESSED_RAW_CHUNK: usize = 32_700;

fn compressed_chunk(raw: &[u8]) -> StateValue<Db> {
    let mut atom = raw.to_vec();
    if !atom.is_empty() {
        atom.push(1);
    }
    let value = AlignedValue::new(
        FabValue(vec![ValueAtom::from(atom.as_slice())]),
        Alignment::singleton(AlignmentAtom::Compress),
    )
    .expect("chunk fits the pinned FAB Compress atom limit");
    StateValue::Cell(Sp::new(value))
}

#[test]
fn representative_one_mib_opaque_state_fits_dedicated_state_limit() {
    let raw: Vec<u8> = (0..RAW_VALUE_BYTES)
        .map(|index| (index % 251) as u8)
        .collect();
    let mut pages = HashMap::new();
    for (index, chunk) in raw.chunks(MAX_COMPRESSED_RAW_CHUNK).enumerate() {
        pages = pages.insert(AlignedValue::from(index as u64), compressed_chunk(chunk))
    }
    let slots = vec![
        StateValue::Cell(Sp::new(AlignedValue::from(3u64))),
        StateValue::Map(pages),
        StateValue::Cell(Sp::new(AlignedValue::from(1u64))),
    ];

    let contract = ContractState::<Db> {
        data: ChargedState::new(StateValue::Array(slots.into())),
        ..Default::default()
    };
    let mut tagged = Vec::new();
    tagged_serialize(&contract, &mut tagged).expect("tagged state encoding");

    eprintln!("tagged one MiB OpaqueBytes state: {} bytes", tagged.len());
    assert!(
        tagged.len() > MAX_BYTES,
        "measured state: {} bytes",
        tagged.len()
    );
    assert!(
        tagged.len() <= MAX_CONTRACT_STATE_BYTES,
        "measured 1 MiB raw state with metadata: {} bytes exceeds dedicated cap {}",
        tagged.len(),
        MAX_CONTRACT_STATE_BYTES
    );
    let mut remaining = tagged.as_slice();
    let decoded: ContractState<Db> =
        tagged_deserialize(&mut remaining).expect("tagged state round trip");
    assert!(remaining.is_empty());
    let mut reencoded = Vec::new();
    tagged_serialize(&decoded, &mut reencoded).expect("canonical state re-encoding");
    assert_eq!(reencoded, tagged);
}
