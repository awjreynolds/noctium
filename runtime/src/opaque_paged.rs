//! Versioned 330 physical storage for a bounded, 33-page OpaqueBytes upload.
//!
//! This is a state transformer, not a ledger upload transaction. The source
//! cell's published Field equals the Compress field of Noctium's suffix-01-v1
//! encoded bytes. Compact's raw-byte Compress transcript is a different value.
use crate::{Db, Plan, Value, decode_state_cell, field_value, stored_opaque_bytes};
use anyhow::{Result, anyhow, bail, ensure};
use base_crypto::{
    cost_model::RunningCost,
    fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue},
};
use ledger::structure::LedgerParameters;
use onchain_runtime::state::{ChargedState, StateValue};
use storage::{arena::Sp, storage::HashMap};
use transient_crypto::{curve::Fr, fab::AlignedValueExt, hash::transient_commit};

const VERSION: u64 = 0x4e4f435450473302;
const HEADER_KEY: u64 = 1;
const PAGE_ZERO_KEY: u64 = 2;
const ACTIVE: u64 = 0;
const FINAL: u64 = 1;
// 32,674 is 1,054 complete 31-byte chunks and leaves room for the encoded
// cell framing under the 32 KiB serialized-cell bound. Pages arrive from high
// byte offsets toward low offsets so future transcript continuations can hash
// in the same direction as Ledger's reverse 31-byte field encoding.
const MAX_UPLOAD_BYTES: usize = 1_048_576;
const MAX_PAGE_BYTES: usize = 32_674;
const MAX_PAGES: usize = MAX_UPLOAD_BYTES.div_ceil(MAX_PAGE_BYTES);

fn page_count(length: usize) -> usize {
    length.div_ceil(MAX_PAGE_BYTES)
}

fn expected_page_len(length: usize, index: usize) -> Result<usize> {
    let count = page_count(length);
    ensure!(index < count, "paged opaque page index out of range");
    if index + 1 < count {
        Ok(MAX_PAGE_BYTES)
    } else {
        Ok(length - MAX_PAGE_BYTES * (count - 1))
    }
}

fn key(number: u64) -> AlignedValue {
    field_value(Fr::from(number))
}
fn field_cell(value: Fr) -> StateValue<Db> {
    StateValue::Cell(Sp::new(field_value(value)))
}

fn cell_field(value: &StateValue<Db>) -> Result<Fr> {
    let StateValue::Cell(cell) = value else {
        bail!("paged opaque metadata is not a Cell")
    };
    ensure!(
        cell.alignment == Alignment::singleton(AlignmentAtom::Field),
        "paged opaque metadata is not Field aligned"
    );
    ensure!(
        cell.value.0.len() == 1,
        "paged opaque metadata has wrong atom count"
    );
    let mut fields = Vec::new();
    cell.value_only_field_repr(&mut fields);
    ensure!(
        fields.len() == 1,
        "paged opaque metadata has wrong field count"
    );
    Ok(fields[0])
}

fn cell_transcript(value: &StateValue<Db>) -> Result<Fr> {
    let StateValue::Cell(cell) = value else {
        bail!("paged opaque source is not a Cell")
    };
    ensure!(
        cell.value.0.len() == 1,
        "paged opaque source has wrong atom count"
    );
    ensure!(
        cell.alignment == Alignment::singleton(AlignmentAtom::Field)
            || cell.alignment == Alignment::singleton(AlignmentAtom::Compress),
        "paged opaque source has wrong alignment"
    );
    let mut fields = Vec::new();
    cell.value_only_field_repr(&mut fields);
    ensure!(
        fields.len() == 1,
        "paged opaque source has wrong field count"
    );
    Ok(fields[0])
}

fn number(value: Fr) -> Result<usize> {
    let bytes = value.as_le_bytes();
    ensure!(
        bytes[8..].iter().all(|byte| *byte == 0),
        "paged opaque metadata number overflow"
    );
    usize::try_from(u64::from_le_bytes(bytes[..8].try_into()?)).map_err(Into::into)
}

#[derive(Clone)]
struct Header {
    session: Fr,
    slot: usize,
    length: usize,
    old_root: Fr,
    expected_root: Fr,
    page_count: usize,
    status: usize,
}

impl Header {
    fn encode(&self) -> StateValue<Db> {
        StateValue::Array(
            vec![
                field_cell(self.session),
                field_cell(Fr::from(self.slot as u64)),
                field_cell(Fr::from(self.length as u64)),
                field_cell(self.old_root),
                field_cell(self.expected_root),
                field_cell(Fr::from(self.page_count as u64)),
                field_cell(Fr::from(self.status as u64)),
            ]
            .into_iter()
            .collect(),
        )
    }

    fn decode(value: &StateValue<Db>) -> Result<Self> {
        let StateValue::Array(fields) = value else {
            bail!("paged opaque header is not an Array")
        };
        ensure!(fields.len() == 7, "paged opaque header width mismatch");
        let get = |index| {
            fields
                .get(index)
                .ok_or_else(|| anyhow!("paged opaque header missing field"))
                .and_then(cell_field)
        };
        let header = Self {
            session: get(0)?,
            slot: number(get(1)?)?,
            length: number(get(2)?)?,
            old_root: get(3)?,
            expected_root: get(4)?,
            page_count: number(get(5)?)?,
            status: number(get(6)?)?,
        };
        ensure!(
            header.session != Fr::from(0u64),
            "paged opaque session is zero"
        );
        ensure!(
            (1..=MAX_UPLOAD_BYTES).contains(&header.length),
            "paged opaque length out of range"
        );
        ensure!(
            header.page_count <= page_count(header.length),
            "paged opaque page count out of range"
        );
        ensure!(
            header.page_count <= MAX_PAGES,
            "paged opaque page count exceeds native limit"
        );
        ensure!(
            header.status <= FINAL as usize,
            "paged opaque status out of range"
        );
        Ok(header)
    }
}

fn sidecar<'a>(
    state: &'a ChargedState<Db>,
    declared_slots: usize,
) -> Result<&'a HashMap<AlignedValue, StateValue<Db>, Db>> {
    let StateValue::Array(root) = state.get_ref() else {
        bail!("paged opaque state lacks root Array")
    };
    ensure!(
        root.len() == declared_slots + 1,
        "paged opaque root shape mismatch"
    );
    let Some(StateValue::Map(map)) = root.get(declared_slots) else {
        bail!("paged opaque sidecar is not a Map")
    };
    let version = map
        .get(&key(0))
        .ok_or_else(|| anyhow!("paged opaque sidecar lacks version"))?;
    ensure!(
        cell_field(&version)? == Fr::from(VERSION),
        "paged opaque sidecar version mismatch"
    );
    Ok(map)
}

fn header(map: &HashMap<AlignedValue, StateValue<Db>, Db>) -> Result<Option<Header>> {
    map.get(&key(HEADER_KEY))
        .map(|value| Header::decode(&value))
        .transpose()
}

fn page(map: &HashMap<AlignedValue, StateValue<Db>, Db>, index: usize) -> Result<Vec<u8>> {
    let value = map
        .get(&key(PAGE_ZERO_KEY + index as u64))
        .ok_or_else(|| anyhow!("paged opaque page missing"))?;
    let StateValue::Cell(cell) = &*value else {
        bail!("paged opaque page is not a Cell")
    };
    ensure!(
        cell.value.0.len() == 1,
        "paged opaque page atom count mismatch"
    );
    let encoded = &cell.value.0[0].0;
    ensure!(
        (2..=MAX_PAGE_BYTES + 1).contains(&encoded.len()),
        "paged opaque page length out of range"
    );
    ensure!(
        cell.alignment
            == Alignment::singleton(AlignmentAtom::Bytes {
                length: encoded.len() as u32
            }),
        "paged opaque page alignment mismatch"
    );
    ensure!(
        encoded.last() == Some(&1),
        "paged opaque page suffix mismatch"
    );
    Ok(encoded[..encoded.len() - 1].to_vec())
}

pub(crate) fn transcript(bytes: &[u8]) -> Result<Fr> {
    ensure!(
        bytes.len() <= MAX_UPLOAD_BYTES,
        "opaque value exceeds native limit"
    );
    let mut encoded = bytes.to_vec();
    if !encoded.is_empty() {
        encoded.push(1);
    }
    // Compress's byte-to-field conversion accepts a byte slice wider than a
    // single FAB atom. The physical pages stay individually FAB-sized.
    Ok(transient_commit(&encoded[..], Fr::from(encoded.len() as u64)))
}

fn rewrite(
    state: &ChargedState<Db>,
    source_slot: Option<(usize, StateValue<Db>)>,
    map: HashMap<AlignedValue, StateValue<Db>, Db>,
    declared_slots: usize,
    params: &LedgerParameters,
) -> Result<(ChargedState<Db>, RunningCost)> {
    let StateValue::Array(root) = state.get_ref() else {
        bail!("paged opaque state lacks root Array")
    };
    let mut root = root
        .insert(declared_slots, StateValue::Map(map))
        .ok_or_else(|| anyhow!("paged opaque sidecar slot missing"))?;
    if let Some((slot, value)) = source_slot {
        root = root
            .insert(slot, value)
            .ok_or_else(|| anyhow!("paged opaque source slot missing"))?;
    }
    let cost_model = &params.cost_model.runtime_cost_model;
    Ok(state.update(
        StateValue::Array(root),
        |writes, deletes| {
            RunningCost::compute(
                cost_model.gc_rcmap_constant
                    + cost_model.gc_rcmap_coeff_keys_removed_size * deletes
                    + cost_model.update_rcmap_constant
                    + cost_model.update_rcmap_coeff_keys_added_size * writes
                    + cost_model.get_writes_constant
                    + cost_model.get_writes_coeff_keys_added_size * writes,
            )
        },
        |budget| {
            (budget.compute_time / cost_model.gc_rcmap_coeff_keys_removed_size).into_atomic_units(1)
                as usize
        },
    ))
}

pub(crate) fn initial_sidecar() -> StateValue<Db> {
    StateValue::Map(HashMap::default().insert(key(0), field_cell(Fr::from(VERSION))))
}

pub(crate) fn validate_sidecar(state: &ChargedState<Db>, declared_slots: usize) -> Result<()> {
    let map = sidecar(state, declared_slots)?;
    let Some(record) = header(map)? else {
        ensure!(
            map.size() == 1,
            "paged opaque empty sidecar has extra entries"
        );
        return Ok(());
    };
    ensure!(
        record.slot < declared_slots,
        "paged opaque source slot out of range"
    );
    ensure!(
        map.size() == 2 + record.page_count,
        "paged opaque sidecar entry count mismatch"
    );
    let StateValue::Array(root) = state.get_ref() else {
        unreachable!()
    };
    let source = root
        .get(record.slot)
        .ok_or_else(|| anyhow!("paged opaque source missing"))?;
    if record.status == ACTIVE as usize {
        ensure!(
            cell_transcript(source)? == record.old_root,
            "paged opaque source changed during staging"
        );
        for index in 0..record.page_count {
            ensure!(
                page(map, index)?.len() == expected_page_len(record.length, index)?,
                "paged opaque page length does not match its index"
            );
        }
    } else {
        ensure!(
            record.page_count == page_count(record.length),
            "paged opaque final page count mismatch"
        );
        let StateValue::Cell(cell) = source else {
            bail!("paged opaque final source is not a Cell")
        };
        ensure!(
            cell.alignment == Alignment::singleton(AlignmentAtom::Field),
            "paged opaque final source is not Field aligned"
        );
        ensure!(
            cell_transcript(source)? == record.expected_root,
            "paged opaque final root mismatch"
        );
        assembled(map, &record)?;
    }
    Ok(())
}

fn assembled(map: &HashMap<AlignedValue, StateValue<Db>, Db>, record: &Header) -> Result<Vec<u8>> {
    ensure!(
        record.page_count == page_count(record.length),
        "paged opaque upload is incomplete"
    );
    let mut bytes = Vec::with_capacity(record.length);
    // Page zero stores the highest offsets. Reverse page order reconstructs
    // the original value for typed reads and the suffix-01 transcript.
    for index in (0..record.page_count).rev() {
        let next = page(map, index)?;
        ensure!(
            next.len() == expected_page_len(record.length, index)?,
            "paged opaque page length does not match its index"
        );
        bytes.extend_from_slice(&next);
    }
    ensure!(
        bytes.len() == record.length,
        "paged opaque logical length mismatch"
    );
    ensure!(
        transcript(&bytes)? == record.expected_root,
        "paged opaque Compress transcript mismatch"
    );
    Ok(bytes)
}

fn check_plan(plan: &Plan, slot: usize) -> Result<()> {
    ensure!(
        plan.target.as_deref() == Some(crate::profile::NAME),
        "paged opaque upload requires target 330"
    );
    ensure!(
        stored_opaque_bytes(&plan.state)
            && plan.opaque_bytes_codec.as_deref() == Some(crate::OPAQUE_BYTES_CODEC),
        "paged opaque upload requires the declared codec"
    );
    ensure!(
        plan.state.get(slot).is_some_and(|decl| decl
            .kind
            .get("cell")
            .and_then(serde_json::Value::as_str)
            == Some("OpaqueBytes")),
        "paged opaque upload requires a root OpaqueBytes Cell"
    );
    Ok(())
}

/// Begin one bounded upload. The old logical cell stays source-visible.
pub fn begin_upload(
    plan: &Plan,
    state: &ChargedState<Db>,
    slot: usize,
    session: Fr,
    length: usize,
    expected_root: Fr,
    params: &LedgerParameters,
) -> Result<(ChargedState<Db>, RunningCost)> {
    check_plan(plan, slot)?;
    ensure!(session != Fr::from(0u64), "paged opaque session is zero");
    ensure!(
        (1..=MAX_UPLOAD_BYTES).contains(&length),
        "paged opaque length out of range"
    );
    validate_sidecar(state, plan.state.len())?;
    let map = sidecar(state, plan.state.len())?;
    ensure!(header(map)?.is_none(), "paged opaque upload already exists");
    let StateValue::Array(root) = state.get_ref() else {
        unreachable!()
    };
    let source = root
        .get(slot)
        .ok_or_else(|| anyhow!("paged opaque source slot missing"))?;
    let StateValue::Cell(cell) = source else {
        bail!("paged opaque source is not a Cell")
    };
    ensure!(
        cell.alignment == Alignment::singleton(AlignmentAtom::Compress),
        "paged opaque source is not Compress aligned"
    );
    let record = Header {
        session,
        slot,
        length,
        old_root: cell_transcript(source)?,
        expected_root,
        page_count: 0,
        status: ACTIVE as usize,
    };
    rewrite(
        state,
        None,
        map.insert(key(HEADER_KEY), record.encode()),
        plan.state.len(),
        params,
    )
}

/// Append pages from high byte offsets toward low offsets. A session and index
/// bind each stage to its upload, and each index has a fixed expected length.
pub fn stage_page(
    plan: &Plan,
    state: &ChargedState<Db>,
    slot: usize,
    session: Fr,
    index: usize,
    bytes: &[u8],
    params: &LedgerParameters,
) -> Result<(ChargedState<Db>, RunningCost)> {
    check_plan(plan, slot)?;
    validate_sidecar(state, plan.state.len())?;
    let map = sidecar(state, plan.state.len())?;
    let mut record = header(map)?.ok_or_else(|| anyhow!("paged opaque upload not started"))?;
    ensure!(
        record.status == ACTIVE as usize && record.session == session && record.slot == slot,
        "paged opaque upload session mismatch or finalized"
    );
    ensure!(
        index == record.page_count && index < page_count(record.length),
        "paged opaque page index is not contiguous"
    );
    ensure!(
        bytes.len() == expected_page_len(record.length, index)?,
        "paged opaque page length does not match its index"
    );
    let encoded = crate::scalars::opaque_bytes_atom(bytes)?;
    let aligned = AlignedValue::new(
        FabValue(vec![encoded]),
        Alignment::singleton(AlignmentAtom::Bytes {
            length: (bytes.len() + 1) as u32,
        }),
    )
    .ok_or_else(|| anyhow!("paged opaque page alignment rejected"))?;
    record.page_count += 1;
    let map = map
        .insert(
            key(PAGE_ZERO_KEY + index as u64),
            StateValue::Cell(Sp::new(aligned)),
        )
        .insert(key(HEADER_KEY), record.encode());
    rewrite(state, None, map, plan.state.len(), params)
}

/// Publish the logical Compress transcript after every page passes validation.
pub fn finalize_upload(
    plan: &Plan,
    state: &ChargedState<Db>,
    slot: usize,
    session: Fr,
    params: &LedgerParameters,
) -> Result<(ChargedState<Db>, RunningCost)> {
    check_plan(plan, slot)?;
    validate_sidecar(state, plan.state.len())?;
    let map = sidecar(state, plan.state.len())?;
    let mut record = header(map)?.ok_or_else(|| anyhow!("paged opaque upload not started"))?;
    ensure!(
        record.status == ACTIVE as usize && record.session == session && record.slot == slot,
        "paged opaque upload session mismatch or finalized"
    );
    assembled(map, &record)?;
    record.status = FINAL as usize;
    let map = map.insert(key(HEADER_KEY), record.encode());
    rewrite(
        state,
        Some((slot, field_cell(record.expected_root))),
        map,
        plan.state.len(),
        params,
    )
}

/// Decode the committed value. An uncommitted upload keeps the old cell.
pub fn read_committed(
    state: &ChargedState<Db>,
    declared_slots: usize,
    slot: usize,
) -> Result<Value> {
    validate_sidecar(state, declared_slots)?;
    let map = sidecar(state, declared_slots)?;
    let StateValue::Array(root) = state.get_ref() else {
        unreachable!()
    };
    let source = root
        .get(slot)
        .ok_or_else(|| anyhow!("paged opaque source slot missing"))?;
    match header(map)? {
        Some(record) if record.slot == slot && record.status == FINAL as usize => {
            Ok(Value::OpaqueBytes(assembled(map, &record)?))
        }
        _ => {
            let StateValue::Cell(cell) = source else {
                bail!("paged opaque source is not a Cell")
            };
            decode_state_cell(cell, "OpaqueBytes", "compress")
        }
    }
}

pub(crate) fn read_uploaded(state: &ChargedState<Db>, slot: usize) -> Result<Option<Value>> {
    let StateValue::Array(root) = state.get_ref() else {
        bail!("paged opaque state lacks root Array")
    };
    let declared_slots = root
        .len()
        .checked_sub(1)
        .ok_or_else(|| anyhow!("paged opaque sidecar missing"))?;
    let map = sidecar(state, declared_slots)?;
    let Some(record) = header(map)? else {
        return Ok(None);
    };
    if record.slot != slot || record.status != FINAL as usize {
        return Ok(None);
    }
    validate_sidecar(state, declared_slots)?;
    Ok(Some(Value::OpaqueBytes(assembled(map, &record)?)))
}
