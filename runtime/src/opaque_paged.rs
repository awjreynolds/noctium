//! Versioned 330 physical storage for a bounded, 257-page OpaqueBytes upload.
//!
//! This is a state transformer, not a ledger upload transaction. The source
//! cell's published Field equals the Compress field of Noctium's suffix-01-v1
//! encoded bytes. Compact's raw-byte Compress transcript is a different value.
use crate::{Db, Expr, Instruction, Plan, Value, decode_state_cell, field_value, stored_opaque_bytes};
use anyhow::{Result, anyhow, bail, ensure};
use base_crypto::{
    cost_model::RunningCost,
    fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue},
};
use ledger::structure::LedgerParameters;
use onchain_runtime::state::{ChargedState, StateValue};
use serde_json::{Value as Json, json};
use storage::{arena::Sp, storage::HashMap};
use transient_crypto::{curve::Fr, fab::AlignedValueExt, hash::transient_commit};

const VERSION: u64 = 0x4e4f435450473303;
const HEADER_KEY: u64 = 1;
const PAGE_ZERO_KEY: u64 = 2;
const ACTIVE: u64 = 0;
const FINAL: u64 = 1;
// 4,092 is 132 complete 31-byte chunks and leaves room for the encoded
// cell framing and proof constraints. Pages arrive from high
// byte offsets toward low offsets so future transcript continuations can hash
// in the same direction as Ledger's reverse 31-byte field encoding.
const MAX_UPLOAD_BYTES: usize = 1_048_576;
const MAX_PAGE_BYTES: usize = 4_092;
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

fn declared_slots(plan: &Plan) -> Result<Option<(usize, usize, usize)>> {
    let Some(binding) = plan.paged_opaque.first() else {
        return Ok(None);
    };
    let root = plan.state.iter().position(|item| item.name == binding.root)
        .ok_or_else(|| anyhow!("paged OpaqueBytes root declaration missing"))?;
    let pages = plan.state.iter().position(|item| item.name == binding.pages)
        .ok_or_else(|| anyhow!("paged OpaqueBytes Map declaration missing"))?;
    let marker = plan.state.iter().position(|item| item.name == binding.marker)
        .ok_or_else(|| anyhow!("paged OpaqueBytes marker declaration missing"))?;
    Ok(Some((root, pages, marker)))
}

pub(crate) fn validate_declared_plan(plan: &Plan) -> Result<()> {
    ensure!(
        plan.paged_opaque.len() <= 1,
        "multiple paged OpaqueBytes bindings unsupported"
    );

    // Target 3.3 plans bind their complete native relation at artifact loading.
    // State and environment setup have no selected circuit payload to compare,
    // so require the target profile and enough relation structure to reject an
    // absent or malformed binding here.
    ensure!(
        crate::profile::validate_plan(plan.target.as_deref(), plan.target_profile.as_ref()),
        "plan target differs from linked native profile"
    );
    let relation = plan
        .native_relation
        .as_ref()
        .ok_or_else(|| anyhow!("target 330 plan lacks native relation binding"))?;
    ensure!(
        relation.is_object(),
        "native relation binding must be an object"
    );
    ensure!(
        relation
            .get("version")
            .and_then(|version| version.get("major"))
            .and_then(Json::as_u64)
            == Some(3)
            && relation
                .get("version")
                .and_then(|version| version.get("minor"))
                .and_then(Json::as_u64)
                == Some(3),
        "native relation binding has unsupported ZKIR version"
    );
    ensure!(
        relation
            .get("do_communications_commitment")
            .and_then(Json::as_bool)
            == Some(true),
        "native relation binding has invalid communication commitment mode"
    );
    for field in ["instructions", "inputs", "outputs"] {
        ensure!(
            relation.get(field).and_then(Json::as_array).is_some(),
            "native relation binding has invalid structure"
        );
    }

    if plan.paged_opaque.is_empty() {
        ensure!(
            plan.publish_paged_opaque.is_none(),
            "publication lacks paged OpaqueBytes binding"
        );
        return Ok(());
    }
    let binding = &plan.paged_opaque[0];
    ensure!(binding.layout == "suffix-field-then-raw31-v1",
        "unsupported paged OpaqueBytes layout");
    let (root, pages, marker) = declared_slots(plan)?.ok_or_else(|| anyhow!("paged binding missing"))?;
    ensure!(root != pages && root != marker && pages != marker &&
        plan.state[root].kind.get("cell").and_then(serde_json::Value::as_str)
        == Some("OpaqueBytes"), "paged OpaqueBytes root must be an OpaqueBytes Cell");
    ensure!(plan.state[marker].kind.get("cell").and_then(serde_json::Value::as_str)
        == Some("Bool"), "paged OpaqueBytes marker must be a Bool Cell");
    let map = plan.state[pages].kind.get("map").and_then(serde_json::Value::as_array);
    ensure!(map.is_some_and(|types| types.len() == 2 &&
        types[0].as_str() == Some("Native") && types[1].as_str() == Some("Bytes<31>")),
        "paged OpaqueBytes pages must be a Native to Bytes31 Map");
    ensure!(plan.publish_paged_opaque.as_ref().is_none_or(|name| name == &binding.root),
        "paged OpaqueBytes publication root mismatch");
    let root_text = root.to_string();
    let root_writes = plan.operations.windows(3).filter(|ops| matches!(ops,
        [Instruction::Push { expression: Expr::Constant { value }, alignment, storage: false },
         Instruction::Push { storage: true, .. }, Instruction::Insert { n: 1 }]
         if value == &root_text && alignment == "field")).count();
    if plan.publish_paged_opaque.is_some() {
        ensure!(root_writes == 1, "paged OpaqueBytes publication must insert one root");
        let pages_slot = u32::try_from(pages)?;
        let root_slot = root_text.as_str();
        let position = plan.operations.windows(9).position(|ops| matches!(ops,
            [Instruction::Dup,
             Instruction::Index { slot: a, push_path: false, key: Some(Expr::Constant { value: zero }) },
             Instruction::Popeq { expression: Expr::BytesLiteral { length: 31, values: suffix }, alignment: suffix_alignment },
             Instruction::Dup,
             Instruction::Index { slot: b, push_path: false, key: Some(Expr::Constant { value: one }) },
             Instruction::Popeq { expression: Expr::Reference { name: raw }, alignment: raw_alignment },
             Instruction::Push { expression: Expr::Constant { value: root_key }, alignment: root_alignment, storage: false },
             Instruction::Push { expression: Expr::Reference { name: root_name }, alignment: value_alignment, storage: true },
             Instruction::Insert { n: 1 }]
             if *a == pages_slot && *b == pages_slot && zero == "0" && one == "1"
                && suffix.len() == 31 && suffix[0] == 1 && suffix[1..].iter().all(|byte| *byte == 0)
                && suffix_alignment == "bytes:31" && raw_alignment == "bytes:31" && raw == "rawPage"
                && root_key == root_slot && root_name == "rootField"
                && root_alignment == "field" && value_alignment == "field"));
        let position = position.ok_or_else(|| anyhow!(
            "paged OpaqueBytes publication lacks fixed page and root impact shape"))?;
        ensure!(position >= 6 && plan.operations.len() >= position + 12,
            "paged OpaqueBytes publication lacks marker and old root checks");
        let before = &plan.operations[position - 6..position];
        ensure!(marker_read_shape(&before[..3], marker) && matches!(&before[3..],
            [Instruction::Dup,
             Instruction::Index { slot, push_path: false, key: None },
             Instruction::Popeq { expression: Expr::Reference { name }, alignment }]
             if *slot == root as u32 && alignment == "compress" &&
                name.starts_with("_noctium_paged_old_")),
            "paged OpaqueBytes publication lacks unpublished Compress root read");
        ensure!(matches!(&plan.operations[position + 9..position + 12],
            [Instruction::Push { expression: Expr::Constant { value }, alignment: key_alignment, storage: false },
             Instruction::Push { expression: Expr::Constant { value: one }, alignment: value_alignment, storage: true },
             Instruction::Insert { n: 1 }]
             if value == &marker.to_string() && one == "1" &&
                key_alignment == "field" && value_alignment == "field"),
            "paged OpaqueBytes publication lacks atomic marker write");
    } else {
        ensure!(root_writes == 0, "paged OpaqueBytes root write lacks publication marker");
    }
    for (index, operation) in plan.operations.iter().enumerate() {
        if matches!(operation, Instruction::Index { slot, push_path: true, key: None }
            if *slot == pages as u32) {
            ensure!(index >= 3 && marker_read_shape(&plan.operations[index - 3..index], marker),
                "paged OpaqueBytes Map write lacks marker check");
        }
    }
    Ok(())
}

fn marker_read_shape(ops: &[Instruction], marker: usize) -> bool {
    matches!(ops,
        [Instruction::Dup,
         Instruction::Index { slot, push_path: false, key: None },
         Instruction::Popeq { expression: Expr::Cast { ty, value }, alignment }]
         if *slot == marker as u32 && alignment == "field" && ty == "Native" &&
            matches!(value.as_ref(), Expr::Reference { name }
                if name.starts_with("_noctium_paged_marker_")))
}

fn declared_page(map: &HashMap<AlignedValue, StateValue<Db>, Db>, index: u64)
    -> Result<Option<Vec<u8>>> {
    map.get(&key(index)).map(|value| {
        let StateValue::Cell(cell) = &*value else {
            bail!("paged OpaqueBytes Map page is not a Cell")
        };
        let Value::Bytes(bytes) = decode_state_cell(cell, "Bytes<31>", "bytes:31")? else {
            bail!("paged OpaqueBytes Map page is not Bytes31")
        };
        Ok(bytes)
    }).transpose()
}

fn declared_raw(plan: &Plan, state: &ChargedState<Db>) -> Result<Option<Vec<u8>>> {
    let Some((root_slot, pages_slot, marker_slot)) = declared_slots(plan)? else { return Ok(None) };
    let StateValue::Array(values) = state.get_ref() else {
        bail!("paged OpaqueBytes root state is not an Array")
    };
    let Some(StateValue::Map(map)) = values.get(pages_slot) else {
        bail!("paged OpaqueBytes pages state is not a Map")
    };
    ensure!(map.size() <= 2, "paged OpaqueBytes Map has extra pages");
    let suffix = declared_page(map, 0)?;
    let raw = declared_page(map, 1)?;
    ensure!(map.size() == usize::from(suffix.is_some()) + usize::from(raw.is_some()),
        "paged OpaqueBytes Map has unsupported key");
    if let Some(suffix) = suffix.as_ref() {
        ensure!(suffix.len() == 31 && suffix[0] == 1 && suffix[1..].iter().all(|b| *b == 0),
            "paged OpaqueBytes suffix page is not canonical");
    }
    let Some(StateValue::Cell(root)) = values.get(root_slot) else {
        bail!("paged OpaqueBytes root is not a Cell")
    };
    let marker = values.get(marker_slot).ok_or_else(|| anyhow!("paged OpaqueBytes marker missing"))?;
    let marker_value = cell_field(marker)?;
    ensure!(marker_value == Fr::from(0u64) || marker_value == Fr::from(1u64),
        "paged OpaqueBytes marker is not Bool");
    if root.alignment == Alignment::singleton(AlignmentAtom::Compress) {
        ensure!(marker_value == Fr::from(0u64),
            "unpublished OpaqueBytes has a published marker");
        return Ok(None);
    }
    ensure!(root.alignment == Alignment::singleton(AlignmentAtom::Field),
        "paged OpaqueBytes root has unsupported alignment");
    ensure!(marker_value == Fr::from(1u64),
        "published OpaqueBytes marker is false");
    ensure!(suffix.is_some(), "published OpaqueBytes lacks suffix page");
    let raw = raw.ok_or_else(|| anyhow!("published OpaqueBytes lacks raw page"))?;
    ensure!(transcript(&raw)? == cell_field(&StateValue::Cell(root.clone()))?,
        "published OpaqueBytes root differs from stored pages");
    Ok(Some(raw))
}

pub(crate) fn validate_declared_state(plan: &Plan, state: &ChargedState<Db>) -> Result<()> {
    declared_raw(plan, state)?;
    Ok(())
}

pub(crate) fn validate_declared_transition(plan: &Plan,
    before: &ChargedState<Db>, after: &ChargedState<Db>) -> Result<()> {
    let Some((root_slot, pages_slot, marker_slot)) = declared_slots(plan)? else { return Ok(()) };
    let StateValue::Array(old) = before.get_ref() else { bail!("invalid prior paged state") };
    let StateValue::Array(new) = after.get_ref() else { bail!("invalid next paged state") };
    let old_root = old.get(root_slot).ok_or_else(|| anyhow!("missing prior paged root"))?;
    let new_root = new.get(root_slot).ok_or_else(|| anyhow!("missing next paged root"))?;
    let old_marker = old.get(marker_slot).ok_or_else(|| anyhow!("missing prior paged marker"))?;
    let new_marker = new.get(marker_slot).ok_or_else(|| anyhow!("missing next paged marker"))?;
    let old_field = matches!(old_root, StateValue::Cell(cell)
        if cell.alignment == Alignment::singleton(AlignmentAtom::Field));
    let new_field = matches!(new_root, StateValue::Cell(cell)
        if cell.alignment == Alignment::singleton(AlignmentAtom::Field));
    if old_field {
        ensure!(new_field && old_root == new_root && old_marker == new_marker &&
            old.get(pages_slot) == new.get(pages_slot)
            && plan.publish_paged_opaque.is_none(),
            "published OpaqueBytes root or pages changed");
    } else if new_field {
        ensure!(plan.publish_paged_opaque.as_deref() == Some(plan.paged_opaque[0].root.as_str()),
            "paged OpaqueBytes root changed without publication");
        ensure!(cell_field(old_marker)? == Fr::from(0u64) &&
            cell_field(new_marker)? == Fr::from(1u64),
            "paged OpaqueBytes marker did not publish atomically");
    } else {
        ensure!(old_root == new_root && old_marker == new_marker &&
            plan.publish_paged_opaque.is_none(),
            "paged OpaqueBytes root changed before publication");
    }
    validate_declared_state(plan, after)
}

pub(crate) fn read_declared(plan: &Plan, state: &ChargedState<Db>, slot: usize)
    -> Result<Option<Value>> {
    if declared_slots(plan)?.is_none_or(|(root, _, _)| root != slot) { return Ok(None) }
    Ok(declared_raw(plan, state)?.map(Value::OpaqueBytes))
}

/// Require the generated two-permutation suffix-01 circuit chain before
/// accepting a proof for a declared publication. The ordinary Impact check
/// separately binds both page reads and the Field insertion to Ledger state.
pub(crate) fn validate_declared_relation(relation: &Json) -> Result<()> {
    let steps = relation.get("instructions").and_then(Json::as_array)
        .ok_or_else(|| anyhow!("paged OpaqueBytes relation lacks instructions"))?;
    let find = |op: &str, predicate: &dyn Fn(&Json) -> bool| -> Result<&Json> {
        steps.iter().find(|step| step.get("op").and_then(Json::as_str) == Some(op)
            && predicate(step)).ok_or_else(|| anyhow!("paged OpaqueBytes relation lacks {op} constraint"))
    };
    find("public_input", &|step| step["output"] == "%input_rootField")?;
    find("public_input", &|step| step["output"] == "%input__noctium_bytes_rawPage_0")?;
    find("constrain_bits", &|step| step["val"] == "%input__noctium_bytes_rawPage_0"
        && step["bits"] == 248)?;
    let first = find("poseidon_permutation_v1", &|step|
        step["inputs"] == json!(["0x20", "0x01", "0x03"]))?;
    let lanes = first["outputs"].as_array().ok_or_else(|| anyhow!("first Poseidon lanes missing"))?;
    ensure!(lanes.len() == 3, "first Poseidon lane width mismatch");
    let bytes = find("bytes_from_natives", &|step|
        step["len"] == 32 &&
        step["inputs"] == json!(["%input__noctium_bytes_rawPage_0", "0x00"]))?;
    let field = find("from_bytes", &|step| step["bytes"] == bytes["output"])?;
    let sum = find("add", &|step| step["a"] == lanes[0] && step["b"] == field["output"])?;
    let second = find("poseidon_permutation_v1", &|step|
        step["inputs"] == json!([sum["output"], lanes[1], lanes[2]]))?;
    let final_lanes = second["outputs"].as_array()
        .ok_or_else(|| anyhow!("second Poseidon lanes missing"))?;
    ensure!(final_lanes.len() == 3, "second Poseidon lane width mismatch");
    let equal = find("test_eq", &|step|
        (step["a"] == "%input_rootField" && step["b"] == final_lanes[0]) ||
        (step["b"] == "%input_rootField" && step["a"] == final_lanes[0]))?;
    find("assert", &|step| step["cond"] == equal["output"])?;
    Ok(())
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
