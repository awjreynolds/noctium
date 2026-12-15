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
use std::collections::{BTreeMap, BTreeSet};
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
const V2_INITIAL_RATE: usize = MAX_UPLOAD_BYTES + 1;
const V2_INITIAL_FIELD_COUNT: usize = 1 + (MAX_UPLOAD_BYTES + 1 + 30) / 31;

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

fn state_slot(plan: &Plan, name: &str) -> Result<usize> {
    let mut matches = plan
        .state
        .iter()
        .enumerate()
        .filter(|(_, declaration)| declaration.name == name)
        .map(|(index, _)| index);
    let slot = matches
        .next()
        .ok_or_else(|| anyhow!("paged OpaqueBytes V2 state declaration missing"))?;
    ensure!(matches.next().is_none(), "duplicate paged OpaqueBytes V2 state declaration");
    Ok(slot)
}

fn validate_v2_binding(plan: &Plan, binding: &crate::PagedOpaqueV2Binding) -> Result<()> {
    ensure!(
        plan.state.len() == 16,
        "paged OpaqueBytes V2 requires exactly 16 declared state slots"
    );
    ensure!(
        plan.paged_opaque.is_empty() && plan.publish_paged_opaque.is_none(),
        "paged OpaqueBytes V1 and V2 metadata cannot be mixed"
    );
    ensure!(
        binding.layout == "opaque-bytes-full-width-stream-v2",
        "unsupported paged OpaqueBytes V2 layout"
    );
    let names = binding.state_names();
    ensure!(
        names.iter().all(|name| !name.is_empty())
            && names.iter().collect::<BTreeSet<_>>().len() == names.len(),
        "paged OpaqueBytes V2 state names are empty or duplicated"
    );
    let all_plan_names: BTreeSet<_> = plan.state.iter().map(|declaration| &declaration.name).collect();
    ensure!(
        all_plan_names.len() == plan.state.len(),
        "duplicate state declaration in paged OpaqueBytes V2 plan"
    );
    ensure!(
        plan.state
            .iter()
            .filter(|declaration| crate::json_uses_opaque_bytes(&declaration.kind))
            .count()
            == 1,
        "paged OpaqueBytes V2 cannot share state with another stored OpaqueBytes value"
    );
    for name in names {
        state_slot(plan, name)?;
    }

    let expected = [
        (&binding.root, json!({"cell": "OpaqueBytes"})),
        (&binding.marker, json!({"cell": "Bool"})),
        (&binding.owner, json!({"cell": "Bytes<32>"})),
        (&binding.owner_is_contract, json!({"cell": "Bool"})),
        (&binding.session, json!({"cell": "Bytes<32>"})),
        (&binding.cursor, json!({"cell": "UIntRange<18446744073709551616>"})),
        (&binding.logical_length, json!({"cell": "UIntRange<18446744073709551616>"})),
        (&binding.lane0, json!({"cell": "Native"})),
        (&binding.lane1, json!({"cell": "Native"})),
        (&binding.lane2, json!({"cell": "Native"})),
        (&binding.pending_rate_present, json!({"cell": "Bool"})),
        (&binding.pending_rate_field, json!({"cell": "Native"})),
        (&binding.raw_carry, json!({"cell": "Bytes<30>"})),
        (&binding.carry_length, json!({"cell": "UIntRange<256>"})),
        (&binding.expected_root, json!({"cell": "Native"})),
    ];
    for (name, kind) in expected {
        let slot = state_slot(plan, name)?;
        let declaration = &plan.state[slot];
        ensure!(
            declaration.kind == kind && !declaration.sealed,
            "paged OpaqueBytes V2 state declaration has the wrong type or is sealed"
        );
        ensure!(
            declaration.cell_alignment.is_none(),
            "paged OpaqueBytes V2 state declaration has unsupported alignment"
        );
    }

    let pages_slot = state_slot(plan, &binding.pages)?;
    let pages = &plan.state[pages_slot];
    ensure!(
        pages.kind == json!({"map": ["Native", "Bytes<1023>"]}) && !pages.sealed,
        "paged OpaqueBytes V2 pages must be an unsealed Native to Bytes1023 Map"
    );
    ensure!(
        pages.cell_alignment.is_none(),
        "paged OpaqueBytes V2 Map has unsupported alignment"
    );
    Ok(())
}

/// Return the complete, canonical state configuration for a new V2 upload.
/// The owner is a nomination only. The first stage must still authenticate it.
pub(crate) fn v2_initial_state_config(
    plan: &Plan,
    owner: &[u8; 32],
    owner_is_contract: bool,
    session: &[u8; 32],
    expected_root: crate::Fr,
) -> Result<BTreeMap<String, Json>> {
    validate_declared_plan(plan)?;
    ensure!(
        plan.constructor.is_none(),
        "paged OpaqueBytes V2 initialization cannot bypass a source constructor"
    );
    let binding = plan
        .paged_opaque_v2
        .first()
        .ok_or_else(|| anyhow!("plan lacks paged OpaqueBytes V2 binding"))?;
    ensure!(
        owner.iter().any(|byte| *byte != 0),
        "paged OpaqueBytes V2 nominated owner is zero"
    );
    ensure!(
        session.iter().any(|byte| *byte != 0),
        "paged OpaqueBytes V2 session is zero"
    );
    ensure!(
        crate::canonical_field(&crate::field_decimal(expected_root))? == expected_root,
        "paged OpaqueBytes V2 expected root is not canonical"
    );

    let bytes = |value: &[u8]| json!({
        "kind": "bytes",
        "values": value,
    });
    let mut raw_carry = vec![0u8; 30];
    raw_carry[0] = 1;
    let mut config = BTreeMap::new();
    config.insert(
        binding.root.clone(),
        json!({"kind":"opaqueBytes", "values":[]}),
    );
    config.insert(binding.pages.clone(), json!([]));
    config.insert(binding.marker.clone(), Json::Bool(false));
    config.insert(binding.owner.clone(), bytes(owner));
    config.insert(binding.owner_is_contract.clone(), Json::Bool(owner_is_contract));
    config.insert(binding.session.clone(), bytes(session));
    config.insert(binding.cursor.clone(), Json::String("0".into()));
    config.insert(
        binding.logical_length.clone(),
        Json::String(MAX_UPLOAD_BYTES.to_string()),
    );
    config.insert(binding.lane0.clone(), Json::String("0".into()));
    config.insert(binding.lane1.clone(), Json::String("0".into()));
    config.insert(
        binding.lane2.clone(),
        Json::String(V2_INITIAL_FIELD_COUNT.to_string()),
    );
    config.insert(binding.pending_rate_present.clone(), Json::Bool(true));
    config.insert(
        binding.pending_rate_field.clone(),
        Json::String(V2_INITIAL_RATE.to_string()),
    );
    config.insert(binding.raw_carry.clone(), bytes(&raw_carry));
    config.insert(binding.carry_length.clone(), Json::String("1".into()));
    config.insert(
        binding.expected_root.clone(),
        Json::String(crate::field_decimal(expected_root)),
    );
    ensure!(
        config.len() == 16 && config.len() == plan.state.len(),
        "paged OpaqueBytes V2 initializer does not cover the complete state"
    );
    Ok(config)
}

/// Check that a constructed state exactly matches its initialization nomination.
pub(crate) fn validate_v2_initial_state(
    plan: &Plan,
    state: &ChargedState<Db>,
    owner: &[u8; 32],
    owner_is_contract: bool,
    session: &[u8; 32],
    expected_root: crate::Fr,
) -> Result<()> {
    let bytes = declared_v2_raw(plan, state)?
        .ok_or_else(|| anyhow!("state lacks paged OpaqueBytes V2 binding"))?;
    ensure!(bytes.is_empty(), "paged OpaqueBytes V2 initializer is not empty");
    let binding = plan
        .paged_opaque_v2
        .first()
        .ok_or_else(|| anyhow!("plan lacks paged OpaqueBytes V2 binding"))?;
    let slots = binding
        .state_names()
        .into_iter()
        .map(|name| state_slot(plan, name))
        .collect::<Result<Vec<_>>>()?;
    let marker = v2_bool(
        v2_value(state, slots[2], "Bool", "field", "marker")?,
        "marker",
    )?;
    let cursor = v2_number(
        v2_value(
            state,
            slots[6],
            "UIntRange<18446744073709551616>",
            "field",
            "cursor",
        )?,
        "cursor",
    )?;
    let logical_length = v2_number(
        v2_value(
            state,
            slots[7],
            "UIntRange<18446744073709551616>",
            "field",
            "logicalLength",
        )?,
        "logicalLength",
    )?;
    ensure!(
        !marker && cursor == 0 && logical_length == MAX_UPLOAD_BYTES,
        "paged OpaqueBytes V2 deployment state is not cursor zero"
    );
    let owner_value = v2_bytes(
        v2_value(state, slots[3], "Bytes<32>", "bytes32", "owner")?,
        "owner",
    )?;
    let owner_kind_value = v2_bool(
        v2_value(state, slots[4], "Bool", "field", "ownerIsContract")?,
        "ownerIsContract",
    )?;
    let session_value = v2_bytes(
        v2_value(state, slots[5], "Bytes<32>", "bytes32", "session")?,
        "session",
    )?;
    let expected_root_value = v2_native(
        v2_value(state, slots[15], "Native", "field", "expectedRoot")?,
        "expectedRoot",
    )?;
    ensure!(
        owner_value.as_slice() == owner.as_slice()
            && owner_kind_value == owner_is_contract
            && session_value.as_slice() == session.as_slice()
            && expected_root_value == expected_root,
        "paged OpaqueBytes V2 initialized metadata differs from its nomination"
    );
    Ok(())
}

pub(crate) fn validate_declared_plan(plan: &Plan) -> Result<()> {
    ensure!(
        plan.paged_opaque.len() <= 1,
        "multiple paged OpaqueBytes bindings unsupported"
    );
    ensure!(
        plan.paged_opaque_v2.len() <= 1,
        "multiple paged OpaqueBytes V2 bindings unsupported"
    );
    ensure!(
        plan.paged_opaque.is_empty() || plan.paged_opaque_v2.is_empty(),
        "paged OpaqueBytes V1 and V2 metadata cannot be mixed"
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
        if let Some(binding) = plan.paged_opaque_v2.first() {
            validate_v2_binding(plan, binding)?;
        }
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
    declared_v2_raw(plan, state)?;
    Ok(())
}

fn v2_cell<'a>(state: &'a ChargedState<Db>, slot: usize, label: &str) -> Result<&'a AlignedValue> {
    let StateValue::Array(values) = state.get_ref() else {
        bail!("paged OpaqueBytes V2 state is not an Array")
    };
    let Some(StateValue::Cell(cell)) = values.get(slot) else {
        bail!("paged OpaqueBytes V2 {label} is not a Cell")
    };
    Ok(cell)
}

fn v2_value(state: &ChargedState<Db>, slot: usize, ty: &str, alignment: &str, label: &str)
    -> Result<Value> {
    decode_state_cell(v2_cell(state, slot, label)?, ty, alignment)
}

fn v2_number(value: Value, label: &str) -> Result<usize> {
    let Value::UInt { number, .. } = value else {
        bail!("paged OpaqueBytes V2 {label} is not an unsigned integer")
    };
    usize::try_from(number).map_err(|_| anyhow!("paged OpaqueBytes V2 {label} is out of range"))
}

fn v2_bytes(value: Value, label: &str) -> Result<Vec<u8>> {
    let Value::Bytes(bytes) = value else {
        bail!("paged OpaqueBytes V2 {label} is not Bytes")
    };
    Ok(bytes)
}

fn v2_bool(value: Value, label: &str) -> Result<bool> {
    let Value::Bool(value) = value else {
        bail!("paged OpaqueBytes V2 {label} is not Bool")
    };
    Ok(value)
}

fn v2_native(value: Value, label: &str) -> Result<Fr> {
    let Value::Native(value) = value else {
        bail!("paged OpaqueBytes V2 {label} is not Native")
    };
    Ok(value)
}

fn v2_pages_map<'a>(
    state: &'a ChargedState<Db>,
    slot: usize,
) -> Result<&'a HashMap<AlignedValue, StateValue<Db>, Db>> {
    let StateValue::Array(values) = state.get_ref() else {
        bail!("paged OpaqueBytes V2 state is not an Array")
    };
    let Some(StateValue::Map(map)) = values.get(slot) else {
        bail!("paged OpaqueBytes V2 pages are not a Map")
    };
    Ok(map)
}

fn v2_page(map: &HashMap<AlignedValue, StateValue<Db>, Db>, index: usize) -> Result<Vec<u8>> {
    let value = map
        .get(&key(index as u64))
        .ok_or_else(|| anyhow!("paged OpaqueBytes V2 page is missing"))?;
    let StateValue::Cell(cell) = &*value else {
        bail!("paged OpaqueBytes V2 page is not a Cell")
    };
    let Value::Bytes(bytes) = decode_state_cell(cell, "Bytes<1023>", "bytes:1023")? else {
        bail!("paged OpaqueBytes V2 page is not Bytes1023")
    };
    ensure!(bytes.len() == 1023, "paged OpaqueBytes V2 page length mismatch");
    Ok(bytes)
}

fn v2_reconstruct(map: &HashMap<AlignedValue, StateValue<Db>, Db>) -> Result<Vec<u8>> {
    let mut bytes = Vec::with_capacity(MAX_UPLOAD_BYTES);
    for index in 1024..1028 {
        let page = v2_page(map, index)?;
        ensure!(
            page[256..].iter().all(|byte| *byte == 0),
            "paged OpaqueBytes V2 final page padding is nonzero"
        );
        bytes.extend_from_slice(&page[..256]);
    }
    // Reverse the 256 stage groups while preserving the four chunk offsets
    // within each 4,092-byte stage.
    for stage in (0..256).rev() {
        for offset in 0..4 {
            bytes.extend_from_slice(&v2_page(map, stage * 4 + offset)?);
        }
    }
    ensure!(bytes.len() == MAX_UPLOAD_BYTES, "paged OpaqueBytes V2 logical length mismatch");
    Ok(bytes)
}

fn declared_v2_raw(plan: &Plan, state: &ChargedState<Db>) -> Result<Option<Vec<u8>>> {
    let Some(binding) = plan.paged_opaque_v2.first() else {
        return Ok(None);
    };
    let slots = binding
        .state_names()
        .into_iter()
        .map(|name| state_slot(plan, name))
        .collect::<Result<Vec<_>>>()?;
    let [root_slot, pages_slot, marker_slot, owner_slot, owner_kind_slot, session_slot,
        cursor_slot, length_slot, lane0_slot, lane1_slot, lane2_slot, pending_slot,
        rate_slot, carry_slot, carry_length_slot, expected_root_slot] = slots.as_slice() else {
        unreachable!("V2 binding field count is fixed")
    };
    let StateValue::Array(values) = state.get_ref() else {
        bail!("paged OpaqueBytes V2 state is not an Array")
    };
    ensure!(values.len() == plan.state.len(), "paged OpaqueBytes V2 state must not include a V1 sidecar");
    let map = v2_pages_map(state, *pages_slot)?;
    let marker = v2_bool(v2_value(state, *marker_slot, "Bool", "field", "marker")?, "marker")?;
    let owner = v2_bytes(v2_value(state, *owner_slot, "Bytes<32>", "bytes32", "owner")?, "owner")?;
    let owner_kind = v2_bool(v2_value(state, *owner_kind_slot, "Bool", "field", "ownerIsContract")?, "ownerIsContract")?;
    let session = v2_bytes(v2_value(state, *session_slot, "Bytes<32>", "bytes32", "session")?, "session")?;
    let cursor = v2_number(v2_value(state, *cursor_slot, "UIntRange<18446744073709551616>", "field", "cursor")?, "cursor")?;
    let logical_length = v2_number(v2_value(state, *length_slot, "UIntRange<18446744073709551616>", "field", "logicalLength")?, "logicalLength")?;
    let lane0 = v2_native(v2_value(state, *lane0_slot, "Native", "field", "lane0")?, "lane0")?;
    let lane1 = v2_native(v2_value(state, *lane1_slot, "Native", "field", "lane1")?, "lane1")?;
    let lane2 = v2_native(v2_value(state, *lane2_slot, "Native", "field", "lane2")?, "lane2")?;
    let pending = v2_bool(v2_value(state, *pending_slot, "Bool", "field", "pendingRatePresent")?, "pendingRatePresent")?;
    let rate = v2_native(v2_value(state, *rate_slot, "Native", "field", "pendingRateField")?, "pendingRateField")?;
    let carry = v2_bytes(v2_value(state, *carry_slot, "Bytes<30>", "bytes:30", "rawCarry")?, "rawCarry")?;
    let carry_length = v2_number(v2_value(state, *carry_length_slot, "UIntRange<256>", "field", "carryLength")?, "carryLength")?;
    let expected_root = v2_native(v2_value(state, *expected_root_slot, "Native", "field", "expectedRoot")?, "expectedRoot")?;
    ensure!(owner.len() == 32 && session.len() == 32 && carry.len() == 30,
        "paged OpaqueBytes V2 fixed-width state length mismatch");
    ensure!(cursor <= 256, "paged OpaqueBytes V2 cursor exceeds native limit");

    let root = v2_cell(state, *root_slot, "root")?;
    let root_bytes = if root.alignment == Alignment::singleton(AlignmentAtom::Compress) {
        let Value::OpaqueBytes(bytes) = decode_state_cell(root, "OpaqueBytes", "compress")? else {
            bail!("paged OpaqueBytes V2 root is not OpaqueBytes")
        };
        ensure!(bytes.is_empty(), "unpublished paged OpaqueBytes V2 root is not empty");
        None
    } else {
        ensure!(
            root.alignment == Alignment::singleton(AlignmentAtom::Field),
            "paged OpaqueBytes V2 root has unsupported alignment"
        );
        Some(cell_field(&StateValue::Cell(Sp::new(root.clone())))?)
    };

    let expected_pages = if marker { 1028 } else { cursor * 4 };
    ensure!(map.size() == expected_pages, "paged OpaqueBytes V2 Map has extra or missing pages");
    for index in 0..expected_pages {
        let bytes = v2_page(map, index)?;
        if marker && index >= 1024 {
            ensure!(bytes[256..].iter().all(|byte| *byte == 0),
                "paged OpaqueBytes V2 final page padding is nonzero");
        }
    }

    if logical_length == 0 {
        ensure!(!marker && cursor == 0 && expected_pages == 0 && root_bytes.is_none(),
            "paged OpaqueBytes V2 pristine state is inconsistent");
        ensure!(owner.iter().all(|byte| *byte == 0) && !owner_kind
            && session.iter().all(|byte| *byte == 0) && lane0 == Fr::from(0u64)
            && lane1 == Fr::from(0u64) && lane2 == Fr::from(0u64) && !pending
            && rate == Fr::from(0u64) && carry.iter().all(|byte| *byte == 0)
            && carry_length == 0 && expected_root == Fr::from(0u64),
            "paged OpaqueBytes V2 pristine continuation state is not zero");
        return Ok(Some(Vec::new()));
    }
    ensure!(logical_length == MAX_UPLOAD_BYTES,
        "paged OpaqueBytes V2 logical length is not one MiB");
    ensure!(owner.iter().any(|byte| *byte != 0) && session.iter().any(|byte| *byte != 0),
        "paged OpaqueBytes V2 owner or session is zero");
    ensure!(pending, "paged OpaqueBytes V2 pending rate is absent");

    if cursor == 0 {
        ensure!(expected_pages == 0 && !marker && root_bytes.is_none(),
            "paged OpaqueBytes V2 initial continuation state is inconsistent");
        let field_count = V2_INITIAL_FIELD_COUNT;
        ensure!(lane0 == Fr::from(0u64) && lane1 == Fr::from(0u64)
            && lane2 == Fr::from(field_count as u64)
            && rate == Fr::from(V2_INITIAL_RATE as u64)
            && carry_length == 1 && carry[0] == 1
            && carry[1..].iter().all(|byte| *byte == 0),
            "paged OpaqueBytes V2 initial sponge state is invalid");
    } else {
        ensure!(carry_length == 30, "paged OpaqueBytes V2 active carry length is invalid");
    }

    if marker {
        ensure!(cursor == 256 && root_bytes.is_some(),
            "published paged OpaqueBytes V2 cursor or root is invalid");
        let bytes = v2_reconstruct(map)?;
        let root_field = root_bytes.expect("checked Some above");
        ensure!(root_field == expected_root,
            "paged OpaqueBytes V2 stored root differs from expected root");
        ensure!(transcript(&bytes)? == root_field,
            "paged OpaqueBytes V2 root differs from reconstructed pages");
        return Ok(Some(bytes));
    }
    ensure!(root_bytes.is_none(), "unpublished paged OpaqueBytes V2 root is Field aligned");
    Ok(Some(Vec::new()))
}

fn v2_state_values(
    state: &ChargedState<Db>,
) -> Result<&storage::storage::Array<StateValue<Db>>> {
    let StateValue::Array(values) = state.get_ref() else {
        bail!("paged OpaqueBytes V2 state is not an Array")
    };
    Ok(values)
}

fn v2_metadata_unchanged(
    old: &ChargedState<Db>,
    new: &ChargedState<Db>,
    slots: &[usize],
) -> Result<bool> {
    let old_values = v2_state_values(old)?;
    let new_values = v2_state_values(new)?;
    for slot in slots.iter().skip(3) {
        ensure!(old_values.get(*slot).is_some() && new_values.get(*slot).is_some(),
            "paged OpaqueBytes V2 metadata slot missing during transition");
        if old_values.get(*slot) != new_values.get(*slot) {
            return Ok(false);
        }
    }
    Ok(true)
}

fn v2_map_prefix_unchanged(
    old: &ChargedState<Db>,
    new: &ChargedState<Db>,
    pages_slot: usize,
    old_count: usize,
    new_count: usize,
) -> Result<bool> {
    let old_map = v2_pages_map(old, pages_slot)?;
    let new_map = v2_pages_map(new, pages_slot)?;
    ensure!(new_count >= old_count, "paged OpaqueBytes V2 page Map shrank");
    for index in 0..old_count {
        if old_map.get(&key(index as u64)) != new_map.get(&key(index as u64)) {
            return Ok(false);
        }
    }
    for index in old_count..new_count {
        if old_map.get(&key(index as u64)).is_some() {
            return Ok(false);
        }
    }
    Ok(true)
}

fn validate_declared_v2_transition(
    plan: &Plan,
    before: &ChargedState<Db>,
    after: &ChargedState<Db>,
) -> Result<()> {
    let Some(binding) = plan.paged_opaque_v2.first() else {
        return Ok(());
    };
    declared_v2_raw(plan, before)?;
    declared_v2_raw(plan, after)?;
    let slots = binding
        .state_names()
        .into_iter()
        .map(|name| state_slot(plan, name))
        .collect::<Result<Vec<_>>>()?;
    let [root_slot, pages_slot, marker_slot, ..] = slots.as_slice() else {
        unreachable!("V2 binding field count is fixed")
    };
    let old_values = v2_state_values(before)?;
    let new_values = v2_state_values(after)?;
    let old_root = old_values
        .get(*root_slot)
        .ok_or_else(|| anyhow!("prior paged OpaqueBytes V2 root is missing"))?;
    let new_root = new_values
        .get(*root_slot)
        .ok_or_else(|| anyhow!("next paged OpaqueBytes V2 root is missing"))?;
    let old_marker = v2_bool(
        v2_value(before, *marker_slot, "Bool", "field", "marker")?,
        "marker",
    )?;
    let new_marker = v2_bool(
        v2_value(after, *marker_slot, "Bool", "field", "marker")?,
        "marker",
    )?;
    let old_cursor = v2_number(
        v2_value(before, slots[6], "UIntRange<18446744073709551616>", "field", "cursor")?,
        "cursor",
    )?;
    let new_cursor = v2_number(
        v2_value(after, slots[6], "UIntRange<18446744073709551616>", "field", "cursor")?,
        "cursor",
    )?;
    let old_length = v2_number(
        v2_value(before, slots[7], "UIntRange<18446744073709551616>", "field", "logicalLength")?,
        "logicalLength",
    )?;
    let new_length = v2_number(
        v2_value(after, slots[7], "UIntRange<18446744073709551616>", "field", "logicalLength")?,
        "logicalLength",
    )?;
    let old_count = old_cursor * 4;
    let new_count = if new_marker { 1028 } else { new_cursor * 4 };
    let cells_unchanged = v2_metadata_unchanged(before, after, &slots)?;
    let maps_unchanged = old_values.get(*pages_slot) == new_values.get(*pages_slot);
    let root_unchanged = old_root == new_root;
    let field_root_before = matches!(old_root, StateValue::Cell(cell)
        if cell.alignment == Alignment::singleton(AlignmentAtom::Field));

    if field_root_before {
        ensure!(new_marker && old_marker && root_unchanged && maps_unchanged && cells_unchanged,
            "published paged OpaqueBytes V2 state changed");
        return Ok(());
    }

    if new_marker {
        ensure!(!old_marker && new_cursor == 256 && old_cursor == 256
            && old_length == MAX_UPLOAD_BYTES && new_length == MAX_UPLOAD_BYTES
            && cells_unchanged
            && v2_map_prefix_unchanged(before, after, *pages_slot, 1024, 1028)?,
            "paged OpaqueBytes V2 publication transition is invalid");
        return Ok(());
    }

    ensure!(!old_marker && root_unchanged,
        "unpublished paged OpaqueBytes V2 root or marker changed");
    if cells_unchanged && maps_unchanged {
        return Ok(());
    }
    if old_length == 0 {
        ensure!(new_length == MAX_UPLOAD_BYTES && old_cursor == 0 && new_cursor == 0
            && maps_unchanged,
            "paged OpaqueBytes V2 begin transition is invalid");
        return Ok(());
    }
    ensure!(old_length == MAX_UPLOAD_BYTES && new_length == MAX_UPLOAD_BYTES
        && old_cursor < 256 && new_cursor == old_cursor + 1
        && !cells_unchanged
        && v2_map_prefix_unchanged(before, after, *pages_slot, old_count, new_count)?,
        "paged OpaqueBytes V2 stage transition is invalid");
    let stable_slots = [slots[3], slots[4], slots[5], slots[7], slots[15]];
    for slot in stable_slots {
        ensure!(old_values.get(slot) == new_values.get(slot),
            "paged OpaqueBytes V2 stage changed owner, session, length, or expected root");
    }
    Ok(())
}

pub(crate) fn validate_declared_transition(
    plan: &Plan,
    before: &ChargedState<Db>,
    after: &ChargedState<Db>,
) -> Result<()> {
    if let Some((root_slot, pages_slot, marker_slot)) = declared_slots(plan)? {
        let StateValue::Array(old) = before.get_ref() else {
            bail!("invalid prior paged state")
        };
        let StateValue::Array(new) = after.get_ref() else {
            bail!("invalid next paged state")
        };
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
    }
    validate_declared_v2_transition(plan, before, after)?;
    validate_declared_state(plan, after)
}

pub(crate) fn read_declared(
    plan: &Plan,
    state: &ChargedState<Db>,
    slot: usize,
) -> Result<Option<Value>> {
    if let Some((root, _, _)) = declared_slots(plan)? {
        if root == slot {
            return Ok(declared_raw(plan, state)?.map(Value::OpaqueBytes));
        }
    }
    let Some(binding) = plan.paged_opaque_v2.first() else {
        return Ok(None);
    };
    if state_slot(plan, &binding.root)? != slot {
        return Ok(None);
    }
    Ok(declared_v2_raw(plan, state)?.map(Value::OpaqueBytes))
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

#[cfg(all(test, feature = "zkir-330"))]
mod v2_reconstruct_tests {
    use super::*;
    use serde_json::json;

    fn plan() -> Plan {
        serde_json::from_value(json!({
            "schemaVersion": 1,
            "target": crate::profile::NAME,
            "targetProfile": crate::profile::target_json(),
            "opaqueBytesCodec": crate::OPAQUE_BYTES_CODEC,
            "pagedOpaqueV2": [{
                "root": "root",
                "pages": "pages",
                "marker": "published",
                "owner": "owner",
                "ownerIsContract": "ownerKind",
                "session": "session",
                "cursor": "cursor",
                "logicalLength": "logicalLength",
                "lane0": "lane0",
                "lane1": "lane1",
                "lane2": "lane2",
                "pendingRatePresent": "pendingRatePresent",
                "pendingRateField": "pendingRateField",
                "rawCarry": "rawCarry",
                "carryLength": "carryLength",
                "expectedRoot": "expectedRoot",
                "layout": "opaque-bytes-full-width-stream-v2"
            }],
            "entrypoint": "stream",
            "circuit": {"inputs": [], "outputs": []},
            "state": [
                {"name":"root", "kind":{"cell":"OpaqueBytes"}},
                {"name":"pages", "kind":{"map":["Native", "Bytes<1023>"]}},
                {"name":"published", "kind":{"cell":"Bool"}},
                {"name":"owner", "kind":{"cell":"Bytes<32>"}},
                {"name":"ownerKind", "kind":{"cell":"Bool"}},
                {"name":"session", "kind":{"cell":"Bytes<32>"}},
                {"name":"cursor", "kind":{"cell":"UIntRange<18446744073709551616>"}},
                {"name":"logicalLength", "kind":{"cell":"UIntRange<18446744073709551616>"}},
                {"name":"lane0", "kind":{"cell":"Native"}},
                {"name":"lane1", "kind":{"cell":"Native"}},
                {"name":"lane2", "kind":{"cell":"Native"}},
                {"name":"pendingRatePresent", "kind":{"cell":"Bool"}},
                {"name":"pendingRateField", "kind":{"cell":"Native"}},
                {"name":"rawCarry", "kind":{"cell":"Bytes<30>"}},
                {"name":"carryLength", "kind":{"cell":"UIntRange<256>"}},
                {"name":"expectedRoot", "kind":{"cell":"Native"}}
            ],
            "operations": [],
            "reads": [],
            "nativeRelation": {
                "version": {"major": 3, "minor": 3},
                "do_communications_commitment": true,
                "instructions": [], "inputs": [], "outputs": []
            }
        }))
        .unwrap()
    }

    fn stage_chunk(stage: usize, offset: usize) -> Vec<u8> {
        (0..1023)
            .map(|byte| ((stage * 17 + offset * 61 + byte * 13) % 251) as u8)
            .collect()
    }

    fn tail_chunk(offset: usize) -> Vec<u8> {
        (0..256)
            .map(|byte| ((offset * 47 + byte * 11 + 5) % 251) as u8)
            .collect()
    }

    #[test]
    fn deployment_initializer_builds_only_the_canonical_empty_upload_state() {
        let plan = plan();
        let initialization = crate::constructor::PagedOpaqueV2DeploymentInit {
            owner: [7; 32],
            owner_is_contract: true,
            session: [9; 32],
            expected_root: Fr::from(17u64),
        };
        let state = crate::constructor::construct_paged_opaque_v2_initial_state(
            &plan,
            &initialization,
        )
        .unwrap();

        assert_eq!(declared_v2_raw(&plan, &state).unwrap(), Some(Vec::new()));
        validate_v2_initial_state(
            &plan,
            &state,
            &initialization.owner,
            initialization.owner_is_contract,
            &initialization.session,
            initialization.expected_root,
        )
        .unwrap();
    }

    #[test]
    fn deployment_state_validator_rejects_a_structurally_valid_progressed_upload() {
        let plan = plan();
        let initialization = crate::constructor::PagedOpaqueV2DeploymentInit {
            owner: [7; 32],
            owner_is_contract: false,
            session: [9; 32],
            expected_root: Fr::from(17u64),
        };
        let progressed = active_state_after_one_stage(&initialization);

        assert_eq!(declared_v2_raw(&plan, &progressed).unwrap(), Some(Vec::new()));
        assert!(validate_v2_initial_state(
            &plan,
            &progressed,
            &initialization.owner,
            initialization.owner_is_contract,
            &initialization.session,
            initialization.expected_root,
        )
        .is_err());
    }

    #[test]
    fn deployment_initializer_rejects_zero_identity_and_unbound_progress_configs() {
        let plan = plan();
        let mut initialization = crate::constructor::PagedOpaqueV2DeploymentInit {
            owner: [7; 32],
            owner_is_contract: false,
            session: [9; 32],
            expected_root: Fr::from(17u64),
        };
        initialization.owner = [0; 32];
        assert!(crate::constructor::construct_paged_opaque_v2_initial_state(
            &plan,
            &initialization,
        )
        .is_err());

        initialization.owner = [7; 32];
        initialization.session = [0; 32];
        assert!(crate::constructor::construct_paged_opaque_v2_initial_state(
            &plan,
            &initialization,
        )
        .is_err());

        initialization.session = [9; 32];
        let mut supplied_progress = v2_initial_state_config(
            &plan,
            &initialization.owner,
            initialization.owner_is_contract,
            &initialization.session,
            initialization.expected_root,
        )
        .unwrap();
        supplied_progress.insert("cursor".into(), Json::String("1".into()));
        assert!(crate::constructor::deployment_state(&plan, &supplied_progress).is_err());
    }

    #[test]
    fn deployment_initializer_rejects_extra_slots_and_source_constructors() {
        let initialization = crate::constructor::PagedOpaqueV2DeploymentInit {
            owner: [7; 32],
            owner_is_contract: false,
            session: [9; 32],
            expected_root: Fr::from(17u64),
        };
        let mut extra_slot = plan();
        extra_slot.state.push(
            serde_json::from_value(json!({
                "name": "unbound",
                "kind": {"cell": "Bool"}
            }))
            .unwrap(),
        );
        assert!(crate::constructor::construct_paged_opaque_v2_initial_state(
            &extra_slot,
            &initialization,
        )
        .is_err());

        let mut constructor_plan = plan();
        constructor_plan.constructor = Some(
            serde_json::from_value(json!({"parameters":[], "initializers":[]})).unwrap(),
        );
        assert!(crate::constructor::construct_paged_opaque_v2_initial_state(
            &constructor_plan,
            &initialization,
        )
        .is_err());
        assert!(crate::constructor::construct_state(&constructor_plan, &BTreeMap::new()).is_err());
    }

    #[test]
    fn deployment_state_validator_binds_all_nominated_metadata() {
        let plan = plan();
        let initialization = crate::constructor::PagedOpaqueV2DeploymentInit {
            owner: [7; 32],
            owner_is_contract: false,
            session: [9; 32],
            expected_root: Fr::from(17u64),
        };
        let state = crate::constructor::construct_paged_opaque_v2_initial_state(
            &plan,
            &initialization,
        )
        .unwrap();

        for (slot, value) in [
            (3, bytes_cell(vec![8; 32], "bytes32")),
            (4, scalar_cell(Value::Bool(true), "field")),
            (5, bytes_cell(vec![10; 32], "bytes32")),
            (
                15,
                scalar_cell(Value::Native(Fr::from(18u64)), "field"),
            ),
        ] {
            let StateValue::Array(values) = state.get_ref() else {
                unreachable!()
            };
            let mut values = values.clone();
            values = values.insert(slot, value).unwrap();
            let changed = ChargedState::new(StateValue::Array(values));
            assert!(validate_v2_initial_state(
                &plan,
                &changed,
                &initialization.owner,
                initialization.owner_is_contract,
                &initialization.session,
                initialization.expected_root,
            )
            .is_err());
        }
    }

    fn bytes_cell(bytes: Vec<u8>, alignment: &str) -> StateValue<Db> {
        StateValue::Cell(Sp::new(
            crate::aligned(&Value::Bytes(bytes), alignment).unwrap(),
        ))
    }

    fn active_state_after_one_stage(
        initialization: &crate::constructor::PagedOpaqueV2DeploymentInit,
    ) -> ChargedState<Db> {
        let mut pages = HashMap::default();
        for offset in 0..4 {
            pages = pages.insert(
                key(offset as u64),
                bytes_cell(stage_chunk(0, offset), "bytes:1023"),
            );
        }
        let values = vec![
            scalar_cell(Value::OpaqueBytes(Vec::new()), "compress"),
            StateValue::Map(pages),
            scalar_cell(Value::Bool(false), "field"),
            bytes_cell(initialization.owner.to_vec(), "bytes32"),
            scalar_cell(Value::Bool(initialization.owner_is_contract), "field"),
            bytes_cell(initialization.session.to_vec(), "bytes32"),
            uint_cell("UIntRange<18446744073709551616>", 1),
            uint_cell("UIntRange<18446744073709551616>", MAX_UPLOAD_BYTES),
            scalar_cell(Value::Native(Fr::from(0u64)), "field"),
            scalar_cell(Value::Native(Fr::from(0u64)), "field"),
            scalar_cell(Value::Native(Fr::from(0u64)), "field"),
            scalar_cell(Value::Bool(true), "field"),
            scalar_cell(Value::Native(Fr::from(1_048_577u64)), "field"),
            bytes_cell(vec![2; 30], "bytes:30"),
            uint_cell("UIntRange<256>", 30),
            scalar_cell(Value::Native(initialization.expected_root), "field"),
        ];
        ChargedState::new(StateValue::Array(values.into_iter().collect()))
    }

    fn scalar_cell(value: Value, alignment: &str) -> StateValue<Db> {
        StateValue::Cell(Sp::new(crate::aligned(&value, alignment).unwrap()))
    }

    fn uint_cell(ty: &str, number: usize) -> StateValue<Db> {
        let value = crate::input_value(ty, &json!(number.to_string())).unwrap();
        scalar_cell(value, "field")
    }

    #[test]
    fn published_v2_reconstruction_preserves_chunk_order_and_root() {
        let mut pages = HashMap::default();
        for stage in 0..256 {
            for offset in 0..4 {
                pages = pages.insert(
                    key((stage * 4 + offset) as u64),
                    bytes_cell(stage_chunk(stage, offset), "bytes:1023"),
                );
            }
        }

        let mut expected = Vec::with_capacity(MAX_UPLOAD_BYTES);
        for offset in 0..4 {
            let tail = tail_chunk(offset);
            let mut page = tail.clone();
            page.resize(1023, 0);
            pages = pages.insert(key((1024 + offset) as u64), bytes_cell(page, "bytes:1023"));
            expected.extend_from_slice(&tail);
        }
        for stage in (0..256).rev() {
            for offset in 0..4 {
                expected.extend_from_slice(&stage_chunk(stage, offset));
            }
        }
        assert_eq!(expected.len(), MAX_UPLOAD_BYTES);
        let root = transcript(&expected).unwrap();
        let mut values = vec![
            scalar_cell(Value::Native(root), "field"),
            StateValue::Map(pages),
            scalar_cell(Value::Bool(true), "field"),
            bytes_cell(vec![1; 32], "bytes32"),
            scalar_cell(Value::Bool(false), "field"),
            bytes_cell(vec![2; 32], "bytes32"),
            uint_cell("UIntRange<18446744073709551616>", 256),
            uint_cell("UIntRange<18446744073709551616>", MAX_UPLOAD_BYTES),
            scalar_cell(Value::Native(Fr::from(0u64)), "field"),
            scalar_cell(Value::Native(Fr::from(0u64)), "field"),
            scalar_cell(Value::Native(Fr::from(0u64)), "field"),
            scalar_cell(Value::Bool(true), "field"),
            scalar_cell(Value::Native(Fr::from(0u64)), "field"),
            bytes_cell(vec![0; 30], "bytes:30"),
            uint_cell("UIntRange<256>", 30),
            scalar_cell(Value::Native(root), "field"),
        ];
        let state = ChargedState::new(StateValue::Array(values.drain(..).collect()));

        let reconstructed = declared_v2_raw(&plan(), &state).unwrap().unwrap();
        assert_eq!(transcript(&reconstructed).unwrap(), root);
        assert_eq!(reconstructed, expected);
    }
}
