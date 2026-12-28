use super::*;

pub(super) fn validate_ordered_action_targets(
    plan: &Plan,
    actions: &[ConstructorAction],
    initialized: &mut BTreeSet<String>,
) -> Result<()> {
    for action in actions {
        match action {
            ConstructorAction::Step { effect, .. } => {
                if !matches!(effect, ConstructorStep::Require { .. }) {
                    effect.target(plan)?;
                }
            }
            ConstructorAction::MerkleInsert { state, .. } => {
                merkle_slot(plan, state)?;
            }
            ConstructorAction::MapInsert { state, .. } => {
                flat_map_slot(plan, state)?;
            }
            ConstructorAction::InitializeNestedMap { state, .. }
            | ConstructorAction::InsertNestedScalarMap { state, .. } => {
                nested_scalar_map_slot(plan, state)?;
            }
            ConstructorAction::InsertRecordKeyMap {
                state,
                fields,
                value,
                ..
            } => {
                let (_, key_schema, expected_schema) = record_key_map_slot(plan, state)?;
                ensure!(
                    fields.len() == key_schema.fields.len(),
                    "constructor record-key Map key field count mismatch"
                );
                match (value, expected_schema) {
                    (
                        RecordKeyMapValue::Scalar { value_type, .. },
                        RecordKeyMapValueSchema::Scalar(expected_type),
                    ) => ensure!(
                        ScalarType::parse(value_type)? == expected_type,
                        "constructor record-key Map value type mismatch"
                    ),
                    (
                        RecordKeyMapValue::Record { fields },
                        RecordKeyMapValueSchema::Record(schema),
                    ) => ensure!(
                        fields.len() == schema.fields.len(),
                        "constructor record-key Map value field count mismatch"
                    ),
                    _ => bail!("constructor record-key Map value shape mismatch"),
                }
            }
            ConstructorAction::CounterIncrement { state, .. } => {
                constructor_counter_slot(plan, state)?;
            }
            ConstructorAction::InitializeCellFromCounter { state, counter } => {
                constructor_counter_slot(plan, counter)?;
                constructor_counter_cell_slot(plan, state)?;
                ensure!(
                    initialized.insert(state.clone()),
                    "duplicate constructor initializer"
                );
            }
            ConstructorAction::InitializeRecordCell { state, .. } => {
                record_cell_slot(plan, state)?;
                ensure!(
                    initialized.insert(state.clone()),
                    "duplicate constructor initializer"
                );
            }
            ConstructorAction::PushRecordList { state, fields, .. } => {
                let (_, schema) = record_list_slot(plan, state)?;
                ensure!(
                    fields.len() == schema.fields.len(),
                    "record expression count mismatch"
                );
            }
            ConstructorAction::InsertRecordSet { state, fields, .. } => {
                let (_, schema) = record_set_slot(plan, state)?;
                ensure!(
                    fields.len() == schema.fields.len(),
                    "record expression count mismatch"
                );
            }
            ConstructorAction::InsertRecordMap { state, .. } => {
                record_map_slot(plan, state)?;
            }
            ConstructorAction::InitializeCellFromMapMember { state, map, .. } => {
                flat_map_slot(plan, map)?;
                let declaration = plan
                    .state
                    .iter()
                    .find(|declaration| declaration.name == *state)
                    .ok_or_else(|| anyhow!("unknown constructor state cell"))?;
                ensure!(
                    declaration.sealed
                        && declaration
                            .kind
                            .as_object()
                            .is_some_and(|kind| kind.len() == 1)
                        && declaration.kind.get("cell").and_then(Json::as_str) == Some("Bool"),
                    "constructor Map membership initializer requires a sealed Bool cell"
                );
                ensure!(
                    initialized.insert(state.clone()),
                    "duplicate constructor initializer"
                );
            }
        }
    }
    Ok(())
}

impl ConstructorStep {
    fn target(&self, plan: &Plan) -> Result<usize> {
        let name = match self {
            Self::Require { .. } => bail!("assertion has no storage"),
            Self::Read { state, .. }
            | Self::Lookup { state, .. }
            | Self::Member { state, .. }
            | Self::Insert { state, .. }
            | Self::Remove { state, .. }
            | Self::PushFront { state, .. }
            | Self::Reset { state }
            | Self::Decrement { state, .. } => state,
        };
        let slot = plan
            .state
            .iter()
            .position(|decl| &decl.name == name)
            .ok_or_else(|| anyhow!("unknown constructor step target"))?;
        let decl = &plan.state[slot];
        let valid = match self {
            Self::Read { .. } => constructor_counter(decl) || cell_type(decl).is_ok(),
            Self::Lookup { .. } => flat_map_types(decl)?.is_some(),
            Self::Insert { .. } => root_scalar_set_type(decl)?.is_some(),
            Self::Remove { .. } | Self::Member { .. } => {
                root_scalar_set_type(decl)?.is_some() || flat_map_types(decl)?.is_some()
            }
            Self::Reset { .. } => {
                constructor_counter(decl)
                    || root_scalar_set_type(decl)?.is_some()
                    || flat_map_types(decl)?.is_some()
            }
            Self::PushFront { .. } => flat_scalar_list_type(decl)?.is_some(),
            Self::Decrement { .. } => constructor_counter(decl),
            Self::Require { .. } => false,
        };
        ensure!(valid, "constructor step target type mismatch");
        Ok(slot)
    }

    pub(super) fn apply(
        &self,
        plan: &Plan,
        slots: &mut [StateValue<Db>],
        env: &mut BTreeMap<String, Value>,
        active: bool,
    ) -> Result<()> {
        if let Self::Require { condition } = self {
            if !active {
                return Ok(());
            }
            ensure!(
                matches!(evaluate(condition, env)?, Value::Bool(true)),
                "constructor assertion failed"
            );
            return Ok(());
        }
        let slot = self.target(plan)?;
        let decl = &plan.state[slot];
        let decode = |cell: &StateValue<Db>, ty: &ScalarType| -> Result<Value> {
            let StateValue::Cell(value) = cell else {
                bail!("constructor lookup expected a cell")
            };
            crate::value::encoding::decode_state_cell(
                value,
                &crate::value::record_type_name(ty)?,
                &crate::value::encoding::stored_alignment(ty),
            )
        };
        let (name, result) = match self {
            Self::Read { destination, .. } => {
                let ty = if constructor_counter(decl) {
                    "UIntRange<18446744073709551616>"
                } else {
                    cell_type(decl)?
                };
                let value = if active {
                    decode(&slots[slot], &ScalarType::parse(ty)?)?
                } else {
                    crate::value::inactive_read_value(ty)?
                };
                (destination, value)
            }
            Self::Lookup { destination, .. } if !active => {
                let ty = decl.kind["map"][1]
                    .as_str()
                    .ok_or_else(|| anyhow!("invalid constructor Map value schema"))?;
                (destination, crate::value::inactive_read_value(ty)?)
            }
            Self::Member { destination, .. } if !active => (destination, Value::Bool(false)),
            _ if !active => return Ok(()),
            Self::PushFront { value, .. } => {
                let element_type = flat_scalar_list_type(decl)?
                    .ok_or_else(|| anyhow!("constructor List push requires a flat scalar List"))?;
                let value = evaluate(value, env)?;
                ensure!(
                    value.scalar_type() == element_type,
                    "constructor List value type mismatch"
                );
                value.validate()?;
                return push_list_head(
                    slots,
                    slot,
                    crate::value::encoding::aligned_storage_cell(&value)?,
                );
            }
            Self::Decrement { amount, .. } => {
                let value = constructor_counter_value(&slots[slot])?
                    .checked_sub(counter_increment_amount(amount, env)?)
                    .ok_or_else(|| anyhow!("constructor Counter underflow"))?;
                slots[slot] = StateValue::Cell(Sp::new(AlignedValue::from(value)));
                return Ok(());
            }
            Self::Reset { .. } => {
                slots[slot] = if constructor_counter(decl) {
                    StateValue::Cell(Sp::new(AlignedValue::from(0u64)))
                } else {
                    StateValue::Map(HashMap::new())
                };
                return Ok(());
            }
            Self::Lookup { key, .. }
            | Self::Member { key, .. }
            | Self::Insert { key, .. }
            | Self::Remove { key, .. } => {
                let key_type = match root_scalar_set_type(decl)? {
                    Some(ty) => ty,
                    None => flat_map_slot(plan, &decl.name)?.1,
                };
                let key = constructor_nested_key(key, env, key_type)?;
                let StateValue::Map(map) = &slots[slot] else {
                    bail!("constructor expected a collection")
                };
                match self {
                    Self::Member { destination, .. } => {
                        (destination, Value::Bool(map.get(&key).is_some()))
                    }
                    Self::Lookup { destination, .. } => {
                        let value = map
                            .get(&key)
                            .ok_or_else(|| anyhow!("constructor lookup missing key"))?;
                        (
                            destination,
                            decode(&value, &flat_map_slot(plan, &decl.name)?.2)?,
                        )
                    }
                    Self::Insert { .. } => {
                        slots[slot] = StateValue::Map(map.insert(key, StateValue::Null));
                        return Ok(());
                    }
                    Self::Remove { .. } => {
                        slots[slot] = StateValue::Map(map.remove(&key));
                        return Ok(());
                    }
                    _ => bail!("invalid constructor collection operation"),
                }
            }
            Self::Require { .. } => bail!("invalid constructor action"),
        };
        ensure!(
            !name.is_empty() && !env.contains_key(name),
            "duplicate constructor read binding"
        );
        env.insert(name.clone(), result);
        Ok(())
    }
}

pub(super) fn apply_ordered_actions(
    plan: &Plan,
    actions: &[ConstructorAction],
    environment: &BTreeMap<String, Value>,
    state: ChargedState<Db>,
) -> Result<ChargedState<Db>> {
    if actions.is_empty() {
        return Ok(state);
    }
    let mut slots = split_root(
        state.get_ref(),
        crate::ledger_schema::key_codec::root_entries(plan),
    )?;
    let mut bindings = environment.clone();
    for action in actions {
        let environment = &bindings;
        match action {
            ConstructorAction::Step { effect, guard } => {
                let context = match effect {
                    ConstructorStep::PushFront { .. } => "constructor List push",
                    _ => "constructor step",
                };
                let active = constructor_guard_enabled(guard.as_ref(), environment, context)?;
                effect.apply(plan, &mut slots, &mut bindings, active)?;
            }
            ConstructorAction::MerkleInsert { state, hash, index } => {
                let (slot, depth, historic) = merkle_slot(plan, state)?;
                let (tree, count, history) =
                    crate::native_state::merkle_tree_parts(&slots[slot], depth, historic)?;
                let position = match index {
                    None => count,
                    Some(expr) => {
                        let Value::UInt { number, maximum } = evaluate(expr, environment)? else {
                            bail!("MerkleTree insertion index must be UInt64")
                        };
                        ensure!(
                            maximum == u64::MAX.into(),
                            "MerkleTree insertion index must be UInt64"
                        );
                        u64::try_from(number)?
                    }
                };
                ensure!(
                    position < 1u64 << depth,
                    "MerkleTree insertion exceeds capacity"
                );
                let Value::Bytes(bytes) = evaluate(hash, environment)? else {
                    bail!("MerkleTree insertion requires Bytes32")
                };
                let digest = base_crypto::hash::HashOutput(
                    bytes
                        .try_into()
                        .map_err(|_| anyhow!("MerkleTree insertion requires Bytes32"))?,
                );
                let updated = tree
                    .try_update_hash(position, digest, ())
                    .map_err(|_| anyhow!("invalid constructor MerkleTree update"))?
                    .rehash();
                let root = updated
                    .root()
                    .ok_or_else(|| anyhow!("missing MerkleTree root"))?;
                let mut parts = vec![
                    StateValue::BoundedMerkleTree(updated),
                    StateValue::Cell(Sp::new(count.max(position + 1).into())),
                ];
                if let Some(roots) = history {
                    parts.push(StateValue::Map(
                        roots.insert(crate::field_value(root.0), StateValue::Null),
                    ));
                }
                slots[slot] = StateValue::Array(parts.into());
            }
            ConstructorAction::MapInsert {
                state: map_name,
                key,
                value,
                guard,
            } => {
                if !constructor_guard_enabled(
                    guard.as_ref(),
                    environment,
                    "constructor Map insert",
                )? {
                    continue;
                }
                let (slot, key, value) =
                    evaluate_map_insert(plan, map_name, key, value, environment)?;
                let Some(StateValue::Map(map)) = slots.get(slot) else {
                    bail!("constructor Map state requires map storage")
                };
                let map = map.insert(key, StateValue::Cell(Sp::new(value)));
                slots[slot] = StateValue::Map(map);
            }
            ConstructorAction::InitializeNestedMap { state, owner } => {
                let slot = nested_scalar_map_slot(plan, state)?;
                let owner = constructor_nested_key(owner, environment, ScalarType::Bytes32)?;
                let Some(StateValue::Map(owners)) = slots.get(slot) else {
                    bail!("constructor nested Map state requires map storage")
                };
                if let Some(child) = owners.get(&owner) {
                    ensure!(
                        matches!(&*child, StateValue::Map(_)),
                        "constructor nested Map owner must contain a child Map"
                    );
                }
                let owners = owners.insert(owner, StateValue::Map(HashMap::new()));
                slots[slot] = StateValue::Map(owners);
            }
            ConstructorAction::InsertNestedScalarMap {
                state,
                owner,
                key,
                value_type,
                value,
            } => {
                let slot = nested_scalar_map_slot(plan, state)?;
                ensure!(
                    ScalarType::parse(value_type)? == ScalarType::Native,
                    "constructor nested Map value type mismatch"
                );
                let owner = constructor_nested_key(owner, environment, ScalarType::Bytes32)?;
                let key = constructor_nested_key(key, environment, ScalarType::Native)?;
                let value = evaluate(value, environment)?;
                ensure!(
                    value.scalar_type() == ScalarType::Native,
                    "constructor nested Map value type mismatch"
                );
                value.validate()?;
                let value = crate::value::encoding::aligned_storage_cell(&value)?;
                let Some(StateValue::Map(owners)) = slots.get(slot) else {
                    bail!("constructor nested Map state requires map storage")
                };
                let Some(child) = owners.get(&owner) else {
                    bail!("constructor nested Map owner must be initialized before insertion")
                };
                let StateValue::Map(children) = &*child else {
                    bail!("constructor nested Map owner must contain a child Map")
                };
                let children = children.insert(key, StateValue::Cell(Sp::new(value)));
                let owners = owners.insert(owner, StateValue::Map(children));
                slots[slot] = StateValue::Map(owners);
            }
            ConstructorAction::CounterIncrement {
                state: counter_name,
                amount,
                guard,
            } => {
                if !constructor_guard_enabled(
                    guard.as_ref(),
                    environment,
                    "constructor Counter increment",
                )? {
                    continue;
                }
                let amount = counter_increment_amount(amount, environment)?;

                let slot = constructor_counter_slot(plan, counter_name)?;
                let current = slots
                    .get(slot)
                    .ok_or_else(|| anyhow!("constructor Counter slot is outside state"))?;
                let current = constructor_counter_value(current)?;
                let total = current
                    .checked_add(amount)
                    .ok_or_else(|| anyhow!("constructor Counter sum exceeds UInt64"))?;
                slots[slot] = StateValue::Cell(Sp::new(AlignedValue::from(total)));
            }
            ConstructorAction::InitializeCellFromCounter {
                state: cell_name,
                counter: counter_name,
            } => {
                let counter_slot = constructor_counter_slot(plan, counter_name)?;
                let counter = slots
                    .get(counter_slot)
                    .ok_or_else(|| anyhow!("constructor Counter slot is outside state"))?;
                let counter = constructor_counter_value(counter)?;
                let value = input_value(
                    "UIntRange<18446744073709551616>",
                    &json!(counter.to_string()),
                )?;
                let value = crate::value::encoding::aligned_storage_cell(&value)?;
                let cell_slot = constructor_counter_cell_slot(plan, cell_name)?;
                slots[cell_slot] = StateValue::Cell(Sp::new(value));
            }
            ConstructorAction::InitializeRecordCell {
                state: cell_name,
                fields,
            } => {
                let (slot, schema) = record_cell_slot(plan, cell_name)?;
                let values = crate::ledger_schema::record_values::record_values_from_expressions(
                    &schema,
                    fields,
                    environment,
                )?;
                let value =
                    crate::ledger_schema::record_values::aligned_record_value(&schema, &values)?;
                slots[slot] = StateValue::Cell(Sp::new(value));
            }
            ConstructorAction::InsertRecordKeyMap {
                state: map_name,
                fields,
                value,
                guard,
            } => {
                if !constructor_guard_enabled(
                    guard.as_ref(),
                    environment,
                    "constructor record-key Map insert",
                )? {
                    continue;
                }
                let (slot, schema, value_schema) = record_key_map_slot(plan, map_name)?;
                let key_values =
                    crate::ledger_schema::record_values::record_values_from_expressions(
                        &schema,
                        fields,
                        environment,
                    )?;
                let key = crate::ledger_schema::record_values::aligned_record_value(
                    &schema,
                    &key_values,
                )?;
                let value = match (value, value_schema) {
                    (
                        RecordKeyMapValue::Scalar {
                            value_type,
                            expression,
                        },
                        RecordKeyMapValueSchema::Scalar(expected_type),
                    ) => {
                        ensure!(
                            ScalarType::parse(value_type)? == expected_type,
                            "constructor record-key Map value type mismatch"
                        );
                        let value = evaluate(expression, environment)?;
                        ensure!(
                            value.scalar_type() == expected_type,
                            "constructor record-key Map value type mismatch"
                        );
                        value.validate()?;
                        crate::value::encoding::aligned_storage_cell(&value)?
                    }
                    (
                        RecordKeyMapValue::Record { fields },
                        RecordKeyMapValueSchema::Record(value_schema),
                    ) => {
                        let values =
                            crate::ledger_schema::record_values::record_values_from_expressions(
                                &value_schema,
                                fields,
                                environment,
                            )?;
                        crate::ledger_schema::record_values::aligned_record_value(
                            &value_schema,
                            &values,
                        )?
                    }
                    _ => bail!("constructor record-key Map value shape mismatch"),
                };
                let Some(StateValue::Map(map)) = slots.get(slot) else {
                    bail!("constructor record-key Map requires map storage")
                };
                let map = map.insert(key, StateValue::Cell(Sp::new(value)));
                slots[slot] = StateValue::Map(map);
            }
            ConstructorAction::PushRecordList {
                state: list_name,
                fields,
                guard,
            } => {
                if !constructor_guard_enabled(guard.as_ref(), environment, "constructor List push")?
                {
                    continue;
                }
                let (slot, schema) = record_list_slot(plan, list_name)?;
                let values = crate::ledger_schema::record_values::record_values_from_expressions(
                    &schema,
                    fields,
                    environment,
                )?;
                let head =
                    crate::ledger_schema::record_values::aligned_record_value(&schema, &values)?;
                push_list_head(&mut slots, slot, head)?;
            }
            ConstructorAction::InsertRecordSet {
                state: set_name,
                fields,
                guard,
            } => {
                if !constructor_guard_enabled(
                    guard.as_ref(),
                    environment,
                    "constructor record Set insert",
                )? {
                    continue;
                }
                let (slot, schema) = record_set_slot(plan, set_name)?;
                let values = crate::ledger_schema::record_values::record_values_from_expressions(
                    &schema,
                    fields,
                    environment,
                )?;
                let key =
                    crate::ledger_schema::record_values::aligned_record_value(&schema, &values)?;
                let Some(StateValue::Map(set)) = slots.get(slot) else {
                    bail!("constructor record Set requires map storage");
                };
                slots[slot] = StateValue::Map(set.insert(key, StateValue::Null));
            }
            ConstructorAction::InsertRecordMap {
                state: map_name,
                key,
                fields,
                guard,
            } => {
                if !constructor_guard_enabled(
                    guard.as_ref(),
                    environment,
                    "constructor record Map insert",
                )? {
                    continue;
                }
                let (slot, schema) = record_map_slot(plan, map_name)?;
                let key_value = evaluate(key, environment)?;
                ensure!(
                    key_value.scalar_type() == ScalarType::Bytes32,
                    "constructor record Map key type mismatch"
                );
                crate::ledger_schema::paths::validate_ledger_key_value(
                    &ScalarType::Bytes32,
                    &key_value,
                )?;
                let key = crate::value::encoding::aligned(&key_value, "bytes32")?;
                let values = crate::ledger_schema::record_values::record_values_from_expressions(
                    &schema,
                    fields,
                    environment,
                )?;
                let value =
                    crate::ledger_schema::record_values::aligned_record_value(&schema, &values)?;
                let Some(StateValue::Map(map)) = slots.get(slot) else {
                    bail!("constructor record Map state requires map storage")
                };
                let map = map.insert(key, StateValue::Cell(Sp::new(value)));
                slots[slot] = StateValue::Map(map);
            }
            ConstructorAction::InitializeCellFromMapMember {
                state: cell_name,
                map,
                key,
            } => {
                let (map_slot, key_type, _) = flat_map_slot(plan, map)?;
                let key_value = evaluate(key, environment)?;
                ensure!(
                    key_value.scalar_type() == key_type,
                    "constructor Map key type mismatch"
                );
                crate::ledger_schema::paths::validate_ledger_key_value(&key_type, &key_value)?;
                let key = crate::value::encoding::aligned(
                    &key_value,
                    crate::value::encoding::stored_alignment(&key_type).as_ref(),
                )?;
                let Some(StateValue::Map(entries)) = slots.get(map_slot) else {
                    bail!("constructor Map state requires map storage")
                };
                let member = entries.get(&key).is_some();
                let value = crate::value::encoding::aligned_storage_cell(&Value::Bool(member))?;
                let cell_slot = plan
                    .state
                    .iter()
                    .position(|declaration| declaration.name == *cell_name)
                    .ok_or_else(|| anyhow!("unknown constructor state cell"))?;
                slots[cell_slot] = StateValue::Cell(Sp::new(value));
            }
        }
    }
    Ok(ChargedState::new(join_root(slots)))
}
