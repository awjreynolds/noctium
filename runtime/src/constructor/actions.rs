use super::*;

pub(super) fn validate_ordered_action_targets(
    plan: &Plan,
    actions: &[ConstructorAction],
    initialized: &mut BTreeSet<String>,
) -> Result<()> {
    for action in actions {
        validate_ordered_action_target(plan, action, initialized)?;
    }
    Ok(())
}

fn validate_ordered_action_target(
    plan: &Plan,
    action: &ConstructorAction,
    initialized: &mut BTreeSet<String>,
) -> Result<()> {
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
        } => validate_record_key_map_target(plan, state, fields, value)?,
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
    Ok(())
}

fn validate_record_key_map_target(
    plan: &Plan,
    state: &str,
    fields: &[Expr],
    value: &RecordKeyMapValue,
) -> Result<()> {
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
        (RecordKeyMapValue::Record { fields }, RecordKeyMapValueSchema::Record(schema)) => ensure!(
            fields.len() == schema.fields.len(),
            "constructor record-key Map value field count mismatch"
        ),
        _ => bail!("constructor record-key Map value shape mismatch"),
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
                ConstructorRefusal::Assertion
            );
            return Ok(());
        }
        let slot = self.target(plan)?;
        let decl = &plan.state[slot];
        if let Some((name, value)) =
            constructor_step_read(self, plan, decl, slot, slots, env, active)?
        {
            return bind_constructor_step_read(env, &name, value);
        }
        if !active {
            return Ok(());
        }
        apply_constructor_step_mutation(self, plan, decl, slot, slots, env)
    }
}

fn bind_constructor_step_read(
    env: &mut BTreeMap<String, Value>,
    name: &str,
    value: Value,
) -> Result<()> {
    ensure!(
        !name.is_empty() && !env.contains_key(name),
        "duplicate constructor read binding"
    );
    env.insert(name.to_owned(), value);
    Ok(())
}

fn decode_constructor_step_cell(cell: &StateValue<Db>, ty: &ScalarType) -> Result<Value> {
    let StateValue::Cell(value) = cell else {
        bail!("constructor lookup expected a cell")
    };
    crate::value::encoding::decode_state_cell(
        value,
        &crate::value::record_type_name(ty)?,
        &crate::value::encoding::stored_alignment(ty),
    )
}

fn constructor_step_read(
    step: &ConstructorStep,
    plan: &Plan,
    decl: &StateDecl,
    slot: usize,
    slots: &[StateValue<Db>],
    env: &BTreeMap<String, Value>,
    active: bool,
) -> Result<Option<(String, Value)>> {
    match step {
        ConstructorStep::Read { destination, .. } => {
            let ty = if constructor_counter(decl) {
                "UIntRange<18446744073709551616>"
            } else {
                cell_type(decl)?
            };
            let value = if active {
                decode_constructor_step_cell(&slots[slot], &ScalarType::parse(ty)?)?
            } else {
                crate::value::inactive_read_value(ty)?
            };
            Ok(Some((destination.clone(), value)))
        }
        ConstructorStep::Lookup { destination, .. } if !active => {
            let ty = decl.kind["map"][1]
                .as_str()
                .ok_or_else(|| anyhow!("invalid constructor Map value schema"))?;
            Ok(Some((
                destination.clone(),
                crate::value::inactive_read_value(ty)?,
            )))
        }
        ConstructorStep::Member { destination, .. } if !active => {
            Ok(Some((destination.clone(), Value::Bool(false))))
        }
        ConstructorStep::Lookup {
            destination, key, ..
        }
        | ConstructorStep::Member {
            destination, key, ..
        } => {
            let result = read_constructor_collection_step(step, plan, decl, slot, slots, env, key)?;
            Ok(result.map(|value| (destination.clone(), value)))
        }
        _ => Ok(None),
    }
}

fn constructor_collection_entry<'a>(
    plan: &Plan,
    decl: &StateDecl,
    slot: usize,
    slots: &'a [StateValue<Db>],
    env: &BTreeMap<String, Value>,
    expression: &Expr,
) -> Result<(&'a ConstructorMap, AlignedValue)> {
    let key_type = match root_scalar_set_type(decl)? {
        Some(ty) => ty,
        None => flat_map_slot(plan, &decl.name)?.1,
    };
    let key = constructor_nested_key(expression, env, key_type)?;
    let StateValue::Map(map) = &slots[slot] else {
        bail!("constructor expected a collection")
    };
    Ok((map, key))
}

fn read_constructor_collection_step(
    step: &ConstructorStep,
    plan: &Plan,
    decl: &StateDecl,
    slot: usize,
    slots: &[StateValue<Db>],
    env: &BTreeMap<String, Value>,
    key: &Expr,
) -> Result<Option<Value>> {
    let (map, key) = constructor_collection_entry(plan, decl, slot, slots, env, key)?;
    match step {
        ConstructorStep::Member { .. } => Ok(Some(Value::Bool(map.get(&key).is_some()))),
        ConstructorStep::Lookup { .. } => {
            let value = map
                .get(&key)
                .ok_or_else(|| anyhow!("constructor lookup missing key"))?;
            Ok(Some(decode_constructor_step_cell(
                &value,
                &flat_map_slot(plan, &decl.name)?.2,
            )?))
        }
        _ => Ok(None),
    }
}

fn apply_constructor_step_mutation(
    step: &ConstructorStep,
    plan: &Plan,
    decl: &StateDecl,
    slot: usize,
    slots: &mut [StateValue<Db>],
    env: &BTreeMap<String, Value>,
) -> Result<()> {
    match step {
        ConstructorStep::PushFront { value, .. } => {
            apply_constructor_list_push(decl, slot, slots, env, value)
        }
        ConstructorStep::Decrement { amount, .. } => {
            apply_constructor_counter_decrement(slot, slots, env, amount)
        }
        ConstructorStep::Reset { .. } => {
            slots[slot] = if constructor_counter(decl) {
                StateValue::Cell(Sp::new(AlignedValue::from(0u64)))
            } else {
                StateValue::Map(HashMap::new())
            };
            Ok(())
        }
        ConstructorStep::Insert { key, .. } | ConstructorStep::Remove { key, .. } => {
            apply_constructor_collection_mutation(step, plan, decl, slot, slots, env, key)
        }
        _ => bail!("invalid constructor action"),
    }
}

fn apply_constructor_list_push(
    decl: &StateDecl,
    slot: usize,
    slots: &mut [StateValue<Db>],
    env: &BTreeMap<String, Value>,
    expression: &Expr,
) -> Result<()> {
    let element_type = flat_scalar_list_type(decl)?
        .ok_or_else(|| anyhow!("constructor List push requires a flat scalar List"))?;
    let value = evaluate(expression, env)?;
    ensure!(
        value.scalar_type() == element_type,
        "constructor List value type mismatch"
    );
    value.validate()?;
    push_list_head(
        slots,
        slot,
        crate::value::encoding::aligned_storage_cell(&value)?,
    )
}

fn apply_constructor_counter_decrement(
    slot: usize,
    slots: &mut [StateValue<Db>],
    env: &BTreeMap<String, Value>,
    amount: &Expr,
) -> Result<()> {
    let value = constructor_counter_value(&slots[slot])?
        .checked_sub(counter_increment_amount(amount, env)?)
        .ok_or_else(|| anyhow!(ConstructorRefusal::CounterUnderflow))?;
    slots[slot] = StateValue::Cell(Sp::new(AlignedValue::from(value)));
    Ok(())
}

fn apply_constructor_collection_mutation(
    step: &ConstructorStep,
    plan: &Plan,
    decl: &StateDecl,
    slot: usize,
    slots: &mut [StateValue<Db>],
    env: &BTreeMap<String, Value>,
    expression: &Expr,
) -> Result<()> {
    let (map, key) = constructor_collection_entry(plan, decl, slot, slots, env, expression)?;
    slots[slot] = StateValue::Map(match step {
        ConstructorStep::Insert { .. } => map.insert(key, StateValue::Null),
        ConstructorStep::Remove { .. } => map.remove(&key),
        _ => bail!("invalid constructor collection operation"),
    });
    Ok(())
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
        apply_ordered_action(plan, action, &mut slots, &mut bindings)?;
    }
    Ok(ChargedState::new(join_root(slots)))
}

fn apply_ordered_action(
    plan: &Plan,
    action: &ConstructorAction,
    slots: &mut [StateValue<Db>],
    bindings: &mut BTreeMap<String, Value>,
) -> Result<()> {
    match action {
        ConstructorAction::Step { effect, guard } => {
            apply_constructor_step_action(plan, effect, guard, slots, bindings)
        }
        ConstructorAction::MerkleInsert { state, hash, index } => {
            apply_constructor_merkle_insert(plan, state, hash, index.as_ref(), slots, bindings)
        }
        ConstructorAction::MapInsert {
            state,
            key,
            value,
            guard,
        } => apply_constructor_map_insert(plan, state, key, value, guard, slots, bindings),
        ConstructorAction::InitializeNestedMap { state, owner } => {
            initialize_constructor_nested_map(plan, state, owner, slots, bindings)
        }
        ConstructorAction::InsertNestedScalarMap {
            state,
            owner,
            key,
            value_type,
            value,
        } => insert_constructor_nested_scalar_map(
            plan,
            state,
            [owner, key],
            value_type,
            value,
            slots,
            bindings,
        ),
        ConstructorAction::CounterIncrement {
            state,
            amount,
            guard,
        } => increment_constructor_counter(plan, state, amount, guard, slots, bindings),
        ConstructorAction::InitializeCellFromCounter { state, counter } => {
            initialize_constructor_counter_cell(plan, state, counter, slots)
        }
        ConstructorAction::InitializeRecordCell { state, fields } => {
            initialize_constructor_record_cell(plan, state, fields, slots, bindings)
        }
        ConstructorAction::InsertRecordKeyMap {
            state,
            fields,
            value,
            guard,
        } => insert_constructor_record_key_map(plan, state, fields, value, guard, slots, bindings),
        ConstructorAction::PushRecordList {
            state,
            fields,
            guard,
        } => push_constructor_record_list(plan, state, fields, guard, slots, bindings),
        ConstructorAction::InsertRecordSet {
            state,
            fields,
            guard,
        } => insert_constructor_record_set(plan, state, fields, guard, slots, bindings),
        ConstructorAction::InsertRecordMap {
            state,
            key,
            fields,
            guard,
        } => insert_constructor_record_map(plan, state, key, fields, guard, slots, bindings),
        ConstructorAction::InitializeCellFromMapMember { state, map, key } => {
            initialize_constructor_map_member_cell(plan, state, map, key, slots, bindings)
        }
    }
}

fn apply_constructor_step_action(
    plan: &Plan,
    effect: &ConstructorStep,
    guard: &Option<Expr>,
    slots: &mut [StateValue<Db>],
    bindings: &mut BTreeMap<String, Value>,
) -> Result<()> {
    let context = match effect {
        ConstructorStep::PushFront { .. } => "constructor List push",
        _ => "constructor step",
    };
    let active = constructor_guard_enabled(guard.as_ref(), bindings, context)?;
    effect.apply(plan, slots, bindings, active)
}

fn apply_constructor_merkle_insert(
    plan: &Plan,
    state: &str,
    hash: &Expr,
    index: Option<&Expr>,
    slots: &mut [StateValue<Db>],
    bindings: &BTreeMap<String, Value>,
) -> Result<()> {
    let (slot, depth, historic) = merkle_slot(plan, state)?;
    let (tree, count, history) =
        crate::native_state::merkle_tree_parts(&slots[slot], depth, historic)?;
    let position = match index {
        None => count,
        Some(expr) => {
            let Value::UInt { number, maximum } = evaluate(expr, bindings)? else {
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
    let Value::Bytes(bytes) = evaluate(hash, bindings)? else {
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
    Ok(())
}

fn apply_constructor_map_insert(
    plan: &Plan,
    state: &str,
    key: &Expr,
    value: &Expr,
    guard: &Option<Expr>,
    slots: &mut [StateValue<Db>],
    bindings: &BTreeMap<String, Value>,
) -> Result<()> {
    if !constructor_guard_enabled(guard.as_ref(), bindings, "constructor Map insert")? {
        return Ok(());
    }
    let (slot, key, value) = evaluate_map_insert(plan, state, key, value, bindings)?;
    let Some(StateValue::Map(map)) = slots.get(slot) else {
        bail!("constructor Map state requires map storage")
    };
    slots[slot] = StateValue::Map(map.insert(key, StateValue::Cell(Sp::new(value))));
    Ok(())
}

fn initialize_constructor_nested_map(
    plan: &Plan,
    state: &str,
    owner: &Expr,
    slots: &mut [StateValue<Db>],
    bindings: &BTreeMap<String, Value>,
) -> Result<()> {
    let slot = nested_scalar_map_slot(plan, state)?;
    let owner = constructor_nested_key(owner, bindings, ScalarType::Bytes32)?;
    let Some(StateValue::Map(owners)) = slots.get(slot) else {
        bail!("constructor nested Map state requires map storage")
    };
    if let Some(child) = owners.get(&owner) {
        ensure!(
            matches!(&*child, StateValue::Map(_)),
            "constructor nested Map owner must contain a child Map"
        );
    }
    slots[slot] = StateValue::Map(owners.insert(owner, StateValue::Map(HashMap::new())));
    Ok(())
}

fn insert_constructor_nested_scalar_map(
    plan: &Plan,
    state: &str,
    [owner, key]: [&Expr; 2],
    value_type: &str,
    expression: &Expr,
    slots: &mut [StateValue<Db>],
    bindings: &BTreeMap<String, Value>,
) -> Result<()> {
    let slot = nested_scalar_map_slot(plan, state)?;
    ensure!(
        ScalarType::parse(value_type)? == ScalarType::Native,
        "constructor nested Map value type mismatch"
    );
    let owner = constructor_nested_key(owner, bindings, ScalarType::Bytes32)?;
    let key = constructor_nested_key(key, bindings, ScalarType::Native)?;
    let value = evaluate(expression, bindings)?;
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
    slots[slot] = StateValue::Map(owners.insert(owner, StateValue::Map(children)));
    Ok(())
}

fn increment_constructor_counter(
    plan: &Plan,
    state: &str,
    amount: &Expr,
    guard: &Option<Expr>,
    slots: &mut [StateValue<Db>],
    bindings: &BTreeMap<String, Value>,
) -> Result<()> {
    if !constructor_guard_enabled(guard.as_ref(), bindings, "constructor Counter increment")? {
        return Ok(());
    }
    let amount = counter_increment_amount(amount, bindings)?;
    let slot = constructor_counter_slot(plan, state)?;
    let current = slots
        .get(slot)
        .ok_or_else(|| anyhow!("constructor Counter slot is outside state"))?;
    let current = constructor_counter_value(current)?;
    let total = current
        .checked_add(amount)
        .ok_or_else(|| anyhow!("constructor Counter sum exceeds UInt64"))?;
    slots[slot] = StateValue::Cell(Sp::new(AlignedValue::from(total)));
    Ok(())
}

fn initialize_constructor_counter_cell(
    plan: &Plan,
    state: &str,
    counter: &str,
    slots: &mut [StateValue<Db>],
) -> Result<()> {
    let counter_slot = constructor_counter_slot(plan, counter)?;
    let counter = slots
        .get(counter_slot)
        .ok_or_else(|| anyhow!("constructor Counter slot is outside state"))?;
    let counter = constructor_counter_value(counter)?;
    let value = input_value(
        "UIntRange<18446744073709551616>",
        &json!(counter.to_string()),
    )?;
    let value = crate::value::encoding::aligned_storage_cell(&value)?;
    let cell_slot = constructor_counter_cell_slot(plan, state)?;
    slots[cell_slot] = StateValue::Cell(Sp::new(value));
    Ok(())
}

fn initialize_constructor_record_cell(
    plan: &Plan,
    state: &str,
    fields: &[Expr],
    slots: &mut [StateValue<Db>],
    bindings: &BTreeMap<String, Value>,
) -> Result<()> {
    let (slot, schema) = record_cell_slot(plan, state)?;
    let values = crate::ledger_schema::record_values::record_values_from_expressions(
        &schema, fields, bindings,
    )?;
    let value = crate::ledger_schema::record_values::aligned_record_value(&schema, &values)?;
    slots[slot] = StateValue::Cell(Sp::new(value));
    Ok(())
}

fn insert_constructor_record_key_map(
    plan: &Plan,
    state: &str,
    fields: &[Expr],
    value: &RecordKeyMapValue,
    guard: &Option<Expr>,
    slots: &mut [StateValue<Db>],
    bindings: &BTreeMap<String, Value>,
) -> Result<()> {
    if !constructor_guard_enabled(
        guard.as_ref(),
        bindings,
        "constructor record-key Map insert",
    )? {
        return Ok(());
    }
    let (slot, schema, value_schema) = record_key_map_slot(plan, state)?;
    let key_values = crate::ledger_schema::record_values::record_values_from_expressions(
        &schema, fields, bindings,
    )?;
    let key = crate::ledger_schema::record_values::aligned_record_value(&schema, &key_values)?;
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
            let value = evaluate(expression, bindings)?;
            ensure!(
                value.scalar_type() == expected_type,
                "constructor record-key Map value type mismatch"
            );
            value.validate()?;
            crate::value::encoding::aligned_storage_cell(&value)?
        }
        (RecordKeyMapValue::Record { fields }, RecordKeyMapValueSchema::Record(value_schema)) => {
            let values = crate::ledger_schema::record_values::record_values_from_expressions(
                &value_schema,
                fields,
                bindings,
            )?;
            crate::ledger_schema::record_values::aligned_record_value(&value_schema, &values)?
        }
        _ => bail!("constructor record-key Map value shape mismatch"),
    };
    let Some(StateValue::Map(map)) = slots.get(slot) else {
        bail!("constructor record-key Map requires map storage")
    };
    slots[slot] = StateValue::Map(map.insert(key, StateValue::Cell(Sp::new(value))));
    Ok(())
}

fn push_constructor_record_list(
    plan: &Plan,
    state: &str,
    fields: &[Expr],
    guard: &Option<Expr>,
    slots: &mut [StateValue<Db>],
    bindings: &BTreeMap<String, Value>,
) -> Result<()> {
    if !constructor_guard_enabled(guard.as_ref(), bindings, "constructor List push")? {
        return Ok(());
    }
    let (slot, schema) = record_list_slot(plan, state)?;
    let values = crate::ledger_schema::record_values::record_values_from_expressions(
        &schema, fields, bindings,
    )?;
    let head = crate::ledger_schema::record_values::aligned_record_value(&schema, &values)?;
    push_list_head(slots, slot, head)
}

fn insert_constructor_record_set(
    plan: &Plan,
    state: &str,
    fields: &[Expr],
    guard: &Option<Expr>,
    slots: &mut [StateValue<Db>],
    bindings: &BTreeMap<String, Value>,
) -> Result<()> {
    if !constructor_guard_enabled(guard.as_ref(), bindings, "constructor record Set insert")? {
        return Ok(());
    }
    let (slot, schema) = record_set_slot(plan, state)?;
    let values = crate::ledger_schema::record_values::record_values_from_expressions(
        &schema, fields, bindings,
    )?;
    let key = crate::ledger_schema::record_values::aligned_record_value(&schema, &values)?;
    let Some(StateValue::Map(set)) = slots.get(slot) else {
        bail!("constructor record Set requires map storage")
    };
    slots[slot] = StateValue::Map(set.insert(key, StateValue::Null));
    Ok(())
}

fn insert_constructor_record_map(
    plan: &Plan,
    state: &str,
    key: &Expr,
    fields: &[Expr],
    guard: &Option<Expr>,
    slots: &mut [StateValue<Db>],
    bindings: &BTreeMap<String, Value>,
) -> Result<()> {
    if !constructor_guard_enabled(guard.as_ref(), bindings, "constructor record Map insert")? {
        return Ok(());
    }
    let (slot, schema) = record_map_slot(plan, state)?;
    let key_value = evaluate(key, bindings)?;
    ensure!(
        key_value.scalar_type() == ScalarType::Bytes32,
        "constructor record Map key type mismatch"
    );
    crate::ledger_schema::paths::validate_ledger_key_value(&ScalarType::Bytes32, &key_value)?;
    let key = crate::value::encoding::aligned(&key_value, "bytes32")?;
    let values = crate::ledger_schema::record_values::record_values_from_expressions(
        &schema, fields, bindings,
    )?;
    let value = crate::ledger_schema::record_values::aligned_record_value(&schema, &values)?;
    let Some(StateValue::Map(map)) = slots.get(slot) else {
        bail!("constructor record Map state requires map storage")
    };
    slots[slot] = StateValue::Map(map.insert(key, StateValue::Cell(Sp::new(value))));
    Ok(())
}

fn initialize_constructor_map_member_cell(
    plan: &Plan,
    state: &str,
    map: &str,
    key: &Expr,
    slots: &mut [StateValue<Db>],
    bindings: &BTreeMap<String, Value>,
) -> Result<()> {
    let (map_slot, key_type, _) = flat_map_slot(plan, map)?;
    let key_value = evaluate(key, bindings)?;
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
    let value =
        crate::value::encoding::aligned_storage_cell(&Value::Bool(entries.get(&key).is_some()))?;
    let cell_slot = plan
        .state
        .iter()
        .position(|declaration| declaration.name == state)
        .ok_or_else(|| anyhow!("unknown constructor state cell"))?;
    slots[cell_slot] = StateValue::Cell(Sp::new(value));
    Ok(())
}

#[derive(Debug)]
pub enum ConstructorRefusal {
    Assertion,
    CounterUnderflow,
}

impl std::fmt::Display for ConstructorRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Assertion => "constructor assertion failed",
            Self::CounterUnderflow => "constructor Counter underflow",
        })
    }
}

impl std::error::Error for ConstructorRefusal {}
