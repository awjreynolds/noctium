use super::actions::{apply_ordered_actions, validate_ordered_action_targets};
use super::*;
/// Build fresh genesis from the artifact's public constructor arguments.
/// This evaluates source initialization off chain; the ledger has no constructor proof.
pub fn construct_state(
    plan: &Plan,
    arguments: &BTreeMap<String, Json>,
) -> Result<ChargedState<Db>> {
    Ok(initialize(plan, arguments, None)?.0)
}

pub(crate) fn initialize(
    plan: &Plan,
    arguments: &BTreeMap<String, Json>,
    host: Option<ConstructorHost<'_>>,
) -> Result<(ChargedState<Db>, Option<crate::control::Session>)> {
    crate::ledger_schema::key_codec::validate_opaque_bytes_codec(plan)?;
    let implicit = Constructor::default();
    let constructor = plan.constructor.as_ref().unwrap_or(&implicit);
    validate_constructor_shape(plan, constructor)?;

    let ConstructorArgumentBindings {
        mut scalars,
        strings,
        mut names,
    } = bind_constructor_arguments(plan, constructor, arguments)?;
    let mut config = default_constructor_config(plan)?;
    let mut initialized = BTreeSet::new();
    let cells = validate_constructor_initializers(plan, constructor, &mut initialized)?;
    validate_ordered_action_targets(plan, &constructor.actions, &mut initialized)?;
    let session = execute_constructor_witness(constructor, &mut scalars, &mut names, host)?;
    apply_constructor_initializers(&cells, &scalars, &strings, &mut config)?;
    apply_constructor_counter_totals(plan, constructor, &scalars, &mut config)?;

    let state = create_state(plan, &config)?;
    let state = if constructor.actions.is_empty() {
        apply_map_inserts(plan, &constructor.map_inserts, &scalars, state)?
    } else {
        apply_ordered_actions(plan, &constructor.actions, &scalars, state)?
    };
    let state = apply_set_inserts(plan, &constructor.set_inserts, &scalars, state)?;
    Ok((state, session))
}

fn validate_constructor_shape(plan: &Plan, constructor: &Constructor) -> Result<()> {
    ensure!(
        plan.state.len() <= MAX_FIELDS,
        "contract state has too many fields"
    );
    ensure!(
        !crate::ledger_schema::key_codec::stored_opaque_bytes(&plan.state)
            || plan.state.len() < SEGMENT,
        "opaque byte state exceeds native root limit"
    );
    ensure!(
        constructor.parameters.len() <= 64,
        "too many constructor parameters"
    );
    ensure!(
        constructor.initializers.len() <= plan.state.len(),
        "too many constructor initializers"
    );
    let action_count = constructor
        .map_inserts
        .len()
        .checked_add(constructor.actions.len())
        .and_then(|count| count.checked_add(constructor.counter_increments.len()))
        .and_then(|count| count.checked_add(constructor.set_inserts.len()))
        .ok_or_else(|| anyhow!("too many constructor collection actions"))?;
    ensure!(
        action_count <= 64,
        "too many constructor collection actions"
    );
    ensure!(
        constructor.actions.is_empty() || constructor.map_inserts.is_empty(),
        "ordered constructor actions cannot be mixed with legacy Map inserts"
    );
    let ordered_counter_actions = constructor.actions.iter().any(|action| {
        matches!(
            action,
            ConstructorAction::Step { .. }
                | ConstructorAction::CounterIncrement { .. }
                | ConstructorAction::InitializeCellFromCounter { .. }
        )
    });
    ensure!(
        constructor.counter_increments.is_empty() || !ordered_counter_actions,
        "ordered constructor Counter actions cannot be mixed with legacy Counter increments"
    );
    validate_constructor_map_schemas(plan)
}

fn validate_constructor_map_schemas(plan: &Plan) -> Result<()> {
    for declaration in &plan.state {
        if declaration.kind.get("map").is_some() {
            ensure!(
                flat_map_types(declaration)?.is_some(),
                "unsupported constructor Map schema"
            );
        }
    }
    Ok(())
}

struct ConstructorArgumentBindings<'plan, 'input> {
    scalars: BTreeMap<String, Value>,
    strings: BTreeMap<&'plan str, &'input str>,
    names: BTreeSet<&'plan str>,
}

fn bind_constructor_arguments<'plan, 'input>(
    plan: &Plan,
    constructor: &'plan Constructor,
    arguments: &'input BTreeMap<String, Json>,
) -> Result<ConstructorArgumentBindings<'plan, 'input>> {
    let mut expected = BTreeSet::new();
    let mut names = BTreeSet::new();
    let mut scalars = BTreeMap::new();
    let mut strings = BTreeMap::new();
    for parameter in &constructor.parameters {
        ensure!(
            !parameter.name.is_empty()
                && expected.insert(parameter.name.as_str())
                && names.insert(parameter.name.as_str()),
            "invalid or duplicate constructor parameter"
        );
        let value = arguments
            .get(&parameter.name)
            .ok_or_else(|| anyhow!("missing constructor argument"))?;
        let bound = bind_constructor_parameter(
            plan,
            parameter,
            value,
            &mut names,
            &mut scalars,
            &mut strings,
        );
        in_field(&parameter.name, bound)?;
    }
    ensure!(
        arguments.len() == expected.len()
            && arguments
                .keys()
                .all(|name| expected.contains(name.as_str())),
        "constructor argument schema mismatch"
    );
    Ok(ConstructorArgumentBindings {
        scalars,
        strings,
        names,
    })
}

fn bind_constructor_parameter<'plan, 'input>(
    plan: &Plan,
    parameter: &'plan Parameter,
    value: &'input Json,
    names: &mut BTreeSet<&'plan str>,
    scalars: &mut BTreeMap<String, Value>,
    strings: &mut BTreeMap<&'plan str, &'input str>,
) -> Result<()> {
    if parameter.ty != "Composite" {
        ensure!(
            parameter.schema.is_none() && parameter.projections.is_none(),
            "scalar constructor parameter cannot have Composite metadata"
        );
    }
    match parameter.ty.as_str() {
        "Composite" => bind_constructor_composite(parameter, value, names, scalars),
        "OpaqueString" => bind_constructor_opaque_string(parameter, value, strings),
        _ => {
            let scalar = input_value(&parameter.ty, value)?;
            let scalar = if plan.opaque_bytes_codec.as_deref()
                == Some(crate::ledger_schema::key_codec::BINARY_KEY_CODEC)
            {
                crate::value::binary_key_value(scalar)?
            } else {
                scalar
            };
            scalars.insert(parameter.name.clone(), scalar);
            Ok(())
        }
    }
}

fn bind_constructor_composite<'plan>(
    parameter: &'plan Parameter,
    value: &Json,
    names: &mut BTreeSet<&'plan str>,
    scalars: &mut BTreeMap<String, Value>,
) -> Result<()> {
    let schema_json = parameter
        .schema
        .as_ref()
        .ok_or_else(|| anyhow!("constructor Composite parameter requires a schema"))?;
    let projections = parameter
        .projections
        .as_ref()
        .ok_or_else(|| anyhow!("constructor Composite parameter requires projections"))?;
    let schema_bytes = serde_json::to_vec(schema_json)?;
    let schema = Schema::from_json(&schema_bytes)?;
    schema.validate_constructor_schema()?;
    let leaf_types = schema.leaf_types()?;
    ensure!(
        projections.len() <= leaf_types.len(),
        "too many constructor Composite projections"
    );
    let mut selected_indices = BTreeSet::new();
    for projection in projections {
        ensure!(
            !projection.name.is_empty() && names.insert(projection.name.as_str()),
            "invalid or duplicate constructor projection name"
        );
        let leaf_type = leaf_types
            .get(projection.index)
            .ok_or_else(|| anyhow!("constructor projection index out of bounds"))?;
        ensure!(
            ScalarType::parse(&projection.ty)? == ScalarType::parse(leaf_type)?,
            "constructor projection type mismatch"
        );
        ensure!(
            selected_indices.insert(projection.index),
            "duplicate constructor projection index"
        );
    }
    let value_bytes = serde_json::to_vec(value)?;
    let leaves = schema.flatten_leaves_json(&value_bytes)?;
    ensure!(
        leaves.len() == leaf_types.len(),
        "constructor Composite leaf count mismatch"
    );
    for projection in projections {
        let leaf_type = &leaf_types[projection.index];
        let scalar = input_value(leaf_type, &leaves[projection.index])?;
        scalar.validate()?;
        scalars.insert(projection.name.clone(), scalar);
    }
    Ok(())
}

fn constructor_text(value: &Json) -> Result<&str> {
    let text = value
        .as_str()
        .ok_or_else(|| anyhow!("expected opaque UTF-8 string"))?;
    scalars::check_opaque_string(text)?;
    Ok(text)
}

#[cfg(feature = "localnet")]
pub(crate) fn check_constructor_argument(ty: &str, value: &Json) -> Result<()> {
    if ty == "OpaqueString" {
        constructor_text(value)?;
    } else {
        input_value(ty, value)?;
    }
    Ok(())
}

fn bind_constructor_opaque_string<'plan, 'input>(
    parameter: &'plan Parameter,
    value: &'input Json,
    strings: &mut BTreeMap<&'plan str, &'input str>,
) -> Result<()> {
    strings.insert(parameter.name.as_str(), constructor_text(value)?);
    Ok(())
}

fn default_constructor_config(plan: &Plan) -> Result<BTreeMap<String, Json>> {
    let mut config = BTreeMap::new();
    for declaration in &plan.state {
        ensure!(
            !declaration.name.is_empty() && !config.contains_key(&declaration.name),
            "invalid or duplicate state name"
        );
        config.insert(declaration.name.clone(), default_value(declaration)?);
    }
    Ok(config)
}

fn validate_constructor_initializers<'plan>(
    plan: &'plan Plan,
    constructor: &'plan Constructor,
    initialized: &mut BTreeSet<String>,
) -> Result<Vec<(&'plan Initializer, &'plan StateDecl)>> {
    let mut cells = Vec::new();
    for initializer in &constructor.initializers {
        ensure!(
            initialized.insert(initializer.state.clone()),
            "duplicate constructor initializer"
        );
        let declaration = plan
            .state
            .iter()
            .find(|decl| decl.name == initializer.state)
            .ok_or_else(|| anyhow!("unknown constructor state cell"))?;
        ensure!(
            cell_type(declaration)? == initializer.ty,
            "constructor initializer type mismatch"
        );
        cells.push((initializer, declaration));
    }
    Ok(cells)
}

fn execute_constructor_witness<'plan>(
    constructor: &'plan Constructor,
    scalars: &mut BTreeMap<String, Value>,
    names: &mut BTreeSet<&'plan str>,
    host: Option<ConstructorHost<'_>>,
) -> Result<Option<crate::control::Session>> {
    match (&constructor.witness, host) {
        (None, None) => Ok(None),
        (Some(witness), Some(host)) => {
            ensure!(
                !witness.name.is_empty() && names.insert(witness.name.as_str()),
                "invalid or duplicate constructor witness binding"
            );
            let (result, session) = witness.execute(scalars, host)?;
            scalars.insert(witness.name.clone(), result);
            Ok(Some(session))
        }
        (Some(_), None) => bail!("constructor requires a private witness host"),
        (None, Some(_)) => bail!("constructor has no private witness"),
    }
}

fn apply_constructor_initializers<'plan, 'input>(
    cells: &[(&'plan Initializer, &'plan StateDecl)],
    scalars: &BTreeMap<String, Value>,
    strings: &BTreeMap<&'plan str, &'input str>,
    config: &mut BTreeMap<String, Json>,
) -> Result<()> {
    for (initializer, declaration) in cells {
        let value = match &initializer.value {
            InitialValue::ScalarExpression { expression } => {
                ensure!(
                    initializer.ty != "OpaqueString",
                    "opaque string requires typed initializer"
                );
                let value = evaluate(expression, scalars)?;
                ensure!(
                    value.scalar_type() == ScalarType::parse(&initializer.ty)?,
                    "constructor scalar expression type mismatch"
                );
                value.validate()?;
                value.public_json()
            }
            InitialValue::OpaqueStringParameter { name } => {
                ensure!(
                    initializer.ty == "OpaqueString",
                    "string initializer type mismatch"
                );
                let text = strings
                    .get(name.as_str())
                    .ok_or_else(|| anyhow!("unknown opaque string parameter"))?;
                opaque_string_state_value(declaration, text)
            }
            InitialValue::OpaqueStringLiteral { value } => {
                ensure!(
                    initializer.ty == "OpaqueString",
                    "string initializer type mismatch"
                );
                opaque_string_state_value(declaration, value)
            }
        };
        config.insert(initializer.state.clone(), value);
    }
    Ok(())
}

fn apply_constructor_counter_totals(
    plan: &Plan,
    constructor: &Constructor,
    scalars: &BTreeMap<String, Value>,
    config: &mut BTreeMap<String, Json>,
) -> Result<()> {
    let totals = counter_totals(plan, &constructor.counter_increments, scalars)?;
    for (state, total) in totals {
        config.insert(state, json!(total.to_string()));
    }
    Ok(())
}

pub fn deployment_state(plan: &Plan, config: &BTreeMap<String, Json>) -> Result<ChargedState<Db>> {
    ensure!(
        plan.prior_state.is_none(),
        "a migration changes a deployed contract and cannot be deployed"
    );
    construct_state(plan, config)
}
