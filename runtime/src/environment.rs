use crate::call_inputs::{call_input_header, validate_circuit_input_byte_scope};
use crate::expression::evaluate::{evaluate, unbound_reference};
use crate::expression::{Environment, Expr};
use crate::ledger_cell::in_field;
use crate::ledger_schema::key_codec::{BINARY_KEY_CODEC, validate_opaque_bytes_codec};
use crate::ledger_schema::operations::{
    validate_record_operation_schemas, validate_typed_key_pushes,
};
use crate::plan::{Input, Plan};
use crate::return_views::validate_return_views_specs;
use crate::scalars::MAX_BYTEWISE_INPUT_LENGTH;
use crate::value::encoding::{aligned_call_values, call_fields};
use crate::value::{Value, binary_key_value, input_value};
use crate::{ScalarType, profile};
use anyhow::{Context, Result, anyhow, bail, ensure};
use base_crypto::fab::AlignedValue;
use serde_json::Value as Json;
use std::collections::{BTreeMap, BTreeSet};
use transient_crypto::curve::Fr;

pub(crate) fn aligned_call_inputs(plan: &Plan, env: &Environment) -> Result<AlignedValue> {
    let values = plan
        .call_inputs
        .iter()
        .map(|name| {
            env.get(name)
                .ok_or_else(|| anyhow!("native call input is missing"))
        })
        .collect::<Result<Vec<_>>>()?;
    aligned_call_values(values.into_iter())
}
pub(crate) fn validate_environment_schema(plan: &Plan) -> Result<()> {
    ensure!(
        plan.continuations.is_empty(),
        "typed call requires continuation preparation"
    );
    validate_opaque_bytes_codec(plan)?;
    ensure!(plan.schema_version == 2, "unsupported plan schema");
    ensure!(
        profile::validate_plan(plan.target.as_deref(), plan.target_profile.as_ref()),
        "plan target differs from linked native profile"
    );
    ensure!(!plan.entrypoint.is_empty(), "missing entrypoint");
    let names: BTreeSet<_> = plan
        .circuit
        .inputs
        .iter()
        .map(|input| input.name.as_str())
        .collect();
    ensure!(
        names.len() == plan.circuit.inputs.len(),
        "duplicate input name"
    );
    for input in &plan.circuit.inputs {
        validate_circuit_input_byte_scope(input)?;
    }
    call_input_header(&plan.circuit.inputs, &plan.call_inputs)?;
    validate_record_operation_schemas(plan)?;
    validate_typed_key_pushes(plan)?;
    let mut output_names = BTreeSet::new();
    for output in &plan.circuit.outputs {
        ensure!(
            output.visibility == "public",
            "unsupported output visibility"
        );
        ensure!(
            !output.name.is_empty()
                && !names.contains(output.name.as_str())
                && output_names.insert(output.name.as_str()),
            "output shadows an existing name"
        );
        ScalarType::parse(&output.ty)?;
    }
    let mut shared_names = BTreeSet::new();
    for (name, _) in &plan.circuit.shared_bindings {
        ensure!(
            !name.is_empty()
                && !names.contains(name.as_str())
                && !output_names.contains(name.as_str())
                && shared_names.insert(name.as_str()),
            "shared binding shadows an existing name"
        );
    }
    for output in &plan.circuit.outputs {
        let mut local = BTreeSet::new();
        let mut expression = &output.expression;
        loop {
            match expression {
                Expr::Let { name, body, .. } => {
                    local.insert(name.as_str());
                    expression = body;
                }
                Expr::Lets { bindings, body } => {
                    local.extend(bindings.iter().map(|(name, _)| name.as_str()));
                    expression = body;
                }
                Expr::Cast { value, .. } | Expr::AssertThen { body: value, .. } => {
                    expression = value;
                }
                Expr::Reference { name } => {
                    ensure!(
                        names.contains(name.as_str())
                            || output_names.contains(name.as_str())
                            || shared_names.contains(name.as_str())
                            || local.contains(name.as_str()),
                        "unbound circuit output reference"
                    );
                    break;
                }
                _ => break,
            }
        }
    }
    ensure!(plan.returns.len() <= 256, "too many call returns");
    validate_return_views_specs(
        &plan.return_views,
        plan.returns.iter().map(|output| {
            (
                output.name.as_str(),
                output.ty.as_str(),
                output.visibility.as_str(),
            )
        }),
    )?;
    Ok(())
}
pub(crate) fn plan_input_value(plan: &Plan, ty: &str, json: &Json) -> Result<Value> {
    let value = input_value(ty, json)?;
    if plan.opaque_bytes_codec.as_deref() == Some(BINARY_KEY_CODEC) {
        binary_key_value(value)
    } else {
        Ok(value)
    }
}

pub(crate) fn parse_input_environment(
    plan: &Plan,
    inputs: &BTreeMap<String, Json>,
    allow_missing_private: bool,
) -> Result<Environment> {
    validate_environment_schema(plan)?;
    let names: BTreeSet<_> = plan
        .circuit
        .inputs
        .iter()
        .map(|input| input.name.as_str())
        .collect();
    ensure!(
        inputs.keys().all(|name| names.contains(name.as_str())),
        "input schema mismatch (missing or unknown input)"
    );
    let mut env = Environment::new();
    for input in &plan.circuit.inputs {
        ensure!(
            matches!(input.visibility.as_str(), "public" | "private"),
            "unsupported input visibility"
        );
        ScalarType::parse(&input.ty)?;
        if let Some(value) = inputs.get(&input.name) {
            let parsed = in_field(
                &input.name,
                plan_input_value(plan, &input.ty, value)
                    .with_context(|| format!("invalid input '{}'", input.name)),
            )?;
            env.insert(input.name.clone(), parsed);
        } else {
            ensure!(
                allow_missing_private && input.visibility == "private",
                "input schema mismatch (missing or unknown input)"
            );
        }
    }
    Ok(env)
}

pub fn input_fields(plan: &Plan, name: &str, value: &Json) -> Result<Vec<Fr>> {
    let mut inputs = plan.circuit.inputs.iter();
    let input = inputs
        .find(|input| input.name == name)
        .with_context(|| format!("unknown input '{name}'"))?;
    let value = plan_input_value(plan, &input.ty, value)
        .with_context(|| format!("invalid input '{name}'"))?;
    let bytewise = input.visibility == "private" && !plan.call_inputs.contains(&input.name);
    match value {
        Value::Bytes(bytes) if bytewise && bytes.len() <= MAX_BYTEWISE_INPUT_LENGTH => {
            Ok(bytes.iter().map(|byte| u64::from(*byte).into()).collect())
        }
        value => call_fields(&value),
    }
}

/// Returns how many ledger and private field values each call with these arguments has.
pub fn call_values(plan: &Plan, inputs: &BTreeMap<String, Json>) -> Result<(usize, usize)> {
    let mut ledger_values = 0;
    for read in plan.reads.iter().filter(|read| read.guard.is_none()) {
        if read.components.is_empty() {
            ledger_values += ScalarType::parse(&read.ty)?.call_return_fields();
        }
        for component in &read.components {
            ledger_values += ScalarType::parse(&component.ty)?.call_return_fields();
        }
    }
    let mut private_values = 0;
    for input in &plan.circuit.inputs {
        if input.visibility == "private" && !plan.call_inputs.contains(&input.name) {
            let value = inputs
                .get(&input.name)
                .with_context(|| format!("missing input '{}'", input.name))?;
            private_values += input_fields(plan, &input.name, value)?.len();
        }
    }
    Ok((ledger_values, private_values))
}

fn evaluate_circuit_outputs(plan: &Plan, env: &mut Environment) -> Result<()> {
    validate_shared_binding_environment(plan, env)?;
    let shared_bindings =
        if plan.circuit.outputs.is_empty() || plan.circuit.shared_bindings.is_empty() {
            Vec::new()
        } else {
            evaluate_shared_bindings(plan, env)?
        };
    let mut local = if shared_bindings.is_empty() {
        None
    } else {
        Some(circuit_output_environment(env, &shared_bindings)?)
    };
    for o in &plan.circuit.outputs {
        let v = evaluate(&o.expression, local.as_ref().unwrap_or(env))?;
        ensure!(
            v.scalar_type() == ScalarType::parse(&o.ty)?,
            "output type mismatch"
        );
        env.insert(o.name.clone(), v.clone());
        if let Some(local) = &mut local {
            local.insert(o.name.clone(), v);
        }
    }
    Ok(())
}

#[derive(Debug)]
pub struct OutputEvaluation;

impl std::fmt::Display for OutputEvaluation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("circuit output evaluation failed")
    }
}

pub fn environment(plan: &Plan, inputs: &BTreeMap<String, Json>) -> Result<Environment> {
    let mut env = parse_input_environment(plan, inputs, false)?;
    evaluate_circuit_outputs(plan, &mut env).context(OutputEvaluation)?;
    Ok(env)
}
pub(crate) fn refresh_circuit_outputs(
    plan: &Plan,
    env: &mut Environment,
) -> Result<BTreeMap<String, Vec<Input>>> {
    validate_shared_binding_environment(plan, env)?;
    let mut deferred = BTreeMap::new();
    let remaining: Vec<_> = plan
        .circuit
        .outputs
        .iter()
        .filter(|output| !env.contains_key(&output.name))
        .collect();
    let shared_bindings = if remaining.is_empty() || plan.circuit.shared_bindings.is_empty() {
        Vec::new()
    } else {
        match evaluate_shared_bindings(plan, env) {
            Ok(values) => values,
            Err(error) => {
                let Some(missing) = unbound_reference(&error) else {
                    return Err(error);
                };
                let Some(input) = plan
                    .circuit
                    .inputs
                    .iter()
                    .find(|input| input.name == missing)
                else {
                    return Err(error);
                };
                ensure!(
                    input.visibility == "private" && !env.contains_key(missing),
                    "{}",
                    error
                );
                return Ok(remaining
                    .into_iter()
                    .map(|output| (output.name.clone(), vec![input.clone()]))
                    .collect());
            }
        }
    };
    let mut local = if shared_bindings.is_empty() {
        None
    } else {
        Some(circuit_output_environment(env, &shared_bindings)?)
    };
    for output in &plan.circuit.outputs {
        if env.contains_key(&output.name) {
            continue;
        }
        let values = local.as_ref().unwrap_or(env);
        let (value, replaced) = values.traced(|| evaluate(&output.expression, values));
        match value {
            Ok(value) => {
                ensure!(
                    value.scalar_type() == ScalarType::parse(&output.ty)?,
                    "output type mismatch"
                );
                env.bind(output.name.clone(), value.clone(), replaced);
                if let Some(local) = &mut local {
                    local.bind(output.name.clone(), value, replaced);
                }
            }
            Err(error) => {
                let Some(missing) = unbound_reference(&error) else {
                    return Err(error);
                };
                if let Some(input) = plan
                    .circuit
                    .inputs
                    .iter()
                    .find(|input| input.name == missing)
                {
                    ensure!(
                        input.visibility == "private" && !env.contains_key(missing),
                        "{}",
                        error
                    );
                    deferred.insert(output.name.clone(), vec![input.clone()]);
                } else if let Some(dependencies) = deferred.get(missing) {
                    deferred.insert(output.name.clone(), dependencies.clone());
                } else {
                    return Err(error);
                }
            }
        }
    }
    Ok(deferred)
}

fn validate_shared_binding_environment(plan: &Plan, env: &Environment) -> Result<()> {
    ensure!(
        plan.circuit
            .shared_bindings
            .iter()
            .all(|(name, _)| !env.contains_key(name)),
        "shared binding shadows an existing environment name"
    );
    Ok(())
}

fn circuit_output_environment(
    env: &Environment,
    shared_bindings: &[SharedValue],
) -> Result<Environment> {
    let mut local = env.clone();
    for (name, value, replaced) in shared_bindings {
        ensure!(
            !local.contains_key(name),
            "shared binding shadows an existing environment name"
        );
        local.bind(name.clone(), value.clone(), *replaced);
    }
    Ok(local)
}

type SharedValue = (String, Value, bool);

fn evaluate_shared_bindings(plan: &Plan, env: &Environment) -> Result<Vec<SharedValue>> {
    let input_names: BTreeSet<_> = plan
        .circuit
        .inputs
        .iter()
        .map(|input| input.name.as_str())
        .collect();
    let output_names: BTreeSet<_> = plan
        .circuit
        .outputs
        .iter()
        .map(|output| output.name.as_str())
        .collect();
    let shared_names: BTreeSet<_> = plan
        .circuit
        .shared_bindings
        .iter()
        .map(|(name, _)| name.as_str())
        .collect();
    let mut local = env.clone();
    local.retain(|name, _| input_names.contains(name.as_str()));
    let mut values = Vec::with_capacity(plan.circuit.shared_bindings.len());

    for (name, expression) in &plan.circuit.shared_bindings {
        let (value, replaced) = local.traced(|| evaluate(expression, &local));
        let value = match value {
            Ok(value) => value,
            Err(error)
                if unbound_reference(&error)
                    .is_some_and(|missing| shared_names.contains(missing)) =>
            {
                bail!("shared binding has an unsupported forward dependency")
            }
            Err(error)
                if unbound_reference(&error)
                    .is_some_and(|missing| output_names.contains(missing)) =>
            {
                bail!("shared binding depends on a circuit output")
            }
            Err(error) => return Err(error),
        };
        local.bind(name.clone(), value.clone(), replaced);
        values.push((name.clone(), value, replaced));
    }
    Ok(values)
}

pub(crate) fn required_missing_input(
    error: anyhow::Error,
    plan: &Plan,
    env: &Environment,
    deferred_outputs: &BTreeMap<String, Vec<Input>>,
) -> Result<Input> {
    let Some(name) = unbound_reference(&error) else {
        return Err(error);
    };
    if let Some(input) = plan.circuit.inputs.iter().find(|input| input.name == name) {
        ensure!(
            input.visibility == "private" && !env.contains_key(name),
            "{}",
            error
        );
        return Ok(input.clone());
    }
    if let Some(dependencies) = deferred_outputs.get(name) {
        return dependencies
            .first()
            .cloned()
            .ok_or_else(|| anyhow!("deferred output has no missing private input"));
    }
    Err(error)
}
