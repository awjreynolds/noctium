use super::super::budget::{
    AggregateBudget, AggregatePayload, MAX_SESSION_AGGREGATE_BYTES, aggregate_json_charge,
};
use super::super::descriptor::{field, raw_preflight, text};
use super::super::limits::{MAX_ANALYSIS_STEPS_PER_STEP, MAX_BYTES};
use super::super::plan::Plan;
use super::super::target::{AuthenticatedNativeTarget, InvocationTarget};
use super::super::types::{Type, parse_type};
use super::task::Task;
use super::tracked::Tracked;
use super::{Phase, SecretInputs, Session};
use crate::ledger_cell::in_field;
use crate::{host, value::input_value};
use anyhow::{Result, anyhow, ensure};
use serde_json::Value as Json;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

fn invocation_identity(
    plan: &Plan,
    invocation_target: Option<&InvocationTarget>,
) -> Result<(String, String)> {
    let host_target = if plan.schema_version == 2 && plan.mode.as_deref() == Some("native") {
        let target = invocation_target
            .ok_or_else(|| anyhow!("native witness invocation target required"))?;
        target.validate()?;
        let binding_target = field(
            plan.binding
                .as_ref()
                .ok_or_else(|| anyhow!("missing native witness binding"))?,
            "target",
        )?;
        if text(binding_target, "kind")? == "entrypoint" {
            ensure!(
                text(binding_target, "entrypoint")? == target.entrypoint,
                "native witness invocation entrypoint mismatch"
            );
        } else {
            ensure!(
                text(binding_target, "kind")? == "standalone",
                "invalid native witness target"
            );
            ensure!(
                target.entrypoint == plan.name,
                "standalone witness source identity mismatch"
            );
        }
        (target.contract_address.clone(), target.entrypoint.clone())
    } else {
        ensure!(
            invocation_target.is_none(),
            "invocation target is restricted to native witness plans"
        );
        (plan.name.clone(), plan.entry.clone())
    };
    Ok(host_target)
}
fn admitted_inputs(
    plan: &Plan,
    inputs: BTreeMap<String, Json>,
    aggregate_budget: &Arc<AggregateBudget>,
) -> Result<SecretInputs> {
    let mut source_inputs = SecretInputs(inputs, Arc::clone(aggregate_budget), 0);
    let source_input_charge = plan
        .inputs
        .iter()
        .try_fold(0usize, |total, (name, ty, _)| {
            let Type::Aggregate(_) = parse_type(ty, &plan.registry)? else {
                return Ok(total);
            };
            let value = source_inputs
                .0
                .get(name)
                .ok_or_else(|| anyhow!("missing control input"))?;
            let charge = aggregate_json_charge(
                value,
                aggregate_budget.node_limit,
                aggregate_budget.per_value_limit,
            )?;
            total
                .checked_add(charge)
                .ok_or_else(|| anyhow!("control aggregate input size overflow"))
        })?;
    aggregate_budget.reserve(source_input_charge)?;
    source_inputs.2 = source_input_charge;
    ensure!(
        source_inputs.0.len() == plan.inputs.len(),
        "control input schema mismatch"
    );
    Ok(source_inputs)
}
fn witness_host(
    plan: &Plan,
    context: host::Context,
    host_target: &(String, String),
) -> Result<host::Runtime> {
    let host = if plan.schema_version == 1 {
        ensure!(
            plan.witnesses
                .keys()
                .all(|n| context.providers.iter().any(|p| &p.input == n)),
            "control witness requires registered provider"
        );
        host::Runtime::new(
            context,
            &plan.witnesses,
            plan.name.clone(),
            plan.entry.clone(),
        )?
    } else {
        let ledger_witnesses = plan
            .ledger_calls
            .keys()
            .map(|ordinal| {
                plan.bound_calls
                    .get(*ordinal)
                    .and_then(|call| call.get("name"))
                    .and_then(Json::as_str)
                    .map(str::to_owned)
                    .ok_or_else(|| anyhow!("missing bound native ledger witness"))
            })
            .collect::<Result<BTreeSet<_>>>()?;
        let private_inputs = plan
            .signatures
            .keys()
            .filter(|name| !ledger_witnesses.contains(*name))
            .cloned()
            .collect::<Vec<_>>();
        let mut context = context;
        context
            .providers
            .retain(|provider| !ledger_witnesses.contains(&provider.input));
        host::Runtime::new_typed(
            context,
            &private_inputs,
            host_target.0.clone(),
            host_target.1.clone(),
            &plan.registry,
        )?
    };
    Ok(host)
}
impl Session {
    pub fn from_json(
        plan: Json,
        inputs: BTreeMap<String, Json>,
        context: host::Context,
    ) -> Result<Self> {
        Self::from_json_with_binding_sha256(plan, inputs, context, None)
    }
    pub fn from_json_with_binding_sha256(
        plan: Json,
        inputs: BTreeMap<String, Json>,
        context: host::Context,
        expected_binding_sha256: Option<&str>,
    ) -> Result<Self> {
        Self::from_json_with_invocation_target(plan, inputs, context, expected_binding_sha256, None)
    }
    pub fn from_json_with_invocation_target(
        plan: Json,
        inputs: BTreeMap<String, Json>,
        context: host::Context,
        expected_binding_sha256: Option<&str>,
        invocation_target: Option<InvocationTarget>,
    ) -> Result<Self> {
        raw_preflight(&plan)?;
        ensure!(
            serde_json::to_vec(&plan)?.len() <= MAX_BYTES,
            "control plan byte limit"
        );
        let source_plan = plan.clone();
        let plan = Plan::parse(&plan, expected_binding_sha256)?;
        let host_target = invocation_identity(&plan, invocation_target.as_ref())?;
        let aggregate_budget = AggregateBudget::new(MAX_SESSION_AGGREGATE_BYTES);
        let source_inputs = admitted_inputs(&plan, inputs, &aggregate_budget)?;
        let host = witness_host(&plan, context, &host_target)?;
        let signature = &plan.functions[&plan.entry].signature;
        let mut env = BTreeMap::new();
        for ((input, ty, private), (parameter, target)) in
            plan.inputs.iter().zip(&signature.parameters)
        {
            let raw = source_inputs
                .0
                .get(input)
                .ok_or_else(|| anyhow!("missing control input"))?;
            let parsed = parse_type(ty, &plan.registry)?;
            let value = match parsed {
                Type::Unit => {
                    plan.registry.validate(ty, raw)?;
                    let mut value = Tracked::unit();
                    value.control_taint = *private;
                    value
                }
                Type::Scalar(_) => {
                    Tracked::scalar(in_field(input, input_value(ty, raw))?, *private)
                }
                Type::Aggregate(token) => {
                    in_field(input, plan.registry.validate(ty, raw))?;
                    let leaf_values = plan.registry.flatten_leaves(ty, raw)?;
                    Tracked::aggregate(
                        token,
                        AggregatePayload::from_borrowed(raw, &aggregate_budget)?,
                        vec![*private; leaf_values.len()],
                        *private && leaf_values.is_empty(),
                    )
                }
            };
            env.insert(parameter.clone(), target.coerce(value)?);
        }
        let function = &plan.functions[&plan.entry];
        let function_path = vec![plan.entry.clone()];
        let tasks = vec![
            Task::Finish,
            Task::Boundary(signature.result.clone(), false, None),
            Task::Body(
                function.body.clone(),
                0,
                Arc::new(env),
                false,
                signature.result.clone(),
            ),
        ];
        let remaining = plan.max_steps;
        let analysis_remaining = MAX_ANALYSIS_STEPS_PER_STEP * remaining;
        Ok(Self {
            plan,
            source_plan,
            invocation_target,
            native_target_context_id: None,
            host: Some(host),
            tasks,
            values: vec![],
            pending: None,
            phase: Phase::Ready,
            next_id: 0,
            remaining,
            analysis_remaining,
            trace: vec![],
            invocation_writes: BTreeMap::new(),
            completed_phase_reservation: None,
            continuation_taint: false,
            function_path,
            witness_records: Vec::new(),
            bound_call_cursor: 0,
            native_guard_values: None,
            native_guard_reservations: Vec::new(),
            source_inputs,
            aggregate_budget,
            invocation_write_reservations: BTreeMap::new(),
            completed_result_charge: None,
            runtime_consumed: false,
            stop_cause: None,
        })
    }
    pub(crate) fn from_authenticated_native_target(
        control_plan_bytes: &[u8],
        inputs: BTreeMap<String, Json>,
        context: host::Context,
        target: AuthenticatedNativeTarget,
    ) -> Result<Self> {
        ensure!(target.context_id != 0, "invalid native target context id");
        ensure!(
            control_plan_bytes == target.control_plan_bytes,
            "control plan bytes differ from authenticated bundle"
        );
        let control_plan: Json = serde_json::from_slice(control_plan_bytes)?;
        ensure!(
            control_plan == target.control_plan,
            "control plan differs from authenticated bundle"
        );
        let binding_sha256 = hex::encode(Sha256::digest(&target.binding_bytes));
        let invocation_target = InvocationTarget {
            contract_address: target.contract_address,
            entrypoint: target.entrypoint,
        };
        let mut session = Self::from_json_with_invocation_target(
            control_plan,
            inputs,
            context,
            Some(&binding_sha256),
            Some(invocation_target),
        )?;
        session.validate_public_witness_artifacts(
            &target.control_plan,
            &target.binding_bytes,
            &target.relation,
        )?;
        session.native_target_context_id = Some(target.context_id);
        Ok(session)
    }
}
