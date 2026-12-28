use super::*;

/// One of the two calls of a composition. The state token moves only after the
/// complete, snapshot-checked composition has been prepared.
#[cfg(feature = "localnet")]
pub struct CurrentStateCompositionCall<'target, 'state> {
    pub target: &'target ContractOperationTarget,
    pub current: &'state mut Option<CurrentStateContext>,
    pub parameters: &'target TrustedParameters,
    pub inputs: BTreeMap<String, Json>,
}

#[cfg(feature = "localnet")]
pub(crate) fn prepare_relay_destination_composition<'target, 'state>(
    relay: CurrentStateCompositionCall<'target, 'state>,
    destination: CurrentStateCompositionCall<'target, 'state>,
    snapshot: &LedgerState<Db>,
    destination_communication_commitment_rand: Fr,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<(
    PreparedComposition<'target>,
    [ContractStateBinding; 2],
    [Vec<crate::ShieldedAction>; 2],
)> {
    let CurrentStateCompositionCall {
        target: relay_target,
        current: relay_current_slot,
        parameters: relay_parameters,
        inputs: relay_input_values,
    } = relay;
    let CurrentStateCompositionCall {
        target: destination_target,
        current: destination_current_slot,
        parameters: destination_parameters,
        inputs: destination_input_values,
    } = destination;
    let relay_config = composition_config(relay_input_values);
    let destination_config = composition_config(destination_input_values);
    let (relay_current, destination_current) = validate_composition_current_states(
        relay_target,
        destination_target,
        relay_current_slot,
        destination_current_slot,
        snapshot,
        destination_communication_commitment_rand,
    )?;

    let relay_material = relay_target.selected_material()?;
    let destination_material = destination_target.selected_material()?;
    ensure_target_parameters(relay_target, relay_parameters, &relay_material)?;
    ensure_target_parameters(
        destination_target,
        destination_parameters,
        &destination_material,
    )?;
    let relay_plan = target_plan(relay_target)?;
    let destination_plan = target_plan(destination_target)?;
    let ttl = relay_target.ttl;
    let relay_name = relay_target.inner.bundles.contract_name();
    let destination_name = destination_target.inner.bundles.contract_name();
    let [relay_call, destination_call] = prepare_relay_destination_calls(
        CompositionCallInputs {
            target: relay_target,
            current: relay_current,
            config: &relay_config,
            plan: &relay_plan,
            material: &relay_material,
            contract_name: relay_name,
        },
        CompositionCallInputs {
            target: destination_target,
            current: destination_current,
            config: &destination_config,
            plan: &destination_plan,
            material: &destination_material,
            contract_name: destination_name,
        },
        snapshot,
        destination_communication_commitment_rand,
        rng,
    )?;

    let prepared = assemble_relay_destination_intent(
        [&relay_call, &destination_call],
        [&relay_material, &destination_material],
        [relay_target, destination_target],
        [relay_parameters, destination_parameters],
        snapshot,
        ttl,
        rng,
    )?;
    let (bindings, actions) = bind_and_consume_composition_states(
        relay_target,
        destination_target,
        relay_current_slot,
        destination_current_slot,
        &relay_call.predicted,
        &destination_call.predicted,
        [&relay_call, &destination_call],
    )?;
    Ok((prepared, bindings, actions))
}

#[cfg(feature = "localnet")]
fn composition_config(inputs: BTreeMap<String, Json>) -> SecretConfig {
    SecretConfig(crate::Config {
        inputs,
        state: BTreeMap::new(),
        negative_cases: Vec::new(),
        replay_reason: Default::default(),
    })
}

#[cfg(feature = "localnet")]
fn validate_composition_current_states<'state>(
    relay_target: &ContractOperationTarget,
    destination_target: &ContractOperationTarget,
    relay_current_slot: &'state Option<CurrentStateContext>,
    destination_current_slot: &'state Option<CurrentStateContext>,
    snapshot: &LedgerState<Db>,
    destination_communication_commitment_rand: Fr,
) -> Result<(&'state CurrentStateContext, &'state CurrentStateContext)> {
    if destination_communication_commitment_rand == Fr::from(0u64)
        || relay_target.ttl == 0
        || relay_target.ttl != destination_target.ttl
        || relay_target.contract_address() == destination_target.contract_address()
    {
        return Err(Error::BindingMismatch);
    }
    let relay_current = relay_current_slot.as_ref().ok_or(Error::BindingMismatch)?;
    let destination_current = destination_current_slot
        .as_ref()
        .ok_or(Error::BindingMismatch)?;
    ensure_current_state_matches_snapshot(relay_target, relay_current, snapshot)?;
    ensure_current_state_matches_snapshot(destination_target, destination_current, snapshot)?;
    Ok((relay_current, destination_current))
}

#[cfg(feature = "localnet")]
fn bind_and_consume_composition_states(
    relay_target: &ContractOperationTarget,
    destination_target: &ContractOperationTarget,
    relay_current_slot: &mut Option<CurrentStateContext>,
    destination_current_slot: &mut Option<CurrentStateContext>,
    relay_predicted: &ContractState<Db>,
    destination_predicted: &ContractState<Db>,
    calls: [&crate::assembly::CheckedCurrentStateCall; 2],
) -> Result<([ContractStateBinding; 2], [Vec<crate::ShieldedAction>; 2])> {
    let relay_current = relay_current_slot.as_ref().ok_or(Error::BindingMismatch)?;
    let destination_current = destination_current_slot
        .as_ref()
        .ok_or(Error::BindingMismatch)?;
    let bindings = [
        current_state_binding(relay_target, relay_current, relay_predicted)?,
        current_state_binding(
            destination_target,
            destination_current,
            destination_predicted,
        )?,
    ];
    let _relay_token = relay_current_slot.take().ok_or(Error::BindingMismatch)?;
    let _destination_token = destination_current_slot
        .take()
        .ok_or(Error::BindingMismatch)?;
    let actions = calls.map(|call| call.execution.shielded_actions().to_vec());
    Ok((bindings, actions))
}

#[cfg(feature = "localnet")]
fn assemble_relay_destination_intent<'target>(
    calls: [&crate::assembly::CheckedCurrentStateCall; 2],
    materials: [&Material; 2],
    targets: [&'target ContractOperationTarget; 2],
    parameters: [&'target TrustedParameters; 2],
    snapshot: &LedgerState<Db>,
    ttl: u64,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<PreparedComposition<'target>> {
    let checked_calls = [
        crate::assembly::CheckedNativeCall {
            execution: &calls[0].execution,
            circuit: &materials[0].circuit,
            initial_context: calls[0].initial_context.clone(),
            entry_point: calls[0].entry_point.clone(),
            communication_commitment_rand: calls[0].communication_commitment_rand,
        },
        crate::assembly::CheckedNativeCall {
            execution: &calls[1].execution,
            circuit: &materials[1].circuit,
            initial_context: calls[1].initial_context.clone(),
            entry_point: calls[1].entry_point.clone(),
            communication_commitment_rand: calls[1].communication_commitment_rand,
        },
    ];
    let intent =
        crate::assembly::assemble_checked_calls(&checked_calls, &snapshot.parameters, ttl, rng)
            .map_err(|_| Error::InvalidIntent)?;
    let selections = [
        CompositionMaterial {
            bundle: targets[0].bundle()?,
            parameters: parameters[0],
        },
        CompositionMaterial {
            bundle: &targets[1].inner.bundles,
            parameters: parameters[1],
        },
    ];
    PreparedComposition::from_intent(intent, snapshot, &selections)
}

#[cfg(feature = "localnet")]
struct CompositionCallInputs<'a> {
    target: &'a ContractOperationTarget,
    current: &'a CurrentStateContext,
    config: &'a SecretConfig,
    plan: &'a Plan,
    material: &'a Material,
    contract_name: &'a str,
}

#[cfg(feature = "localnet")]
fn prepare_relay_destination_calls(
    relay: CompositionCallInputs<'_>,
    destination: CompositionCallInputs<'_>,
    snapshot: &LedgerState<Db>,
    destination_communication_commitment_rand: Fr,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<[crate::assembly::CheckedCurrentStateCall; 2]> {
    let relay_target = relay.target;
    let relay_call = prepare_composition_member_call(relay, snapshot, None, None, rng)?;
    let relay_address = parse_contract_address(relay_target.contract_address())?;
    let destination_call = prepare_composition_member_call(
        destination,
        snapshot,
        Some(relay_address),
        Some(destination_communication_commitment_rand),
        rng,
    )?;
    Ok([relay_call, destination_call])
}

#[cfg(feature = "localnet")]
fn prepare_composition_member_call(
    member: CompositionCallInputs<'_>,
    snapshot: &LedgerState<Db>,
    caller: Option<coin_structure::contract::ContractAddress>,
    communication_commitment_rand: Option<Fr>,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<crate::assembly::CheckedCurrentStateCall> {
    crate::assembly::prepare_checked_call_for_ready_state(
        member.plan,
        member.contract_name,
        &member.target.operation,
        &member.config.0,
        &snapshot.parameters,
        ContractOperation::new(Some(member.material.verifier.clone()), None),
        &member.material.circuit,
        member.target.ttl,
        &member.target.inner.deployment,
        &member.target.inner.ready_state,
        &member.current.state,
        caller,
        communication_commitment_rand,
        rng,
    )
    .map_err(|_| Error::InvalidPrivateInput)
}

#[cfg(feature = "localnet")]
fn ensure_target_parameters(
    target: &ContractOperationTarget,
    parameters: &TrustedParameters,
    material: &Material,
) -> Result<()> {
    if parameters.k() != target.k
        || parameters.sha256() != target.proof_parameters_sha256.as_str()
        || material.circuit.k() != target.k
    {
        return Err(Error::InvalidParameters);
    }
    Ok(())
}

#[cfg(feature = "localnet")]
fn target_plan(target: &ContractOperationTarget) -> Result<Plan> {
    serde_json::from_slice(
        target
            .bundle()?
            .file(Role::Plan)
            .map_err(|_| Error::InvalidArtifacts)?,
    )
    .map_err(|_| Error::InvalidArtifacts)
}

#[cfg(feature = "localnet")]
fn current_state_binding(
    target: &ContractOperationTarget,
    current: &CurrentStateContext,
    predicted: &ContractState<Db>,
) -> Result<ContractStateBinding> {
    Ok(ContractStateBinding {
        contract_set_identity: target.contract_set_identity().to_owned(),
        deployment_identity: target.deployment_identity().to_owned(),
        state_schema_sha256: target.state_schema_sha256().to_owned(),
        address: target.contract_address().to_owned(),
        operation: target.operation.clone(),
        context_identity: current.identity.clone(),
        current_state_sha256: Some(hex::encode(Sha256::digest(&current.state_bytes))),
        current_state: Some(current.state_bytes.clone()),
        expected_state: encode(predicted)?,
        deployment: false,
    })
}
