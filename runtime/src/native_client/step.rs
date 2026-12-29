use super::*;

pub(super) async fn step(
    mut state: State,
    command: Command,
    adapter: Adapter,
    recovery: Option<Arc<Recovery>>,
) -> (State, Result<Json, client::Error>) {
    let result = async {
        match command {
            Command::Prepare => {
                let contract = state.contract.as_ref().ok_or(client::Error::State)?;
                let (contract_address, entrypoint, event) = contract_identity(contract)?;
                let intent = contract.intent();
                let subject = Arc::new(ApprovalSubject {
                    intent_sha256: intent_sha256(intent)?,
                    attempt_id: recovery_host_context(&state.context)?.attempt_id,
                    contract_address,
                    entrypoint: (event == client::ContractEvent::Call).then_some(entrypoint),
                    event,
                });
                let adapter = Adapter {
                    approval: Some(subject.clone()),
                    ..adapter.clone()
                };
                let policy = state.policy.clone();
                let binding = state.state_binding.as_ref();
                let proved_state = binding
                    .and_then(ContractStateBinding::current_state_bytes)
                    .or(state.proved_state.as_deref());
                // Maintenance compares its complete successor after preparation instead.
                let bound = match contract {
                    Contract::Call {
                        chain_parameters, ..
                    } => {
                        let origin = client::CallOrigin {
                            states: intent
                                .calls()
                                .zip(proved_state)
                                .map(|(call, state)| (call.address, state.to_vec()))
                                .collect(),
                            chain_parameters,
                        };
                        BoundTransaction::prepare_proved_call(
                            intent, origin, policy, &adapter, &adapter, &adapter,
                        )
                        .await?
                    }
                    Contract::Deployment { .. } | Contract::Maintenance { .. } => {
                        BoundTransaction::prepare(intent, policy, &adapter, &adapter, &adapter)
                            .await?
                    }
                };
                require(
                    bound.contract_address() == subject.contract_address
                        && bound.event() == subject.event,
                    client::Error::Identity,
                )?;
                if bound.event() == client::ContractEvent::Maintain {
                    check_maintenance_successor(
                        state
                            .state_binding
                            .as_ref()
                            .map(ContractStateBinding::expected_state),
                        bound.expected_state(),
                    )?;
                }
                state.attempt = Some(SubmissionAttempt::new(
                    bound,
                    &subject.attempt_id,
                    state.runtime.as_mut().ok_or(client::Error::State)?,
                )?);
            }
            Command::Reload => {
                let ctx = recovery_host_context(&state.context)?;
                let mut attempt = SubmissionAttempt::recover(&adapter, &ctx.attempt_id).await?;
                let transaction = attempt.transaction();
                if transaction.policy() != &state.policy {
                    return Err(client::Error::Network);
                }
                if let Some(recovery) = &recovery {
                    recovery.scope.validate_transaction(&transaction)?;
                    recovery.scope.validate_phase(&attempt)?;
                }
                let runtime = restored_runtime(&state.context, &attempt)?;
                let pinned = recovery
                    .as_ref()
                    .and_then(|recovery| recovery.trusted_immutable_digest.as_ref());
                let expected_digest = match (pinned, state.attempt.as_ref()) {
                    (Some(digest), _) => Some(digest.clone()),
                    (None, Some(previous)) => Some(previous.record().immutable_digest()?),
                    (None, None) => None,
                };
                if let Some(expected_digest) = expected_digest {
                    require(
                        attempt.record().immutable_digest()? == expected_digest,
                        client::Error::Identity,
                    )?;
                }
                if let Some(target) = recovery
                    .as_ref()
                    .and_then(|recovery| recovery.target.as_ref())
                {
                    let binding = target
                        .recovery_binding(&attempt)
                        .map_err(|_| client::Error::Identity)?;
                    state.state_binding = Some(binding);
                }
                if let Some(previous) = &state.attempt {
                    attempt.keep_landed(previous);
                }
                state.runtime = Some(runtime);
                state.receipt = None;
                state.attempt = Some(attempt);
                state.contract = None;
                state.durable = true;
            }
            command => {
                let attempt = state.attempt.as_mut().ok_or(client::Error::State)?;
                let runtime = state.runtime.as_mut().ok_or(client::Error::State)?;
                match command {
                    Command::Submit => {
                        attempt.submit_once(runtime, &adapter, &adapter).await?;
                        state.durable = true;
                    }
                    Command::Observe => {
                        let terminal =
                            matches!(attempt.phase()?, Phase::Committed | Phase::Conflicted);
                        match attempt.observe_once(runtime, &adapter, &adapter).await {
                            Ok(Some(receipt)) => {
                                if let ObservedReceipt::Full(receipt) = receipt {
                                    state.receipt = Some(receipt);
                                }
                                if !terminal {
                                    state.durable = true;
                                }
                            }
                            Ok(None) => {}
                            // observe_once returns Rejected only after validating the
                            // store acknowledgement. A phase alone cannot prove durability.
                            Err(client::Error::Rejected) if attempt.phase()? == Phase::Rejected => {
                                state.durable = true;
                            }
                            Err(error) => return Err(error),
                        }
                    }
                    Command::Commit => {
                        attempt.commit_private(runtime, &adapter, 1).await?;
                        state.durable = true;
                    }
                    Command::Cancel => {
                        attempt.cancel(runtime, &adapter).await?;
                        state.durable = true;
                        state.cancelled = true;
                    }
                    Command::Deadline => {
                        let phase = attempt.phase()?;
                        if phase == Phase::Cancelled {
                            attempt.cancel(runtime, &adapter).await?;
                            state.durable = true;
                            return Err(client::Error::Deadline);
                        }
                        let result = attempt.deadline(runtime, &adapter).await;
                        if result == Err(client::Error::Deadline)
                            && matches!(
                                phase,
                                Phase::Prepared | Phase::Submitted | Phase::Uncertain
                            )
                        {
                            state.durable = true;
                        }
                        result?;
                    }
                    _ => return Err(client::Error::State),
                }
            }
        }
        Ok(json!({"status":"step_done"}))
    }
    .await;
    if result.is_err() && !(command == Command::Deadline && result == Err(client::Error::Deadline))
    {
        // A failed read leaves the acknowledged record as it was. A write without a checked
        // acknowledgement does not, and a failed reload cannot confirm the record.
        state.durable &= command != Command::Reload
            && !adapter.has_unsettled_write()
            && state
                .attempt
                .as_ref()
                .is_some_and(SubmissionAttempt::is_acknowledged);
    }
    (state, result)
}
/// The status of a step that failed. A partly failed transaction still applied its guaranteed part,
/// so the host needs to know whether there was one besides the fee.
pub(super) fn failed_step(state: &State, error: client::Error) -> Json {
    let mut status = json!({"status":"step_error","error":error.to_string()});
    if error == client::Error::FailedInPart {
        let applied = state
            .attempt
            .as_ref()
            .and_then(|attempt| attempt.transaction().has_guaranteed_part().ok());
        status["guaranteedPartApplied"] = json!(applied);
    }
    status
}
