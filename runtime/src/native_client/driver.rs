use super::*;

use super::step::{failed_step, step};
type Task = Pin<Box<dyn Future<Output = (State, Result<Json, client::Error>)> + Send + 'static>>;
pub(crate) struct Driver {
    pub(super) state: Option<State>,
    pub(super) task: Option<Task>,
    pub(super) recovery: Option<Arc<Recovery>>,
    pub(super) adapter: Adapter,
    pub(super) mode: Option<Command>,
    last: Json,
    cancel_prepare: bool,
    prepared_submit_dispatched: bool,
}
impl Driver {
    pub(crate) fn validate_descriptor(descriptor: &Descriptor) -> Result<(), client::Error> {
        descriptor.policy.validate()?;
        if descriptor.abi_version != 1 || !descriptor.capabilities.validate() {
            return Err(client::Error::Policy);
        }
        Ok(())
    }

    pub fn start(
        descriptor: Descriptor,
        setup_bytes: &[u8],
        contract: Contract,
    ) -> Result<Self, client::Error> {
        Self::validate_descriptor(&descriptor)?;
        let setup: Setup =
            serde_json::from_slice(setup_bytes).map_err(|_| client::Error::Identity)?;
        let raw: Private<Json> =
            serde_json::from_slice(setup_bytes).map_err(|_| client::Error::Identity)?;
        let context =
            private_json_bytes(&raw["hostContext"]).map_err(|_| client::Error::Identity)?;
        let (target, entry, _) = contract_identity(&contract)?;
        let mut runtime = host::Runtime::new(setup.host_context, &BTreeMap::new(), target, entry)
            .map_err(|_| client::Error::Identity)?;
        for stage in setup.stages {
            runtime.stage(stage).map_err(|_| client::Error::Identity)?;
        }
        runtime
            .execution_finished(true)
            .map_err(|_| client::Error::State)?;
        let policy = descriptor.policy.clone();
        Ok(Self::new(
            descriptor,
            State {
                policy,
                contract: Some(contract),
                runtime: Some(runtime),
                attempt: None,
                context,
                receipt: None,
                state_binding: None,
                proved_state: None,
                context_issued: false,
                durable: false,
                cancelled: false,
            },
        ))
    }

    pub(crate) fn start_with_state_binding(
        descriptor: Descriptor,
        setup_bytes: &[u8],
        contract: Contract,
        binding: ContractStateBinding,
    ) -> Result<Self, client::Error> {
        Self::validate_state_binding(&contract, &binding)?;
        let mut driver = Self::start(descriptor, setup_bytes, contract)?;
        driver
            .state
            .as_mut()
            .ok_or(client::Error::State)?
            .state_binding = Some(binding);
        Ok(driver)
    }

    pub(crate) fn start_with_runtime(
        descriptor: Descriptor,
        runtime: &mut Option<host::Runtime>,
        contract: Contract,
    ) -> Result<Self, client::Error> {
        Self::validate_descriptor(&descriptor)?;
        let (target, entrypoint, _) = contract_identity(&contract)?;
        let source_runtime = runtime.as_ref().ok_or(client::Error::State)?;
        if !source_runtime.has_target(&target, &entrypoint) {
            return Err(client::Error::Identity);
        }
        let context = Private::new(
            source_runtime
                .recovery_context()
                .map_err(|_| client::Error::Identity)?,
        );
        let context = private_json_bytes(&*context).map_err(|_| client::Error::Identity)?;
        let runtime = runtime.take().ok_or(client::Error::State)?;
        let policy = descriptor.policy.clone();
        Ok(Self::new(
            descriptor,
            State {
                policy,
                contract: Some(contract),
                runtime: Some(runtime),
                attempt: None,
                context,
                receipt: None,
                state_binding: None,
                proved_state: None,
                context_issued: false,
                durable: false,
                cancelled: false,
            },
        ))
    }

    /// Refuse to fund the call with `StaleState` once the contract leaves `proved`, a state from
    /// `proved_deployment_state`.
    pub(crate) fn require_deployed_state(&mut self, proved: Vec<u8>) -> Result<(), client::Error> {
        self.state
            .as_mut()
            .ok_or(client::Error::State)?
            .proved_state = Some(proved);
        Ok(())
    }

    pub(crate) fn start_with_runtime_and_binding(
        descriptor: Descriptor,
        runtime: &mut Option<host::Runtime>,
        contract: Contract,
        binding: ContractStateBinding,
    ) -> Result<Self, client::Error> {
        Self::validate_state_binding(&contract, &binding)?;
        let mut driver = Self::start_with_runtime(descriptor, runtime, contract)?;
        driver
            .state
            .as_mut()
            .ok_or(client::Error::State)?
            .state_binding = Some(binding);
        Ok(driver)
    }

    fn validate_state_binding(
        contract: &Contract,
        binding: &ContractStateBinding,
    ) -> Result<(), client::Error> {
        use ledger::structure::ContractAction;

        let (address, operation, _) = contract_identity(contract)?;
        let deployment = matches!(contract, Contract::Deployment { .. });
        let explicit_action = match contract {
            Contract::Call { intent, .. } => {
                matches!(
                    intent.actions.iter_deref().next(),
                    Some(ContractAction::Call(_))
                )
            }
            Contract::Deployment { intent, .. } => {
                matches!(
                    intent.actions.iter_deref().next(),
                    Some(ContractAction::Deploy(_))
                )
            }
            Contract::Maintenance { intent, .. } => matches!(
                intent.actions.iter_deref().next(),
                Some(ContractAction::Maintain(_))
            ),
        };
        require(
            explicit_action
                && binding.matches_target(&address, &operation)
                && binding.matches_event(deployment)
                && if deployment {
                    binding.current_state_bytes().is_none()
                } else {
                    binding.current_state_bytes().is_some()
                },
            client::Error::Identity,
        )
    }
    pub(super) fn new(descriptor: Descriptor, mut state: State) -> Self {
        state.policy = descriptor.policy.clone();
        Self {
            state: Some(state),
            task: None,
            recovery: None,
            adapter: Adapter {
                approval: None,
                mailbox: Arc::new(Mutex::new(Mailbox::default())),
                capabilities: descriptor.capabilities,
                policy: descriptor.policy,
            },
            mode: None,
            last: json!({"status":"ready"}),
            cancel_prepare: false,
            prepared_submit_dispatched: false,
        }
    }
    /// Recover only the expected transaction. Any other journal record fails with `Identity` in
    /// the first step, and the client then holds no attempt that a command could act on.
    pub fn recover_checked(
        descriptor: Descriptor,
        context: &[u8],
        transaction_id: &str,
    ) -> Result<Self, client::Error> {
        let recovery = Recovery {
            target: None,
            scope: RecoveryScope::transaction(transaction_id)?,
            trusted_immutable_digest: None,
        };
        Self::recover_from_journal(descriptor, context, recovery)
    }

    pub(crate) fn recover_with_target(
        descriptor: Descriptor,
        context: &[u8],
        target: &WitnessContractTarget,
        scope: RecoveryScope,
        trusted_immutable_digest: Option<String>,
    ) -> Result<Self, client::Error> {
        Self::recover_from_journal(
            descriptor,
            context,
            Recovery {
                target: Some(target.shared_for_recovery()),
                scope,
                trusted_immutable_digest,
            },
        )
    }

    pub(super) fn recover_from_journal(
        descriptor: Descriptor,
        context: &[u8],
        recovery: Recovery,
    ) -> Result<Self, client::Error> {
        Self::validate_descriptor(&descriptor)?;
        recovery_host_context(context)?;
        let policy = descriptor.policy.clone();
        let mut driver = Self::new(
            descriptor,
            State {
                policy,
                contract: None,
                runtime: None,
                attempt: None,
                context: Zeroizing::new(context.to_vec()),
                receipt: None,
                state_binding: None,
                proved_state: None,
                context_issued: false,
                durable: false,
                cancelled: false,
            },
        );
        driver.recovery = Some(Arc::new(recovery));
        driver.command(Command::Reload)?;
        Ok(driver)
    }

    pub fn command(&mut self, command: Command) -> Result<(), client::Error> {
        let prepared_submit = self.check_recovery_scope(command)?;
        if self.handle_running_command(command)? {
            return Ok(());
        }
        if self.handle_idle_command(command, prepared_submit)? {
            return Ok(());
        }
        self.start_command(command, prepared_submit)
    }

    fn check_recovery_scope(&self, command: Command) -> Result<bool, client::Error> {
        let scope = self.recovery.as_ref().map(|recovery| &recovery.scope);
        if scope.is_some_and(|scope| !scope.allows_command(command)) {
            return Err(client::Error::State);
        }
        Ok(command == Command::Submit && scope.is_some_and(RecoveryScope::requires_prepared))
    }

    fn handle_running_command(&mut self, command: Command) -> Result<bool, client::Error> {
        if self.task.is_none() {
            return Ok(false);
        }
        if command == Command::Cancel && self.mode == Some(Command::Prepare) {
            self.cancel_prepare = true;
            if let Some(request) = self.request() {
                self.complete(request.id, ServiceReply::Failure)?;
            }
            return Ok(true);
        }
        Err(client::Error::State)
    }

    fn handle_idle_command(
        &mut self,
        command: Command,
        prepared_submit: bool,
    ) -> Result<bool, client::Error> {
        let state = self.state.as_mut().ok_or(client::Error::State)?;
        if prepared_submit && (self.prepared_submit_dispatched || !state.durable) {
            return Err(client::Error::State);
        }
        if state.cancelled {
            return Err(client::Error::State);
        }
        if command == Command::Cancel
            && state.attempt.as_ref().is_some_and(|attempt| {
                !matches!(attempt.phase(), Ok(Phase::Prepared | Phase::Cancelled))
            })
        {
            return Err(client::Error::CancellationAfterBroadcast);
        }
        if command == Command::Prepare && state.contract.is_none() {
            return Err(client::Error::State);
        }
        if command == Command::Cancel && state.attempt.is_none() {
            state
                .runtime
                .as_mut()
                .ok_or(client::Error::State)?
                .cancel()
                .map_err(|_| client::Error::State)?;
            state.cancelled = true;
            self.last = json!({"status":"cancelled"});
            return Ok(true);
        }
        if command == Command::Prepare && state.attempt.is_some() {
            return Err(client::Error::State);
        }
        if command != Command::Prepare && command != Command::Reload && state.attempt.is_none() {
            return Err(client::Error::State);
        }
        if let Some(attempt) = &state.attempt {
            let phase = attempt.phase()?;
            let allowed = match command {
                Command::Discard => {
                    require(
                        attempt.never_persisted() && self.adapter.confirmed_absent(),
                        client::Error::State,
                    )?;
                    self.state = None;
                    self.last = json!({"status":"step_done"});
                    return Ok(true);
                }
                Command::Prepare => false,
                Command::Submit => {
                    phase == Phase::Prepared
                        || (!prepared_submit
                            && matches!(phase, Phase::Submitted | Phase::Uncertain))
                }
                Command::Observe => matches!(
                    phase,
                    Phase::Submitted
                        | Phase::Uncertain
                        | Phase::AwaitingCas
                        | Phase::PartiallyAccepted
                        | Phase::Committed
                        | Phase::Conflicted
                ),
                Command::Commit => {
                    matches!(
                        phase,
                        Phase::AwaitingCas | Phase::Committed | Phase::Conflicted
                    )
                }
                Command::Cancel => matches!(phase, Phase::Prepared | Phase::Cancelled),
                Command::Deadline => matches!(
                    phase,
                    Phase::Prepared | Phase::Submitted | Phase::Uncertain | Phase::Cancelled
                ),
                Command::Reload => true,
            };
            if !allowed {
                return Err(client::Error::State);
            }
        }
        Ok(false)
    }

    fn start_command(
        &mut self,
        command: Command,
        prepared_submit: bool,
    ) -> Result<(), client::Error> {
        self.adapter.begin_command()?;
        let state = self.state.take().ok_or(client::Error::State)?;
        self.prepared_submit_dispatched |= prepared_submit;
        self.mode = Some(command);
        self.task = Some(Box::pin(step(
            state,
            command,
            self.adapter.clone(),
            self.recovery.clone(),
        )));
        Ok(())
    }

    pub fn poll(&mut self) -> Result<(), client::Error> {
        for _ in 0..3 {
            if self.cancel_prepare
                && let Some(q) = self.request()
            {
                self.complete(q.id, ServiceReply::Failure)?;
            }
            let Some(task) = self.task.as_mut() else {
                break;
            };
            let waker = noop_waker();
            let mut context = Context::from_waker(&waker);
            match task.as_mut().poll(&mut context) {
                Poll::Ready((mut state, result)) => {
                    if self.cancel_prepare {
                        self.cancel_prepare = false;
                        // The last signing reply can win the race with cancellation.
                        // A newly bound attempt must complete SDK cancellation durably.
                        if state.attempt.is_some() {
                            self.adapter.begin_command()?;
                            self.mode = Some(Command::Cancel);
                            self.task = Some(Box::pin(step(
                                state,
                                Command::Cancel,
                                self.adapter.clone(),
                                None,
                            )));
                            continue;
                        }
                        if let Some(runtime) = state.runtime.as_mut()
                            && runtime.cancel().is_err()
                        {
                            self.last =
                                json!({"status":"step_error","error":"noctium_client_State"});
                            self.state = Some(state);
                            self.task = None;
                            self.mode = None;
                            break;
                        }
                        state.cancelled = true;
                        self.last = json!({"status":"cancelled","phase":"Cancelled"});
                    } else {
                        self.last = match result {
                            Ok(value) => value,
                            Err(error) => failed_step(&state, error),
                        };
                    }
                    self.state = Some(state);
                    self.task = None;
                    self.mode = None;
                    break;
                }
                Poll::Pending => {
                    if !self.cancel_prepare {
                        break;
                    }
                }
            }
        }
        Ok(())
    }
    pub fn request(&self) -> Option<Arc<Request>> {
        self.adapter
            .mailbox
            .lock()
            .ok()?
            .pending
            .as_ref()
            .map(|p| p.request.clone())
    }
    pub fn complete(&self, id: u64, reply: ServiceReply) -> Result<(), client::Error> {
        let mut m = self
            .adapter
            .mailbox
            .lock()
            .map_err(|_| client::Error::State)?;
        let p = m.pending.as_ref().ok_or(client::Error::State)?;
        if p.request.id != id || !p.request.accepts(&reply) {
            return Err(client::Error::Identity);
        }
        let p = m.pending.take().ok_or(client::Error::State)?;
        p.sender.send(reply).map_err(|_| client::Error::State)
    }
    pub fn status(&self) -> Json {
        if let Some(request) = self.request() {
            return request.metadata();
        }
        let mut status = self.last.clone();
        status["abiVersion"] = json!(1);
        status["profile"] = json!(crate::profile::NAME);
        status["busy"] = json!(self.task.is_some());
        if let Some(state) = &self.state {
            if let Some(attempt) = &state.attempt {
                let t = attempt.transaction();
                status["phase"] = json!(format!("{:?}", attempt.phase().unwrap_or(Phase::Failed)));
                status["attemptId"] = json!(attempt.record().identity().attempt_id);
                status["transactionId"] = json!(t.transaction_id());
                status["contractAddress"] = json!(t.contract_address());
                status["event"] = json!(format!("{:?}", t.event()));
                status["durableAcknowledged"] = json!(state.durable);
                if let Some(cas) = attempt.record().cas_receipt() {
                    status["privateCommitted"] = json!(cas.committed);
                    status["privateRevision"] = json!(cas.revision);
                    status["privateAcknowledged"] =
                        json!(state.runtime.as_ref().is_some_and(|runtime| {
                            runtime.matches_cas(cas.committed, &cas.revision)
                        }));
                }
            } else if let Some(contract) = &state.contract {
                let intent = contract.intent();
                if let Ok(digest) = intent_sha256(intent) {
                    status["intentSha256"] = json!(digest);
                }
                if let Ok((a, e, _)) = contract_identity(contract) {
                    status["contractAddress"] = json!(a);
                    status["entrypoint"] = json!(e)
                }
            }
            if state.cancelled {
                status["phase"] = json!("Cancelled")
            }
            let partial = state
                .attempt
                .as_ref()
                .and_then(|attempt| attempt.record().partial_receipt());
            if let Some(receipt) = state
                .receipt
                .as_ref()
                .or(partial.map(|value| &value.receipt))
            {
                status["receipt"] = json!({"blockHash":receipt.block_hash,"height":receipt.height.to_string(),"finalizedHash":receipt.finalized_hash,"finalizedHeight":receipt.finalized_height.to_string(),"extrinsicHash":receipt.extrinsic_hash,"extrinsicIndex":receipt.extrinsic_index,"transactionId":receipt.transaction_id,"intentId":receipt.intent_id,"contractAddress":receipt.contract_address,"event":format!("{:?}",receipt.event),"contractStateBytes":receipt.contract_state.len(),"contractStateSha256":crate::artifacts::digest(&receipt.contract_state)})
            }
            if let Some(partial) = partial {
                status["receipt"]["outcome"] = json!("partialSuccess");
                status["receipt"]["segments"] = json!(partial.segments);
                status["receipt"]["entrypointHex"] = json!(hex::encode(&partial.entrypoint));
            }
        }
        status
    }
    pub fn detachable(&self) -> bool {
        if self.task.is_some() {
            return false;
        }
        self.state
            .as_ref()
            .is_none_or(|s| s.attempt.is_none() || s.durable)
    }
    pub fn recovery_context(&self) -> Option<&[u8]> {
        self.state.as_ref().map(|state| state.context.as_slice())
    }
    pub fn transaction(&self) -> Result<Vec<u8>, client::Error> {
        Ok(self
            .state
            .as_ref()
            .and_then(|s| s.attempt.as_ref())
            .ok_or(client::Error::State)?
            .transaction()
            .bytes()
            .to_vec())
    }
    pub fn receipt_state(&self) -> Result<Vec<u8>, client::Error> {
        let state = self.state.as_ref().ok_or(client::Error::State)?;
        let receipt = state
            .receipt
            .as_ref()
            .or_else(|| {
                let partial = state.attempt.as_ref()?.record().partial_receipt()?;
                Some(&partial.receipt)
            })
            .ok_or(client::Error::State)?;
        Ok(receipt.contract_state.clone())
    }

    pub fn current_state_context(&mut self) -> Result<CurrentStateContext, client::Error> {
        let state = self.state.as_mut().ok_or(client::Error::State)?;
        require(!state.context_issued, client::Error::State)?;
        let binding = state.state_binding.as_ref().ok_or(client::Error::State)?;
        let attempt = state.attempt.as_ref().ok_or(client::Error::State)?;
        let receipt = state.receipt.as_ref().ok_or(client::Error::Receipt)?;
        let transaction = attempt.transaction();
        transaction.check_receipt(receipt)?;
        require(
            state.durable && attempt.phase()? == Phase::Committed,
            client::Error::State,
        )?;
        let cas = attempt.record().cas_receipt().ok_or(client::Error::State)?;
        require(
            cas.committed && &cas.identity == attempt.record().identity(),
            client::Error::Receipt,
        )?;
        if let Some(runtime) = &state.runtime {
            require(
                runtime.matches_cas(cas.committed, &cas.revision),
                client::Error::Receipt,
            )?;
        } else {
            return Err(client::Error::State);
        }
        let deployment = match transaction.event() {
            client::ContractEvent::Deploy => true,
            client::ContractEvent::Call | client::ContractEvent::Maintain => false,
        };
        let journal_identity = attempt.record().identity();
        let checkpoint =
            serde_json::to_vec(&(receipt, journal_identity, cas, binding.context_identity()))
                .map_err(|_| client::Error::Identity)?;
        let context = binding
            .admit_committed_state_on_chain(
                &receipt.contract_state,
                transaction.expected_state(),
                &crate::artifacts::digest(&checkpoint),
                deployment,
                &receipt.chain,
            )
            .map_err(|_| client::Error::Receipt)?;
        state.context_issued = true;
        Ok(context)
    }
}
