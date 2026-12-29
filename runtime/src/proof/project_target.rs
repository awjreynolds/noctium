use super::*;
#[cfg(feature = "localnet")]
use crate::CompilerRecord;
use crate::client::{ContractEvent, SubmissionAttempt};
#[cfg(feature = "localnet")]
use crate::proof::maintenance_proposal::KeyUpdate;
#[cfg(feature = "localnet")]
use onchain_runtime::context::QueryContext;

fn saved_deployment(attempt: &SubmissionAttempt) -> Result<ledger::structure::ContractDeploy<Db>> {
    let transaction = attempt.transaction();
    if transaction.event() != ContractEvent::Deploy
        || transaction.policy().profile != crate::profile::NAME
    {
        return Err(Error::BindingMismatch);
    }
    let sealed: crate::funding::SealedTransaction = decode(transaction.bytes())?;
    let ledger::structure::Transaction::Standard(sealed) = sealed else {
        return Err(Error::BindingMismatch);
    };
    let intent = sealed
        .intents
        .get(&crate::funding::CONTRACT_SEGMENT)
        .ok_or(Error::BindingMismatch)?;
    if intent.actions.len() != 1 {
        return Err(Error::BindingMismatch);
    }
    let Some(ContractAction::Deploy(deployment)) = intent.actions.iter_deref().next() else {
        return Err(Error::BindingMismatch);
    };
    if hex::encode(deployment.address().0.0) != transaction.contract_address()
        || encode(&deployment.initial_state)? != transaction.expected_state()
    {
        return Err(Error::BindingMismatch);
    }
    Ok((**deployment).clone())
}

#[cfg(feature = "localnet")]
fn check_saved_storage(plan: &Plan, data: &onchain_runtime::state::ChargedState<Db>) -> Result<()> {
    let slots = crate::root_layout::split_root(
        data.get_ref(),
        crate::ledger_schema::key_codec::root_entries(plan),
    )
    .map_err(|_| Error::BindingMismatch)?;
    crate::ledger_schema::key_codec::validate_declared_opaque_bytes_state(plan, data)
        .map_err(|_| Error::BindingMismatch)?;
    for (declaration, value) in plan.state.iter().zip(&slots) {
        if declaration.kind.get("cell").is_some() {
            crate::ledger_schema::record_values::root_cell_value(declaration, value)
                .map_err(|_| Error::BindingMismatch)?;
        }
    }
    Ok(())
}

impl WitnessContractTarget {
    /// Authenticate the original deployment from a trusted durable attempt.
    /// Receipt and private-CAS recovery remain necessary before state admission.
    pub fn restore_deployment(
        self,
        attempt: &SubmissionAttempt,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        let deployment = saved_deployment(attempt)?;
        let mut inner = Arc::try_unwrap(self.inner).map_err(|_| Error::BindingMismatch)?;
        inner.deployment = inner
            .deployment
            .with_retained_deployment(deployment, ttl, rng)
            .map_err(|_| Error::BindingMismatch)?;
        inner.deployment_identity = deployment_identity(inner.deployment.intent())?;
        Ok(Self {
            inner: Arc::new(inner),
        })
    }

    pub fn with_authority(
        self,
        authority: ContractMaintenanceAuthority,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        let mut inner = Arc::try_unwrap(self.inner).map_err(|_| Error::BindingMismatch)?;
        if inner.replacement.is_some() {
            return Err(Error::BindingMismatch);
        }
        inner.deployment = inner
            .deployment
            .with_authority(authority, ttl, rng)
            .map_err(|_| Error::InvalidIntent)?;
        inner.ready_state = inner
            .deployment
            .ready_state()
            .map_err(|_| Error::InvalidIntent)?;
        inner.deployment_identity = deployment_identity(inner.deployment.intent())?;
        Ok(Self {
            inner: Arc::new(inner),
        })
    }
}

#[cfg(feature = "localnet")]
fn name_ledger_assertions(plan: &mut Plan, source: &[u8], record: &CompilerRecord) -> Option<()> {
    #[derive(serde::Deserialize)]
    struct Assertions {
        guards: Vec<crate::Expr>,
    }
    let messages = &record.assertion_diagnostics;
    let Assertions { guards } = serde_json::from_slice(source).ok()?;
    if plan.circuit.diagnostics.is_empty() && guards.len() == messages.len() {
        plan.circuit.diagnostics = guards.into_iter().zip(messages.clone()).collect();
    }
    Some(())
}

#[cfg(feature = "localnet")]
impl ContractOperationTarget {
    pub(crate) fn refused_assertion(
        &self,
        current: &CurrentStateContext,
        inputs: &BTreeMap<String, Json>,
        snapshot: &Snapshot,
    ) -> Option<String> {
        let bundle = self.bundle().ok()?;
        let record = CompilerRecord::from_metadata(
            bundle.file(Role::Metadata).ok()?,
            self.inner.bundles.contract_name(),
            &self.operation,
        )
        .ok()?;
        let (mut plan, circuit) = record
            .load(
                bundle.file(Role::Plan).ok()?,
                bundle.file(Role::Circuit).ok()?,
            )
            .ok()?;
        if bundle.file(Role::WitnessControl).is_ok() {
            name_ledger_assertions(&mut plan, bundle.file(Role::Plan).ok()?, &record)?;
        }
        let address = parse_contract_address(self.contract_address()).ok()?;
        let mut context = QueryContext::new(current.state.data.clone(), address);
        context.call_context.balance = current.state.balance.clone();
        context.call_context.tblock = snapshot.block.tblock;
        context.call_context.tblock_err = snapshot.block.tblock_err;
        context.call_context.parent_block_hash = snapshot.block.parent_block_hash;
        context.call_context.last_block_time = snapshot.block.last_block_time;
        let execution =
            crate::prepare_with_context(&plan, inputs, context, &snapshot.state.parameters).ok()?;
        crate::check(&execution, &circuit).err()?;
        execution.failed_assertion_message()
    }
}

#[cfg(feature = "localnet")]
type Check<T> = std::result::Result<T, &'static str>;
#[cfg(feature = "localnet")]
const OPERATIONS: &str =
    "Operations changed outside this revision. Check the address and restore the recorded session.";
#[cfg(feature = "localnet")]
const AUTHORITY: &str =
    "Authority changed outside this revision. Check the owner and restore the recorded session.";
#[cfg(feature = "localnet")]
const COUNTER: &str =
    "Counter changed outside this revision. Obtain a current report even if the keys match.";
#[cfg(feature = "localnet")]
const INVALID: &str = "Invalid revision. Rebuild the project and check the deployment record.";

#[cfg(feature = "localnet")]
fn check_identity(
    state: &ContractState<Db>,
    operations: &AuthenticatedOperations,
    authority: &ContractMaintenanceAuthority,
) -> Check<()> {
    if state.operations.size() as usize != operations.operations.len()
        || operations.operations.iter().any(|(name, op)| {
            state
                .operations
                .get(&EntryPointBuf(name.as_bytes().to_vec()))
                .as_deref()
                != Some(op)
        })
    {
        return Err(OPERATIONS);
    }
    let actual = &state.maintenance_authority;
    if actual.committee != authority.committee || actual.threshold != authority.threshold {
        return Err(AUTHORITY);
    }
    if actual.counter != authority.counter {
        return Err(COUNTER);
    }
    Ok(())
}

#[cfg(feature = "localnet")]
impl WitnessContractTarget {
    pub(crate) fn check_revision(
        bundles: &ContractBundleSet,
        bytes: &[u8],
        authority: &ContractMaintenanceAuthority,
    ) -> Check<()> {
        let state = decode(bytes).map_err(|_| INVALID)?;
        check_identity(
            &state,
            &AuthenticatedOperations::new(bundles).map_err(|_| INVALID)?,
            authority,
        )
    }

    pub(crate) fn project_revision(
        bundles: ContractBundleSet,
        bundle: &str,
        original: &SubmissionAttempt,
        latest: &SubmissionAttempt,
        authority: ContractMaintenanceAuthority,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Check<Self> {
        if bundles.identity() != bundle {
            return Err(INVALID);
        }
        let operations = AuthenticatedOperations::new(&bundles).map_err(|_| INVALID)?;
        let state: ContractState<Db> =
            decode(latest.transaction().expected_state()).map_err(|_| INVALID)?;
        check_identity(&state, &operations, &authority)?;
        let deployment = saved_deployment(original).map_err(|_| INVALID)?;
        check_saved_storage(&operations.plan, &deployment.initial_state.data)
            .map_err(|_| INVALID)?;
        let mut owner = deployment.initial_state.maintenance_authority.clone();
        owner.counter = authority.counter;
        if owner != authority
            || latest.transaction().contract_address() != original.transaction().contract_address()
        {
            return Err(INVALID);
        }
        crate::constructor::check_sealed_state(
            &operations.plan,
            &deployment.initial_state.data,
            &state.data,
        )
        .map_err(|_| "Sealed state changed. Check the deployment and use deploy --new.")?;
        let deployment = crate::assembly::PreparedOperationMapDeployment::from_deployment(
            operations.contract,
            deployment,
            ttl,
            rng,
        )
        .map_err(|_| INVALID)?;
        let mut ready_state = deployment.ready_state().map_err(|_| INVALID)?;
        ready_state.operations = state.operations;
        ready_state.maintenance_authority = authority;
        Ok(Self {
            inner: Arc::new(WitnessContractInner {
                replacement: None,
                initial_keys_checked: false,
                bundles,
                deployment_identity: deployment_identity(deployment.intent())
                    .map_err(|_| INVALID)?,
                ready_state,
                deployment,
                state_schema_sha256: operations.state_schema_sha256,
            }),
        })
    }

    pub(crate) fn project_update(
        &self,
        mut current: CurrentStateContext,
        snapshot: &Snapshot,
        next: &ContractBundleSet,
        ttl: u64,
        signer: &base_crypto::schnorr::SigningKey,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Check<(NativeIntent, Vec<u8>, Json)> {
        let address = parse_contract_address(self.contract_address()).map_err(|_| INVALID)?;
        let live = snapshot.state.contract.get(&address).ok_or(INVALID)?;
        if !self.maintenance_context_matches(&current)
            || current.chain_identity.as_ref() != Some(&snapshot.chain)
            || current.state.maintenance_authority != self.inner.ready_state.maintenance_authority
        {
            return Err(INVALID);
        }
        let operations = AuthenticatedOperations::new(&self.inner.bundles).map_err(|_| INVALID)?;
        check_identity(
            live,
            &operations,
            &self.inner.ready_state.maintenance_authority,
        )?;
        crate::constructor::check_sealed_state(
            &operations.plan,
            &self.inner.ready_state.data,
            &live.data,
        )
        .map_err(|_| "Sealed state changed. Check the deployment and use deploy --new.")?;
        crate::ledger_fields(&operations.plan, &live.data)
            .map_err(|_| "Stored fields do not decode. Check the deployment before retrying.")?;
        current.state_bytes = encode(live).map_err(|_| INVALID)?;
        current.state = live.clone();
        current.identity = digest_parts(&[
            current.identity.as_bytes(),
            snapshot.finalized_hash.as_bytes(),
            &current.state_bytes,
        ]);
        let (expected, updates) = replacements(&current.state, next)?;
        let proposal = self
            .maintenance_proposal(&current, &expected, updates, ttl)
            .map_err(|_| INVALID)?;
        let changes = proposal.summary().map_err(|_| INVALID)?["verifierChanges"].take();
        let (intent, binding) = proposal.sign(signer, rng).map_err(|_| AUTHORITY)?;
        Ok((intent, binding.expected_state().to_vec(), changes))
    }
}

#[cfg(feature = "localnet")]
fn replacements(
    state: &ContractState<Db>,
    next: &ContractBundleSet,
) -> Check<(ContractState<Db>, Vec<KeyUpdate>)> {
    let mut expected = state.clone();
    let mut updates = Vec::new();
    let mut inserts = Vec::new();
    if next.iter().count() != state.operations.size() as usize {
        return Err("Adding or removing operations requires deploy --new.");
    }
    for (name, bundle) in next.iter() {
        let entry = EntryPointBuf(name.as_bytes().to_vec());
        let prior = state
            .operations
            .get(&entry)
            .ok_or("Renaming operations requires deploy --new.")?;
        let key = bundle.circuit_verifier().ok_or(INVALID)?;
        let op = key.operation();
        if *prior != op {
            updates.push(KeyUpdate::Remove(entry.clone()));
            inserts.push(KeyUpdate::Insert(entry.clone(), key.clone()));
            expected.operations = expected.operations.insert(entry, op);
        }
    }
    if updates.is_empty() {
        return Err("Nothing to change. No update sent. Restore the recorded source to call.");
    }
    updates.extend(inserts);
    expected.maintenance_authority.counter = state
        .maintenance_authority
        .counter
        .checked_add(1)
        .ok_or("Counter exhausted. Use deploy --new.")?;
    Ok((expected, updates))
}

#[cfg(all(test, feature = "localnet"))]
#[path = "project_target_tests.rs"]
mod tests;

#[cfg(feature = "localnet")]
impl PreparedProof {
    pub(crate) fn public_transition(&self) -> Option<(&[u8], &[u8])> {
        let binding = self.contract_binding.as_ref()?;
        Some((binding.current_state_bytes()?, binding.expected_state()))
    }
}

#[cfg(all(test, feature = "localnet"))]
mod upgrade_tests {
    use super::*;
    use crate::bundles::parameters::TestParameters;
    use base_crypto::hash::HashOutput;
    use coin_structure::coin::{TokenType, UnshieldedTokenType};
    use onchain_runtime::state::{ChargedState, StateValue};
    use rand::{SeedableRng, rngs::StdRng};
    use storage::{arena::Sp, storage::HashMap};

    fn contract(entries: &[(&str, usize)]) -> ContractBundleSet {
        use serde_json::json;
        let cells = json!([
            {"name":"layout","kind":{"cell":"UIntRange<65536>"},"sealed":true},
            {"name":"balances","kind":{"map":["UIntRange<256>","UIntRange<256>"]}}
        ]);
        let value = json!({"tag":"uint","value":"512","maximum":"512"});
        let expression = json!({"tag":"cast","type":"UIntRange<65536>","value":value});
        let constructor = json!({"parameters":[],"initializers":[{
            "state":"layout","type":"UIntRange<65536>",
            "value":{"kind":"scalarExpression","expression":expression}
        }]});
        let fixture = crate::proof::key_check_tests::byte_total(&cells, None, Some(constructor));
        fixture.assemble_with_conditions(entries);
        let bundles = ContractBundleSet::new(
            entries
                .iter()
                .map(|(name, _)| fixture.verified(name))
                .collect(),
        )
        .unwrap();
        bundles.check_keys(&TestParameters).unwrap();
        bundles
    }

    #[test]
    fn project_upgrade_whole_difference_preserves_map_and_coins_at_each_counter() {
        let first = contract(&[("a", 1), ("b", 2), ("c", 1)]);
        let second = contract(&[("a", 2), ("b", 1), ("c", 1)]);
        let mut rng = StdRng::seed_from_u64(243);
        let mut state = ContractState::<Db>::default();
        state.maintenance_authority.committee = vec![ContractMaintenanceVerifyingKey::Schnorr(
            base_crypto::schnorr::SigningKey::sample(&mut rng).verifying_key(),
        )];
        for (name, op) in AuthenticatedOperations::new(&first).unwrap().operations {
            state.operations = state
                .operations
                .insert(EntryPointBuf(name.into_bytes()), op);
        }
        state.balance = state.balance.insert(
            TokenType::Unshielded(UnshieldedTokenType(HashOutput([1; 32]))),
            91,
        );
        state.data = ChargedState::new(StateValue::Map(
            HashMap::new().insert(1u8.into(), StateValue::Cell(Sp::new(7u8.into()))),
        ));
        let check = |state: &ContractState<Db>, authority: &ContractMaintenanceAuthority| {
            WitnessContractTarget::check_revision(&first, &encode(state).unwrap(), authority)
        };
        assert_eq!(check(&state, &state.maintenance_authority), Ok(()));
        let mut owner = state.maintenance_authority.clone();
        owner.threshold += 1;
        assert_eq!(check(&state, &owner), Err(AUTHORITY));
        owner = state.maintenance_authority.clone();
        owner.committee.clear();
        assert_eq!(check(&state, &owner), Err(AUTHORITY));
        for counter in [0, 1, 17, u32::MAX - 1] {
            state.maintenance_authority.counter = counter;
            let (next, changes) = replacements(&state, &second).unwrap();
            assert!(
                matches!(changes.as_slice(),[KeyUpdate::Remove(a),KeyUpdate::Remove(b),KeyUpdate::Insert(c,_),KeyUpdate::Insert(d,_)] if a == c && b == d && a != b)
            );
            assert_eq!(next.maintenance_authority.counter, counter + 1);
            assert_eq!(next.data, state.data);
            assert_eq!(next.balance, state.balance);
            assert_eq!(check(&next, &state.maintenance_authority), Err(OPERATIONS));
            assert_eq!(
                WitnessContractTarget::check_revision(
                    &second,
                    &encode(&next).unwrap(),
                    &next.maintenance_authority
                ),
                Ok(())
            );
            if counter < u32::MAX - 1 {
                let (restored, _) = replacements(&next, &first).unwrap();
                assert_eq!(restored.operations, state.operations);
                assert_eq!(check(&restored, &state.maintenance_authority), Err(COUNTER));
            }
        }
        assert!(
            replacements(&state, &first)
                .err()
                .unwrap()
                .contains("Nothing to change")
        );
        state.maintenance_authority.counter = u32::MAX;
        assert!(
            replacements(&state, &second)
                .err()
                .unwrap()
                .contains("exhausted")
        );
        let mut wrong = state.clone();
        wrong.operations = wrong.operations.remove(&EntryPointBuf(b"a".to_vec()));
        assert_eq!(check(&wrong, &state.maintenance_authority), Err(OPERATIONS));
        assert_eq!(
            replacements(&wrong, &second).err(),
            Some("Adding or removing operations requires deploy --new.")
        );
        let op = wrong.operations.get(&EntryPointBuf(b"b".to_vec())).unwrap();
        wrong.operations = wrong
            .operations
            .insert(EntryPointBuf(b"d".to_vec()), (*op).clone());
        assert_eq!(
            replacements(&wrong, &second).err(),
            Some("Renaming operations requires deploy --new.")
        );
        let mut extra = state.clone();
        extra.operations = extra
            .operations
            .insert(EntryPointBuf(b"d".to_vec()), (*op).clone());
        assert_eq!(check(&extra, &state.maintenance_authority), Err(OPERATIONS));
        for entry in [b"a", b"b", b"c"] {
            let mut damaged = state.clone();
            let name = EntryPointBuf(entry.to_vec());
            damaged.operations = damaged.operations.remove(&name);
            assert_eq!(
                check(&damaged, &state.maintenance_authority),
                Err(OPERATIONS)
            );
            let mut changed = (*state.operations.get(&name).unwrap()).clone();
            changed.v4 = None;
            damaged.operations = damaged.operations.insert(name, changed);
            assert_eq!(
                check(&damaged, &state.maintenance_authority),
                Err(OPERATIONS)
            );
        }
    }

    #[test]
    fn project_upgrade_signs_one_update_for_the_balance_of_a_fake_chain() {
        let ttl = 2_000_000_000;
        let mut rng = StdRng::seed_from_u64(243);
        let signer = base_crypto::schnorr::SigningKey::sample(&mut rng);
        let wrong = base_crypto::schnorr::SigningKey::sample(&mut rng);
        let authority = ContractMaintenanceAuthority {
            committee: vec![ContractMaintenanceVerifyingKey::Schnorr(
                signer.verifying_key(),
            )],
            threshold: 1,
            counter: 0,
        };
        let target = WitnessContractTarget::from_state_config(
            contract(&[("a", 1), ("b", 2)]),
            br#"{"state":{}}"#,
            ttl,
            &mut rng,
        )
        .and_then(|target| target.with_authority(authority, ttl, &mut rng))
        .unwrap();
        let next = contract(&[("a", 2), ("b", 1)]);
        let address = parse_contract_address(target.contract_address()).unwrap();
        let mut live = target.inner.ready_state.clone();
        live.balance = live.balance.insert(
            TokenType::Unshielded(UnshieldedTokenType(HashOutput([2; 32]))),
            57,
        );
        let mut snapshot = Snapshot {
            chain: ChainIdentity {
                network_id: "undeployed".into(),
                genesis: "1".repeat(64),
                spec_version: 1,
                transaction_version: 1,
                profile: crate::profile::NAME.into(),
            },
            height: 22,
            finalized_hash: "a".repeat(64),
            state: LedgerState::new("undeployed"),
            block: BlockContext::default(),
        };
        snapshot.state.contract = snapshot.state.contract.insert(address, live.clone());
        let mut update = |snapshot: &Snapshot, key: &base_crypto::schnorr::SigningKey| {
            let mut current = crate::proof::key_check_tests::deployed(&target, "a");
            current.chain_identity = Some(snapshot.chain.clone());
            target.project_update(current, snapshot, &next, ttl, key, &mut rng)
        };
        let data = |layout: u16, value| {
            ChargedState::new(crate::root_layout::join_root(vec![
                StateValue::Cell(Sp::new(layout.into())),
                StateValue::Map(HashMap::new().insert(1u8.into(), value)),
            ]))
        };
        let valid = || StateValue::Cell(Sp::new(7u8.into()));
        for (bad, reason) in [
            (
                data(513, valid()),
                "Sealed state changed. Check the deployment and use deploy --new.",
            ),
            (
                data(512, StateValue::Map(HashMap::new())),
                "Stored fields do not decode. Check the deployment before retrying.",
            ),
        ] {
            live.data = bad;
            snapshot.state.contract = snapshot.state.contract.insert(address, live.clone());
            assert_eq!(update(&snapshot, &signer).err(), Some(reason));
        }
        live.data = data(512, valid());
        assert_ne!(target.inner.ready_state.data, live.data);
        snapshot.state.contract = snapshot.state.contract.insert(address, live.clone());
        assert_eq!(update(&snapshot, &wrong).err(), Some(AUTHORITY));
        let (intent, bytes, changes) = update(&snapshot, &signer).unwrap();
        assert_eq!(intent.actions.len(), 1);
        let Some(ContractAction::Maintain(signed)) = intent.actions.iter_deref().next() else {
            panic!("missing update")
        };
        assert_eq!(signed.address, address);
        assert_eq!(signed.counter, 0);
        assert_eq!(signed.updates.len(), 4);
        assert_eq!(signed.signatures.len(), 1);
        assert_eq!(changes.as_array().unwrap().len(), 2);
        let expected: ContractState<Db> = decode(&bytes).unwrap();
        assert_eq!(live.balance, expected.balance);
        assert_eq!(live.data, expected.data);
        assert_eq!(expected.maintenance_authority.counter, 1);
        live.maintenance_authority.counter = 2;
        snapshot.state.contract = snapshot.state.contract.insert(address, live);
        assert_eq!(update(&snapshot, &signer).err(), Some(COUNTER));
    }
}
