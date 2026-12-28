use super::proving::{prove_intent, verify_service_response};
use super::{
    Abort, ContractAction, ContractBundleSet, ContractCall, ContractState, EntryPointBuf, Error,
    Material, NativeIntent, ProofKind, ProofMarker, ProofPreimageVersioned, ProofRequest,
    ProofService, ProofVersioned, ProvedIntent, ProvedNativeIntent, Result, SelectedProof,
    ServiceError, TrustedParameters, VerifiedBundle, preview_call_activity,
};
use crate::{
    Db,
    assembly::{CheckedNativeCall, CompositionOffer, composition_parents, partition_composition},
    composition_wire::{self, MAX_DRAFT_BYTES, MAX_DRAFT_CALLS, PublicContext, PublicDraft},
};
use base_crypto::time::Timestamp;
use futures::Future;
use ledger::structure::{Intent, LedgerParameters, LedgerState, StandardTransaction};
use onchain_runtime::context::QueryContext;
use rand::{CryptoRng, Rng, SeedableRng, rngs::StdRng};
use sha2::{Digest, Sha256};
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
};
use storage::arena::Sp;
use transient_crypto::{
    commitment::{Pedersen, PedersenRandomness},
    curve::Fr,
    proofs::{KeyLocation, Zkir},
};

/// A single selection, a complete module, or the authenticated operations
/// installed together from one module. The selected key is always mandatory.
pub trait CompositionSource: Sync {
    fn resolve(&self, entry: &str) -> Result<BTreeMap<String, &VerifiedBundle>>;
}

impl CompositionSource for VerifiedBundle {
    fn resolve(&self, entry: &str) -> Result<BTreeMap<String, &VerifiedBundle>> {
        // Material::retained and the installed verifier check bind this name.
        Ok(BTreeMap::from([(entry.to_owned(), self)]))
    }
}

impl CompositionSource for ContractBundleSet {
    fn resolve(&self, _entry: &str) -> Result<BTreeMap<String, &VerifiedBundle>> {
        Ok(self
            .iter()
            .map(|(name, bundle)| (name.to_owned(), bundle))
            .collect())
    }
}

impl<const N: usize> CompositionSource for [&VerifiedBundle; N] {
    fn resolve(&self, _entry: &str) -> Result<BTreeMap<String, &VerifiedBundle>> {
        ContractBundleSet::authenticated_subset(self).map_err(|_| Error::InvalidArtifacts)
    }
}

/// Authenticated artifacts and trusted SRS for one call in intent order.
pub struct CompositionMaterial<'a> {
    pub bundle: &'a dyn CompositionSource,
    pub parameters: &'a TrustedParameters,
}

struct FrozenCall<'a> {
    key: KeyLocation,
    material: Material,
    parameters: &'a TrustedParameters,
    statement: Vec<Fr>,
    activity: Vec<Option<usize>>,
}

/// A frozen native intent with each operation bound to a verifier in a trusted ledger snapshot.
pub struct PreparedComposition<'a> {
    intent: NativeIntent,
    calls: Vec<FrozenCall<'a>>,
    chain_parameters: LedgerParameters,
    proved_from: BTreeMap<coin_structure::contract::ContractAddress, Vec<u8>>,
}

fn call_states(
    addresses: impl Iterator<Item = coin_structure::contract::ContractAddress>,
    snapshot: &LedgerState<Db>,
) -> Result<BTreeMap<coin_structure::contract::ContractAddress, Vec<u8>>> {
    addresses
        .map(|address| {
            let state = snapshot
                .contract
                .get(&address)
                .ok_or(Error::BindingMismatch)?;
            Ok((address, super::encode(state)?))
        })
        .collect()
}

impl<'a> PreparedComposition<'a> {
    #[cfg(feature = "localnet")]
    pub(crate) fn coins<'b>(
        &'b self,
        staged: &'b [(
            coin_structure::contract::ContractAddress,
            Vec<crate::ShieldedAction>,
        )],
    ) -> Result<Vec<crate::CallCoins<'b>>> {
        let mut coins = Vec::new();
        for (address, actions) in staged {
            let mut calls = self
                .intent
                .actions
                .iter_deref()
                .filter_map(|action| match action {
                    ContractAction::Call(call) if call.address == *address => Some(&**call),
                    ContractAction::Call(_)
                    | ContractAction::Deploy(_)
                    | ContractAction::Maintain(_) => None,
                });
            let (Some(call), None) = (calls.next(), calls.next()) else {
                return Err(Error::InvalidIntent);
            };
            coins.push(super::call_coins(call, actions));
        }
        Ok(coins)
    }

    /// Replay repeated addresses in ledger order from the snapshot's data
    /// and balances. LedgerState supplies neither a prospective block nor
    /// booked commitments, so their default context must satisfy this replay.
    fn replay_repeated_calls(
        public: &Intent<(), (), Pedersen, Db>,
        snapshot: &LedgerState<Db>,
    ) -> Result<()> {
        let mut seen = BTreeSet::new();
        let mut repeated = BTreeMap::new();
        for call in public.calls() {
            if !seen.insert(call.address) && !repeated.contains_key(&call.address) {
                repeated.insert(
                    call.address,
                    snapshot.index(call.address).ok_or(Error::BindingMismatch)?,
                );
            }
        }
        if repeated.is_empty() {
            return Ok(());
        }
        // LedgerState::apply_actions executes all guaranteed sections first.
        for guaranteed in [true, false] {
            for call in public.calls() {
                let Some(state) = repeated.get_mut(&call.address) else {
                    continue;
                };
                let Some(transcript) = (if guaranteed {
                    &call.guaranteed_transcript
                } else {
                    &call.fallible_transcript
                }) else {
                    continue;
                };
                let mut context = QueryContext::new(state.data.clone(), call.address);
                context.call_context = call.clone().context(
                    &Default::default(),
                    public,
                    state.clone(),
                    &Default::default(),
                );
                let result = context
                    .run_transcript(
                        transcript,
                        &snapshot.parameters.cost_model.runtime_cost_model,
                    )
                    .map_err(|_| Error::BindingMismatch)?;
                if result.context.effects != transcript.effects {
                    return Err(Error::BindingMismatch);
                }
                state.data = result.context.state;
                for (token, amount) in transcript.effects.unshielded_inputs.clone() {
                    let current = state.balance.get(&token).map(|value| *value).unwrap_or(0);
                    state.balance = state.balance.insert(
                        token,
                        current.checked_add(amount).ok_or(Error::BindingMismatch)?,
                    );
                }
                for (token, amount) in transcript.effects.unshielded_outputs.clone() {
                    let current = state.balance.get(&token).map(|value| *value).unwrap_or(0);
                    state.balance = state.balance.insert(
                        token,
                        current.checked_sub(amount).ok_or(Error::BindingMismatch)?,
                    );
                }
            }
        }
        Ok(())
    }

    /// Use a host-authenticated snapshot for key agreement and gas.
    /// Pass one material selection per call, in the same order as the intent.
    pub fn from_intent(
        intent: NativeIntent,
        snapshot: &LedgerState<Db>,
        material: &[CompositionMaterial<'a>],
    ) -> Result<Self> {
        if intent.actions.is_empty()
            || intent.actions.len() != material.len()
            || intent.dust_actions.is_some()
            || intent.guaranteed_unshielded_offer.is_some()
            || intent.fallible_unshielded_offer.is_some()
        {
            return Err(Error::InvalidIntent);
        }
        let mut calls = Vec::with_capacity(material.len());
        // Callers may supply an intent directly, bypassing offer assembly.
        let native_calls = intent.calls().collect::<Vec<_>>();
        if native_calls.len() != material.len() {
            return Err(Error::InvalidIntent);
        }
        let parents = composition_parents(&native_calls).map_err(|_| Error::InvalidIntent)?;
        StandardTransaction::new(
            &snapshot.network_id,
            [(1, intent.clone())].into_iter().collect(),
            None,
            Default::default(),
        )
        .sequencing_check()
        .map_err(|_| Error::InvalidIntent)?;
        Self::replay_repeated_calls(&intent.erase_proofs().erase_signatures(), snapshot)?;
        for ((call, selection), parent) in native_calls.into_iter().zip(material).zip(parents) {
            let ProofPreimageVersioned::V2(preimage) = &call.proof else {
                return Err(Error::InvalidIntent);
            };
            let material = material_for_call(call, snapshot, selection, parent.is_some())?;
            let parameters = selection.parameters;
            if preimage.key_location.0.as_ref()
                != format!("{}:{}", hex::encode(call.address.0.0), material.entrypoint)
            {
                return Err(Error::BindingMismatch);
            }
            let (commitment, opening) = preimage
                .communications_commitment
                .ok_or(Error::BindingMismatch)?;
            if commitment != call.communication_commitment || opening == Fr::from(0u64) {
                return Err(Error::BindingMismatch);
            }
            let activity = preimage
                .check(material.circuit.as_ir())
                .map_err(|_| Error::InvalidIntent)?;
            let preview = preview_call_activity(
                call,
                &activity,
                intent.binding_commitment.into(),
                &snapshot.parameters.cost_model.runtime_cost_model,
            )?;
            let mut bound = (**preimage).clone();
            bound.binding_input = preview.statement[0];
            if bound
                .check(material.circuit.as_ir())
                .map_err(|_| Error::BindingMismatch)?
                != activity
            {
                return Err(Error::BindingMismatch);
            }
            calls.push(FrozenCall {
                key: preimage.key_location.clone(),
                material,
                parameters,
                statement: preview.statement,
                activity,
            });
        }
        Ok(Self {
            proved_from: call_states(intent.calls().map(|call| call.address), snapshot)?,
            intent,
            calls,
            chain_parameters: (*snapshot.parameters).clone(),
        })
    }

    /// Attach and independently verify one proof per call. All calls share the same intent binding.
    pub async fn prove<S: ProofService>(
        &self,
        service: &S,
        max_response_bytes: usize,
        stop: impl Future<Output = Abort>,
    ) -> Result<ProvedIntent> {
        let calls: Vec<_> = self
            .calls
            .iter()
            .map(|call| SelectedProof {
                key: &call.key,
                material: &call.material,
                statement: &call.statement,
                activity: &call.activity,
                parameters: call.parameters,
            })
            .collect();
        let proved = prove_intent(
            &self.intent,
            &calls,
            &self.chain_parameters,
            service,
            max_response_bytes,
            stop,
        )
        .await?;
        if proved.actions.len() != calls.len() {
            return Err(Error::Attachment);
        }
        for (action, call) in proved.actions.iter_deref().zip(calls) {
            let ContractAction::Call(attached) = action else {
                return Err(Error::Attachment);
            };
            let ProofVersioned::V4(proof) = &attached.proof else {
                return Err(Error::Attachment);
            };
            if attached
                .public_inputs(proved.binding_commitment.into())
                .map_err(|_| Error::Attachment)?
                != call.statement
            {
                return Err(Error::BindingMismatch);
            }
            call.material
                .verifier
                .verify(
                    call.parameters.verifier(),
                    proof,
                    call.statement.iter().copied(),
                )
                .map_err(|_| Error::InvalidProof)?;
        }
        let mut result = ProvedIntent::checked_encoding(proved, None, &self.chain_parameters)?;
        result.proved_from.clone_from(&self.proved_from);
        Ok(result)
    }

    /// Prove every call on the host, with fresh entropy for each request.
    pub async fn prove_locally(
        &self,
        rng: impl Rng + CryptoRng,
        stop: impl Future<Output = Abort>,
    ) -> Result<ProvedIntent> {
        struct Local<R>(RefCell<R>);
        impl<R: Rng + CryptoRng> ProofService for Local<R> {
            async fn prove(
                &self,
                request: ProofRequest<'_>,
            ) -> std::result::Result<Vec<u8>, ServiceError> {
                let rng = StdRng::from_rng(&mut *self.0.borrow_mut()).map_err(|_| ServiceError)?;
                request.prove_locally(rng).await
            }
        }
        self.prove(&Local(RefCell::new(rng)), super::MAX_RESPONSE, stop)
            .await
    }
}

/// Key agreement covers the intersection of the resolved module and the chain.
/// The selected operation is mandatory, even if no other exports are installed.
fn verify_callee_exports(
    module: &BTreeMap<String, &VerifiedBundle>,
    deployed: &ContractState<Db>,
    entry: &str,
) -> Result<()> {
    let selected = module.get(entry).ok_or(Error::BindingMismatch)?;
    let exports = selected
        .exported_operations()
        .map_err(|_| Error::InvalidArtifacts)?;
    for name in exports {
        if name == entry {
            continue;
        }
        let entry = EntryPointBuf(name.as_bytes().to_vec());
        if deployed.operations.get(&entry).is_none() {
            continue;
        }
        let bundle = module.get(&name).ok_or(Error::BindingMismatch)?;
        if !bundle
            .installed_in(deployed, &entry)
            .map_err(|_| Error::InvalidArtifacts)?
        {
            return Err(Error::BindingMismatch);
        }
    }
    Ok(())
}

pub(super) fn material_for_call<P: ProofKind<Db>>(
    call: &ContractCall<P, Db>,
    snapshot: &LedgerState<Db>,
    selection: &CompositionMaterial<'_>,
    is_callee: bool,
) -> Result<Material> {
    let entry = std::str::from_utf8(&call.entry_point.0).map_err(|_| Error::InvalidIntent)?;
    let module = selection.bundle.resolve(entry)?;
    let selected = module.get(entry).ok_or(Error::BindingMismatch)?;
    let material = Material::retained(selected)?;
    if selection.parameters.k() != material.circuit.k() {
        return Err(Error::InvalidParameters);
    }
    let deployed = snapshot
        .contract
        .get(&call.address)
        .ok_or(Error::BindingMismatch)?;
    let installed = selected.installed_in(deployed, &call.entry_point);
    if !installed.map_err(|_| Error::InvalidArtifacts)?
        || call.entry_point.0 != material.entrypoint.as_bytes()
    {
        return Err(Error::BindingMismatch);
    }
    if is_callee {
        verify_callee_exports(&module, deployed, entry)?;
    }
    Ok(material)
}

/// Public request shared with the witness owners. Every owner should approve the ordered
/// calls, commitment and expiry before proving. The draft holds neither kind of opening.
#[derive(Clone)]
pub struct CompositionDraft {
    offers: Vec<CompositionOffer>,
    calls: Vec<ContractCall<(), Db>>,
    parents: Vec<Option<usize>>,
    public: Intent<(), (), Pedersen, Db>,
    network_id: String,
}

impl CompositionDraft {
    /// Recompute the public draft from the agreed offers and binding commitment.
    pub fn from_offers(
        offers: &[CompositionOffer],
        snapshot: &LedgerState<Db>,
        binding: Pedersen,
        ttl: u64,
    ) -> Result<Self> {
        if ttl == 0 {
            return Err(Error::InvalidIntent);
        }
        let partitioned = partition_composition(offers, &snapshot.parameters)
            .map_err(|_| Error::InvalidIntent)?;
        let cost = &snapshot.parameters.cost_model.runtime_cost_model;
        let calls = partitioned
            .calls
            .iter()
            .zip(offers)
            .map(|(call, offer)| {
                preview_call_activity(call, &offer.activity, binding, cost)
                    .map(|preview| preview.call)
            })
            .collect::<Result<Vec<_>>>()?;
        let public: Intent<(), (), Pedersen, Db> = Intent {
            guaranteed_unshielded_offer: None,
            fallible_unshielded_offer: None,
            actions: calls
                .iter()
                .cloned()
                .map(|call| ContractAction::Call(Sp::new(call)))
                .collect(),
            dust_actions: None,
            ttl: Timestamp::from_secs(ttl),
            binding_commitment: binding,
        };
        StandardTransaction {
            network_id: snapshot.network_id.clone(),
            binding_randomness: Default::default(),
            intents: [(1, public.clone())].into_iter().collect(),
            guaranteed_coins: None,
            fallible_coins: Default::default(),
        }
        .sequencing_check()
        .map_err(|_| Error::InvalidIntent)?;
        let draft = Self {
            offers: offers.to_vec(),
            calls,
            parents: partitioned.parents,
            public,
            network_id: snapshot.network_id.clone(),
        };
        draft.check_snapshot(snapshot)?;
        Ok(draft)
    }

    // Recheck the exact partitioned calls whenever the host supplies a snapshot.
    // A coherent sequence of offers can still start from an obsolete ledger state.
    fn check_snapshot(&self, snapshot: &LedgerState<Db>) -> Result<()> {
        if self.network_id != snapshot.network_id {
            return Err(Error::BindingMismatch);
        }
        PreparedComposition::replay_repeated_calls(&self.public, snapshot)
    }

    fn calls_sha256(&self) -> Result<[u8; 32]> {
        let bytes =
            composition_wire::encode(&self.calls, MAX_DRAFT_BYTES).map_err(|_| Error::Limit)?;
        Ok(Sha256::digest(bytes).into())
    }

    /// Encode the full ordered public draft, including a digest of its partitioned calls.
    pub fn public_bytes(&self) -> Result<Vec<u8>> {
        if self.offers.len() > MAX_DRAFT_CALLS {
            return Err(Error::Limit);
        }
        let mut budget = MAX_DRAFT_BYTES;
        let mut offers = Vec::with_capacity(self.offers.len());
        for offer in &self.offers {
            let bytes = offer.public_bytes().map_err(|_| Error::Limit)?;
            budget = budget.checked_sub(bytes.len()).ok_or(Error::Limit)?;
            offers.push(bytes);
        }
        composition_wire::encode(
            &PublicDraft {
                profile: crate::profile::NAME.into(),
                network_id: self.network_id.clone(),
                ttl: self.ttl(),
                binding: self.binding_commitment(),
                offers,
                calls_sha256: self.calls_sha256()?,
            },
            MAX_DRAFT_BYTES,
        )
        .map_err(|_| Error::Limit)
    }

    /// Import a public draft from the host's authenticated channel and rebuild its
    /// exact partitioned calls against the host's trusted snapshot.
    pub fn from_public_bytes(bytes: &[u8], snapshot: &LedgerState<Db>) -> Result<Self> {
        let wire: PublicDraft =
            composition_wire::decode(bytes, MAX_DRAFT_BYTES).map_err(|_| Error::InvalidIntent)?;
        if wire.profile != crate::profile::NAME || wire.network_id != snapshot.network_id {
            return Err(Error::BindingMismatch);
        }
        if wire.offers.len() > MAX_DRAFT_CALLS {
            return Err(Error::Limit);
        }
        let offers = wire
            .offers
            .iter()
            .map(|bytes| {
                CompositionOffer::from_public_bytes(bytes).map_err(|_| Error::InvalidIntent)
            })
            .collect::<Result<Vec<_>>>()?;
        let draft = Self::from_offers(&offers, snapshot, wire.binding, wire.ttl)?;
        if draft.calls_sha256()? != wire.calls_sha256 {
            return Err(Error::BindingMismatch);
        }
        Ok(draft)
    }

    pub fn calls(&self) -> &[ContractCall<(), Db>] {
        &self.calls
    }

    pub fn binding_commitment(&self) -> Pedersen {
        self.public.binding_commitment
    }

    pub fn ttl(&self) -> u64 {
        self.public.ttl.to_secs()
    }

    /// Produce only the requested slot's proof, using this owner's private execution locally.
    pub async fn prove_call(
        &self,
        index: usize,
        own_call: &CheckedNativeCall<'_>,
        snapshot: &LedgerState<Db>,
        selection: &CompositionMaterial<'_>,
        rng: impl Rng + CryptoRng,
    ) -> Result<Vec<u8>> {
        let expected = self.offers.get(index).ok_or(Error::InvalidIntent)?;
        self.check_snapshot(snapshot)?;
        let call = &self.calls[index];
        let own = own_call
            .composition_offer(&snapshot.parameters)
            .map_err(|_| Error::InvalidIntent)?;
        let before = &expected.pre_transcript;
        let actual = &own.pre_transcript;
        if own.entry_point != expected.entry_point
            || own.activity != expected.activity
            || own.commitment() != expected.commitment()
            || actual.program != before.program
            || actual.context.address != before.context.address
            || actual.context.state != before.context.state
            || PublicContext::from(&actual.context.call_context)
                != PublicContext::from(&before.context.call_context)
        {
            return Err(Error::BindingMismatch);
        }
        let material = material_for_call(call, snapshot, selection, self.parents[index].is_some())?;
        let statement = call
            .public_inputs(self.binding_commitment())
            .map_err(|_| Error::InvalidIntent)?;
        let mut preimage = own_call.composition_preimage(&own);
        preimage.binding_input = statement[0];
        if preimage
            .check(material.circuit.as_ir())
            .map_err(|_| Error::InvalidIntent)?
            != own.activity
        {
            return Err(Error::BindingMismatch);
        }
        let response = ProofRequest {
            preimage: &preimage,
            material: &material.native,
            prover: &material.prover,
            parameters: selection.parameters,
            max_response_bytes: super::MAX_RESPONSE,
            expected_statement: &statement,
            expected_activity: &own.activity,
        }
        .prove_locally(rng)
        .await
        .map_err(|_| Error::Service)?;
        verify_service_response(
            &material.verifier,
            selection.parameters,
            &statement,
            &response,
            super::MAX_RESPONSE,
        )?;
        Ok(response)
    }
}

/// Coordinator-owned commitment randomness and its exact public draft. This API receives
/// public offers and proofs. Only the individual owners provide private executions.
pub struct IndependentComposition {
    opening: PedersenRandomness,
    draft: CompositionDraft,
}

impl IndependentComposition {
    pub fn freeze(
        offers: &[CompositionOffer],
        snapshot: &LedgerState<Db>,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        let opening = NativeIntent::empty(rng, Timestamp::from_secs(ttl)).binding_randomness();
        let draft = CompositionDraft::from_offers(offers, snapshot, opening.into(), ttl)?;
        Ok(Self { opening, draft })
    }

    pub fn draft(&self) -> &CompositionDraft {
        &self.draft
    }

    /// Verify each detached proof against its frozen slot and attach to the same intent.
    pub fn attach(
        &self,
        responses: &[Vec<u8>],
        snapshot: &LedgerState<Db>,
        selected: &[CompositionMaterial<'_>],
    ) -> Result<ProvedIntent> {
        if responses.len() != self.draft.calls.len() || responses.len() != selected.len() {
            return Err(Error::InvalidResponse);
        }
        self.draft.check_snapshot(snapshot)?;
        let mut actions = Vec::with_capacity(responses.len());
        for (index, ((call, response), selection)) in self
            .draft
            .calls
            .iter()
            .zip(responses)
            .zip(selected)
            .enumerate()
        {
            let material = material_for_call(
                call,
                snapshot,
                selection,
                self.draft.parents[index].is_some(),
            )?;
            let statement = call
                .public_inputs(self.draft.binding_commitment())
                .map_err(|_| Error::InvalidIntent)?;
            let proof = verify_service_response(
                &material.verifier,
                selection.parameters,
                &statement,
                response,
                super::MAX_RESPONSE,
            )?;
            actions.push(ContractAction::<ProofMarker, Db>::Call(Sp::new(
                ContractCall {
                    address: call.address,
                    entry_point: call.entry_point.clone(),
                    guaranteed_transcript: call.guaranteed_transcript.clone(),
                    fallible_transcript: call.fallible_transcript.clone(),
                    communication_commitment: call.communication_commitment,
                    proof: ProofVersioned::V4(proof),
                },
            )));
        }
        let intent = ProvedNativeIntent {
            guaranteed_unshielded_offer: None,
            fallible_unshielded_offer: None,
            actions: actions.into(),
            dust_actions: None,
            ttl: self.draft.public.ttl,
            binding_commitment: self.opening,
        };
        let mut result = ProvedIntent::checked_encoding(intent, None, &snapshot.parameters)?;
        result.proved_from =
            call_states(result.native().calls().map(|call| call.address), snapshot)?;
        Ok(result)
    }
}

#[cfg(test)]
#[test]
#[ignore = "requires the NativeTaggedAccumulation bundles in NOCTIUM_COMPOSITION_SHARED_BUNDLES"]
fn shared_export_keys_match_authenticated_module() {
    use crate::artifacts::{Role, verify};
    use onchain_runtime::state::ContractOperation;
    use std::path::PathBuf;

    let root = PathBuf::from(std::env::var_os("NOCTIUM_COMPOSITION_SHARED_BUNDLES").unwrap());
    let pins: std::collections::BTreeMap<String, String> =
        serde_json::from_str(&std::env::var("NOCTIUM_COMPOSITION_SHARED_PINS").unwrap()).unwrap();
    let bundles = ["inputsOnly", "outputsOnly", "settle"]
        .map(|name| verify(&root.join(name), Some(&pins[name])).unwrap());
    let module = ContractBundleSet::new(bundles.into()).unwrap();
    let operation = |name| {
        let bytes = module
            .operation(name)
            .unwrap()
            .file(Role::VerifierKey)
            .unwrap();
        ContractOperation::new(Some(super::decode(bytes).unwrap()), None)
    };
    let entry = "inputsOnly";
    let selected = module.operation(entry).unwrap();
    let mut state = ContractState::<Db>::default();
    state.operations = state
        .operations
        .insert(EntryPointBuf(entry.as_bytes().to_vec()), operation(entry));
    // An extra installed operation absent from the module is outside the intersection.
    state.operations = state
        .operations
        .insert(EntryPointBuf(b"other".to_vec()), operation("settle"));
    let single = selected.resolve(entry).unwrap();
    verify_callee_exports(&single, &state, entry).unwrap();
    let sibling = EntryPointBuf(b"outputsOnly".to_vec());
    state.operations = state
        .operations
        .insert(sibling.clone(), operation("outputsOnly"));
    let all = module.resolve(entry).unwrap();
    verify_callee_exports(&all, &state, entry).unwrap();
    // Only two of the three exported operations are installed.
    let sibling_bundle = module.operation("outputsOnly").unwrap();
    let installed = [sibling_bundle, selected];
    let subset = installed.resolve(entry).unwrap();
    assert_eq!(subset.len(), 2);
    assert!(!subset.contains_key("settle"));
    verify_callee_exports(&subset, &state, entry).unwrap();
    assert!(matches!(
        [selected, selected].resolve(entry),
        Err(Error::InvalidArtifacts)
    ));
    assert_eq!(
        verify_callee_exports(&single, &state, entry),
        Err(Error::BindingMismatch)
    );
    // A rotation of an uncalled shared key must reject the otherwise valid selection.
    state.operations = state.operations.insert(sibling, operation("settle"));
    assert_eq!(
        verify_callee_exports(&subset, &state, entry),
        Err(Error::BindingMismatch)
    );
}

#[cfg(feature = "localnet")]
#[test]
fn relay_destination_baseline_record() {
    use crate::{
        bundles::{Fixture, parameters::TestParameters},
        proof::{
            ContractOperationTarget, CurrentStateCompositionCall, CurrentStateContext,
            WitnessContractTarget, prepare_relay_destination_composition,
        },
    };
    use futures::executor::block_on;
    use ledger::structure::{INITIAL_PARAMETERS, LedgerState};
    use midnight_proofs::utils::SerdeFormat;
    use rand::{SeedableRng, rngs::StdRng};
    use std::collections::BTreeMap;
    use storage::arena::Sp;
    use transient_crypto::proofs::ParamsProverProvider;

    fn parameters(k: u8) -> TrustedParameters {
        let native = block_on(TestParameters.get_params(k)).unwrap();
        let mut encoded = Vec::new();
        native.0.write(&mut encoded, SerdeFormat::RawBytes).unwrap();
        TrustedParameters::from_bytes(&encoded, k, &crate::artifacts::digest(&encoded)).unwrap()
    }

    fn member(
        parameters: &TrustedParameters,
        seed: u64,
    ) -> (
        WitnessContractTarget,
        ContractOperationTarget,
        CurrentStateContext,
    ) {
        let fixture = Fixture::new();
        fixture.assemble_with_conditions(&[("call", 0)]);
        let bundle = fixture.verified("call");
        let bundles = ContractBundleSet::new(vec![bundle]).unwrap();
        let mut rng = StdRng::seed_from_u64(seed);
        let witness = WitnessContractTarget::from_state_config(
            bundles,
            br#"{"state":{}}"#,
            2_000_000_000,
            &mut rng,
        )
        .unwrap();
        let operation = witness
            .operation("call", parameters, 2_000_000_000)
            .unwrap();
        let binding = witness.deployment_binding("call").unwrap();
        let state = binding.expected_state().to_vec();
        let current = binding
            .admit_committed_state(&state, &state, &"a".repeat(64), true)
            .unwrap();
        (witness, operation, current)
    }

    let k = crate::load_circuit(crate::bundles::circuit_with_conditions(0).as_bytes())
        .unwrap()
        .k();
    let parameter = parameters(k);
    let wrong_parameter = parameters(2);
    let (relay, relay_target, relay_token) = member(&parameter, 232);
    let (destination, destination_target, destination_token) = member(&parameter, 233);
    assert_ne!(relay.contract_address(), destination.contract_address());

    let mut snapshot = LedgerState::<Db>::new("local-test");
    snapshot.parameters = Sp::new(INITIAL_PARAMETERS.clone());
    snapshot.contract = snapshot.contract.insert(
        super::parse_contract_address(relay.contract_address()).unwrap(),
        relay_token.state.clone(),
    );
    snapshot.contract = snapshot.contract.insert(
        super::parse_contract_address(destination.contract_address()).unwrap(),
        destination_token.state.clone(),
    );

    let mut relay_current = Some(relay_token);
    let mut destination_current = Some(destination_token);
    macro_rules! call {
        ($target:expr, $current:expr, $selected_parameters:expr) => {
            CurrentStateCompositionCall {
                target: $target,
                current: $current,
                parameters: $selected_parameters,
                inputs: BTreeMap::new(),
            }
        };
    }
    let mut rng = StdRng::seed_from_u64(234);

    let zero_opening = prepare_relay_destination_composition(
        call!(&relay_target, &mut relay_current, &parameter),
        call!(&destination_target, &mut destination_current, &parameter),
        &snapshot,
        Fr::from(0u64),
        &mut rng,
    )
    .err();
    assert_eq!(zero_opening, Some(Error::BindingMismatch));
    assert!(relay_current.is_some() && destination_current.is_some());

    let wrong_parameters = prepare_relay_destination_composition(
        call!(&relay_target, &mut relay_current, &parameter),
        call!(
            &destination_target,
            &mut destination_current,
            &wrong_parameter
        ),
        &snapshot,
        Fr::from(234u64),
        &mut rng,
    )
    .err();
    assert_eq!(wrong_parameters, Some(Error::InvalidParameters));
    assert!(relay_current.is_some() && destination_current.is_some());

    let mut missing_relay: Option<CurrentStateContext> = None;
    let missing_relay = prepare_relay_destination_composition(
        call!(&relay_target, &mut missing_relay, &parameter),
        call!(&destination_target, &mut destination_current, &parameter),
        &snapshot,
        Fr::from(234u64),
        &mut rng,
    )
    .err();
    assert_eq!(missing_relay, Some(Error::BindingMismatch));
    assert!(destination_current.is_some());

    let unlinked = prepare_relay_destination_composition(
        call!(&relay_target, &mut relay_current, &parameter),
        call!(&destination_target, &mut destination_current, &parameter),
        &snapshot,
        Fr::from(234u64),
        &mut rng,
    )
    .err();
    assert_eq!(unlinked, Some(Error::InvalidIntent));
    assert!(relay_current.is_some() && destination_current.is_some());
}
