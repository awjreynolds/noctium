//! Native assembly of private, unbalanced deploy/call intents. No proving or network.
#[cfg(test)]
mod composition_gas_tests;
pub mod continuation;
#[cfg(test)]
mod mint_parent_replay;
pub(crate) mod prepared_callee;

use crate::CheckedCircuit;
use crate::artifacts::{Role, VerifiedBundle};
use crate::circuit_keys::{CircuitKeys, CircuitVerifier};
#[cfg(test)]
use crate::create_state;
use crate::{
    Config, Db, Execution, LEDGER_REVISION, Plan, PreparationCursor, ZKIR_REVISION, field_value,
    preparation::finish_preparation,
    transaction_shape::{UserOffer, split_calls},
    unshielded_caller::SnapshotUnshieldedSpendScope,
};
use anyhow::{Context, Result, anyhow, ensure};
use base_crypto::time::Timestamp;
use coin_structure::coin::PublicAddress;
#[cfg(feature = "localnet")]
use coin_structure::contract::ContractAddress;
use ledger::{
    construct::{ContractCallPrototype, PreTranscript},
    structure::{
        ContractAction, ContractCall, ContractDeploy, Intent, LedgerParameters, ProofKind,
        ProofPreimageMarker, ProofPreimageVersioned, Signature, StandardTransaction,
    },
};
use onchain_runtime::{
    context::{BlockContext, QueryContext},
    result_mode::ResultModeVerify,
    state::{ContractMaintenanceAuthority, ContractOperation, ContractState, EntryPointBuf},
    transcript::Transcript,
};
use rand::{CryptoRng, Rng, rngs::OsRng};
use serde_json::{Value as Json, json};
use serialize::{Deserializable, Serializable, Tagged, tagged_deserialize, tagged_serialize};
use sha2::{Digest, Sha256};
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
    fs,
    io::Write,
    ops::Deref,
    path::{Path, PathBuf},
};
use transient_crypto::{
    commitment::PedersenRandomness,
    curve::Fr,
    proofs::{KeyLocation, ParamsProverProvider, ProofPreimage, VerifierKey, Zkir},
};

pub type NativeIntent = Intent<Signature, ProofPreimageMarker, PedersenRandomness, Db>;

#[derive(Clone, Copy)]
enum Caller<'a> {
    Absent,
    #[cfg(feature = "localnet")]
    Contract(ContractAddress),
    User(&'a SnapshotUnshieldedSpendScope<'a>),
}

impl Caller<'_> {
    fn address(self) -> Option<PublicAddress> {
        match self {
            Self::Absent => None,
            #[cfg(feature = "localnet")]
            Self::Contract(address) => Some(PublicAddress::Contract(address)),
            Self::User(scope) => Some(PublicAddress::User(scope.address())),
        }
    }

    fn offer(self) -> Option<UserOffer> {
        match self {
            Self::Absent => None,
            #[cfg(feature = "localnet")]
            Self::Contract(_) => None,
            Self::User(scope) => Some(scope.guaranteed_offer()),
        }
    }
}

/// One prepared source call and the initial ledger context used to replay it.
pub struct CheckedNativeCall<'a> {
    pub execution: &'a Execution,
    pub circuit: &'a CheckedCircuit,
    pub initial_context: QueryContext<Db>,
    pub entry_point: EntryPointBuf,
    pub communication_commitment_rand: Fr,
}

/// Public program, context and commitments for one independently prepared call.
#[derive(Clone)]
pub struct CompositionOffer {
    pub(crate) pre_transcript: PreTranscript<Db>,
    pub(crate) entry_point: EntryPointBuf,
    pub(crate) activity: Vec<Option<usize>>,
}

impl CompositionOffer {
    pub fn commitment(&self) -> Fr {
        self.pre_transcript.comm_comm.expect("checked public offer")
    }
}

impl CheckedNativeCall<'_> {
    /// Project only fields that the ledger will use to partition and replay this call.
    pub fn composition_offer(&self, parameters: &LedgerParameters) -> Result<CompositionOffer> {
        let context = &self.initial_context;
        let execution = self.execution;
        ensure!(
            context.effects == Default::default(),
            "native intent requires a fresh effects context for each call"
        );
        ensure!(
            self.communication_commitment_rand != Fr::from(0u64),
            "native call commitment randomness must be nonzero"
        );
        let name = std::str::from_utf8(&self.entry_point)?;
        ensure!(
            execution.preimage.key_location.0 == name,
            "native entrypoint differs from the checked relation"
        );
        let replay = context
            .query(
                &execution.program,
                None,
                &parameters.cost_model.runtime_cost_model,
            )
            .map_err(|_| anyhow!("native execution does not replay from the supplied context"))?;
        ensure!(
            replay.context.address == execution.after.address
                && replay.context.state == execution.after.state
                && replay.context.effects == execution.after.effects,
            "native execution differs from the supplied initial context"
        );
        // Bind the supplied relation to this execution before checking the
        // offer-specific preimage below.
        crate::check(execution, self.circuit)?;
        let commitment = onchain_runtime::communication_commitment(
            execution.call_input()?,
            execution.call_output()?,
            self.communication_commitment_rand,
        );
        let offer = CompositionOffer {
            pre_transcript: PreTranscript {
                context: context.clone(),
                program: execution.program.clone(),
                comm_comm: Some(commitment),
            },
            entry_point: self.entry_point.clone(),
            activity: execution.activity_schedule.clone(),
        };
        let active = self
            .composition_preimage(&offer)
            .check(self.circuit.as_ir())
            .map_err(|_| anyhow!("native call preimage failed the official circuit checker"))?;
        ensure!(
            active == offer.activity
                && active.iter().filter(|skip| skip.is_none()).count() == execution.program.len(),
            "native call activity metadata differs from its checked relation"
        );
        Ok(offer)
    }

    pub(crate) fn composition_preimage(&self, offer: &CompositionOffer) -> ProofPreimage {
        let mut expected = self.execution.preimage.clone();
        expected.key_location = KeyLocation(Cow::Owned(format!(
            "{}:{}",
            hex::encode(self.initial_context.address.0.0),
            String::from_utf8_lossy(&self.entry_point),
        )));
        expected.communications_commitment =
            Some((offer.commitment(), self.communication_commitment_rand));
        expected
    }
}

/// Ledger partitioning tracks call indices. A separate address check is needed:
/// two different invocations of the same contract have distinct commitments.
pub(crate) fn composition_parents<P: ProofKind<Db>>(
    calls: &[&ContractCall<P, Db>],
) -> Result<Vec<Option<usize>>> {
    let mut commitments = BTreeMap::new();
    for (index, call) in calls.iter().enumerate() {
        ensure!(
            commitments
                .insert(call.communication_commitment, index)
                .is_none(),
            "native intent requires unique communication commitments"
        );
    }
    let mut parents = vec![None; calls.len()];
    for (index, call) in calls.iter().enumerate() {
        for claim in call
            .guaranteed_transcript
            .iter()
            .chain(call.fallible_transcript.iter())
            .flat_map(|transcript| transcript.effects.claimed_contract_calls.iter())
        {
            let (_, address, entry_hash, commitment) = (*claim).deref().into_inner();
            let child = commitments
                .get(&commitment)
                .copied()
                .filter(|&child| {
                    child > index
                        && calls[child].address == address
                        && calls[child].entry_point.ep_hash() == entry_hash
                })
                .context("contract claim has no matching later call in this intent")?;
            ensure!(
                parents[child].replace(index).is_none(),
                "contract call has multiple claims"
            );
            // Every parent precedes its child, so this path is already complete.
            // Walking only this path permits later siblings to reuse the address.
            let mut ancestor = Some(index);
            while let Some(parent) = ancestor {
                ensure!(
                    calls[parent].address != address,
                    "contract call reenters an ancestor address"
                );
                ancestor = parents[parent];
            }
        }
    }
    Ok(parents)
}

pub(crate) struct CompositionForest {
    pub calls: Vec<ContractCall<(), Db>>,
    pub parents: Vec<Option<usize>>,
}

pub(crate) fn partition_composition(
    offers: &[CompositionOffer],
    parameters: &LedgerParameters,
) -> Result<CompositionForest> {
    ensure!(!offers.is_empty(), "expected at least one native call");
    let pre_transcripts: Vec<_> = offers
        .iter()
        .map(|offer| offer.pre_transcript.clone())
        .collect();
    let partitions = split_calls(&pre_transcripts, None, parameters)
        .context("official native call forest partition failed")?;
    ensure!(
        partitions.len() == offers.len(),
        "invalid native partition count"
    );

    let mut actions = Vec::with_capacity(offers.len());
    for (offer, (mut guaranteed, fallible)) in offers.iter().zip(partitions) {
        let context = &offer.pre_transcript.context;
        if guaranteed.is_none() && fallible.is_none() {
            guaranteed = Some(empty_transcript(
                context,
                &parameters.cost_model.runtime_cost_model,
            )?);
        }
        actions.push(ContractCall {
            address: context.address,
            entry_point: offer.entry_point.clone(),
            guaranteed_transcript: guaranteed.map(storage::arena::Sp::new),
            fallible_transcript: fallible.map(storage::arena::Sp::new),
            communication_commitment: offer.commitment(),
            proof: (),
        });
    }
    let parents = composition_parents(&actions.iter().collect::<Vec<_>>())?;
    let mut previous = BTreeMap::new();
    for (offer, &parent) in offers.iter().zip(&parents) {
        let context = &offer.pre_transcript.context;
        match (context.call_context.caller, parent) {
            (Some(PublicAddress::Contract(caller)), Some(index))
                if caller == actions[index].address => {}
            (Some(PublicAddress::Contract(_)), _) | (Some(PublicAddress::User(_)), Some(_)) => {
                return Err(anyhow!(
                    "supplied caller context does not match the contract call forest"
                ));
            }
            _ => {}
        }
        // The partitioner replays each supplied context in isolation. Compare
        // every repeated address to the previous call's actual state transition.
        if let Some(before) = previous.insert(context.address, &offer.pre_transcript) {
            let after = before
                .context
                .query(
                    &before.program,
                    None,
                    &parameters.cost_model.runtime_cost_model,
                )
                .map_err(|_| anyhow!("previous native call failed state replay"))?;
            ensure!(
                context.state == after.context.state,
                "native call starts from stale contract state"
            );
        }
    }
    Ok(CompositionForest {
        calls: actions,
        parents,
    })
}

/// Build one private, unbalanced intent from prepared calls in ledger execution
/// order. The host supplies the call contexts. The ledger verifies their actual
/// state, operation keys and effects when the proved transaction is submitted.
pub fn assemble_checked_calls(
    calls: &[CheckedNativeCall<'_>],
    parameters: &LedgerParameters,
    ttl: u64,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<NativeIntent> {
    ensure!(ttl > 0, "TTL must be explicit Unix seconds");
    let offers = calls
        .iter()
        .map(|call| call.composition_offer(parameters))
        .collect::<Result<Vec<_>>>()?;
    let public = partition_composition(&offers, parameters)?.calls;
    let mut intent = NativeIntent::empty(rng, Timestamp::from_secs(ttl));
    for ((call, offer), action) in calls.iter().zip(&offers).zip(&public) {
        let expected = call.composition_preimage(offer);
        intent = intent.add_call::<ProofPreimage>(ContractCallPrototype {
            address: action.address,
            entry_point: action.entry_point.clone(),
            op: ContractOperation::new(None, None),
            guaranteed_public_transcript: action.guaranteed_transcript.as_deref().cloned(),
            fallible_public_transcript: action.fallible_transcript.as_deref().cloned(),
            private_transcript_outputs: expected
                .private_transcript
                .iter()
                .copied()
                .map(field_value)
                .collect(),
            input: call.execution.call_input()?,
            output: call.execution.call_output()?,
            communication_commitment_rand: call.communication_commitment_rand,
            key_location: expected.key_location.clone(),
            inner_proofs: expected.inner_proofs.clone(),
        });
        let ContractAction::Call(native) = intent
            .actions
            .get(intent.actions.len() - 1)
            .context("ledger constructor omitted the checked call")?
        else {
            return Err(anyhow!("ledger constructor returned an unexpected action"));
        };
        let ProofPreimageVersioned::V2(preimage) = &native.proof else {
            return Err(anyhow!("unsupported preimage version"));
        };
        ensure!(
            native.address == action.address
                && native.entry_point == action.entry_point
                && native.communication_commitment == action.communication_commitment
                && **preimage == expected,
            "ledger constructor changed the checked call or its preimage"
        );
    }
    StandardTransaction::new(
        "",
        [(1, intent.clone())].into_iter().collect(),
        None,
        Default::default(),
    )
    .sequencing_check()
    .map_err(|_| anyhow!("official native call sequencing rejected"))?;
    Ok(intent)
}

fn empty_transcript(
    context: &QueryContext<Db>,
    cost: &onchain_runtime::cost_model::CostModel,
) -> Result<Transcript<Db>> {
    let query = context
        .query::<ResultModeVerify>(&[], None, cost)
        .map_err(|_| anyhow!("empty native transcript query rejected"))?;
    Ok(Transcript {
        gas: query.gas_cost,
        effects: query.context.effects,
        program: Vec::<onchain_runtime::ops::Op<ResultModeVerify, Db>>::new().into(),
        version: Some(storage::arena::Sp::new(Transcript::<Db>::VERSION)),
    })
}

/// Explicit input bytes. There is no key among them: the assembler makes both keys from the
/// circuit after it has compared the circuit with the compiler's metadata.
pub struct Inputs<'a> {
    /// The bytes of the `noctium.json` that the compiler wrote with this plan and circuit.
    pub metadata: &'a [u8],
    pub plan: &'a [u8],
    pub circuit: &'a [u8],
    /// The current ledger parameters of the chain that will run the call, as it returns them.
    pub chain_parameters: &'a [u8],
    pub config: &'a [u8],
    pub ttl_unix: u64,
}
fn bytes<T: Serializable + Tagged>(value: &T) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    tagged_serialize(value, &mut bytes)?;
    Ok(bytes)
}
fn decode<T: Serializable + Deserializable + Tagged>(value: &[u8]) -> Result<T> {
    let mut reader = value;
    let decoded = tagged_deserialize(&mut reader)?;
    ensure!(reader.is_empty(), "trailing serialized bytes");
    Ok(decoded)
}
fn roundtrip<T: Serializable + Deserializable + Tagged>(value: &T) -> Result<(T, Vec<u8>)> {
    let encoded = bytes(value)?;
    let decoded = decode(&encoded)?;
    ensure!(
        bytes(&decoded)? == encoded,
        "native serialization roundtrip changed bytes"
    );
    Ok((decoded, encoded))
}
fn digest(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}
fn real_preimage(intent: &NativeIntent) -> Result<&ProofPreimage> {
    ensure!(
        intent.actions.len() == 1,
        "expected exactly one contract call"
    );
    let Some(ContractAction::Call(call)) = intent.actions.iter_deref().next() else {
        return Err(anyhow!("expected contract call"));
    };
    match &call.proof {
        ProofPreimageVersioned::V2(preimage) => Ok(preimage),
        _ => Err(anyhow!("unsupported preimage version")),
    }
}

fn nonzero_random(rng: &mut (impl Rng + CryptoRng)) -> Result<Fr> {
    // Bound both zero rejection and noncanonical field rejection from a broken host RNG.
    for _ in 0..128 {
        let mut bytes = zeroize::Zeroizing::new([0u8; 32]);
        rng.fill_bytes(&mut *bytes);
        if let Some(value) = Fr::from_le_bytes(&*bytes)
            && value != Fr::from(0u64)
        {
            return Ok(value);
        }
    }
    Err(anyhow!("host entropy rejected"))
}
#[cfg_attr(
    not(feature = "localnet"),
    allow(dead_code, reason = "only a relay pair reads the call context back")
)]
struct Built {
    initial: ContractState<Db>,
    predicted: ContractState<Db>,
    execution: Execution,
    initial_context: QueryContext<Db>,
    entry_point: EntryPointBuf,
    communication_commitment_rand: Fr,
    deploy: NativeIntent,
    call: NativeIntent,
    address: String,
    operations: usize,
    guaranteed: usize,
    fallible: usize,
}

/// Checked execution data retained only while assembling a relay/destination pair.
#[cfg(feature = "localnet")]
pub(crate) struct CheckedCurrentStateCall {
    pub(crate) execution: Execution,
    pub(crate) initial_context: QueryContext<Db>,
    pub(crate) entry_point: EntryPointBuf,
    pub(crate) communication_commitment_rand: Fr,
    pub(crate) predicted: ContractState<Db>,
}

pub(crate) struct PreparedDeployment {
    pub(crate) intent: NativeIntent,
    pub(crate) address: String,
    pub(crate) entrypoint: String,
}

pub struct PreparedOperationMapDeployment {
    intent: NativeIntent,
    address: String,
    contract: String,
}
impl PreparedOperationMapDeployment {
    pub fn intent(&self) -> &NativeIntent {
        &self.intent
    }

    pub fn address(&self) -> &str {
        &self.address
    }

    pub fn contract(&self) -> &str {
        &self.contract
    }

    pub(crate) fn ready_state(&self) -> Result<ContractState<Db>> {
        let Some(ContractAction::Deploy(deployment)) = self.intent.actions.iter_deref().next()
        else {
            return Err(anyhow!("native target deployment missing"));
        };
        Ok(deployment.initial_state.clone())
    }

    pub(crate) fn with_installation_subset(
        &self,
        installed: &BTreeSet<String>,
        authority: ContractMaintenanceAuthority,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        ensure!(ttl > 0, "TTL must be explicit Unix seconds");
        ensure!(
            self.intent.actions.len() == 1,
            "native target deployment missing"
        );
        let Some(ContractAction::Deploy(deployment)) = self.intent.actions.iter_deref().next()
        else {
            return Err(anyhow!("native target deployment missing"));
        };
        ensure!(
            hex::encode(deployment.address().0.0) == self.address,
            "native target address mismatch"
        );

        let mut initial = deployment.initial_state.clone();
        let known: BTreeSet<String> = initial
            .operations
            .iter()
            .map(|pair| {
                let (name, _) = &*pair;
                String::from_utf8(name.0.clone()).context("invalid operation name in target")
            })
            .collect::<Result<_>>()?;
        ensure!(
            !installed.is_empty(),
            "installation subset must be nonempty"
        );
        ensure!(
            installed.is_subset(&known),
            "installation subset contains an unknown operation"
        );
        ensure!(
            installed.len() < known.len(),
            "installation subset must be a strict subset"
        );

        for name in known.difference(installed) {
            initial.operations = initial
                .operations
                .remove(&EntryPointBuf(name.as_bytes().to_vec()));
        }
        Ok(self.with_bootstrap_state(initial, authority, ttl, rng))
    }

    pub(crate) fn with_initial_verifier(
        &self,
        entry: EntryPointBuf,
        old: ContractOperation,
        authority: ContractMaintenanceAuthority,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        let mut initial = self.ready_state()?;
        let planned = initial.operations.get(&entry);
        ensure!(
            planned.is_some() && planned.as_deref() != Some(&old),
            "prior verifier must differ from the planned verifier"
        );
        initial.operations = initial.operations.insert(entry, old);
        Ok(self.with_bootstrap_state(initial, authority, ttl, rng))
    }

    fn with_bootstrap_state(
        &self,
        mut initial: ContractState<Db>,
        authority: ContractMaintenanceAuthority,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Self {
        initial.maintenance_authority = authority;
        let deployment = ContractDeploy::new(rng, initial);
        let address = hex::encode(deployment.address().0.0);
        let intent = NativeIntent::empty(rng, Timestamp::from_secs(ttl)).add_deploy(deployment);
        Self {
            intent,
            address,
            contract: self.contract.clone(),
        }
    }

    pub(crate) fn with_retained_deployment(
        &self,
        deployment: ContractDeploy<Db>,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        ensure!(ttl > 0, "TTL must be explicit Unix seconds");
        ensure!(
            deployment.initial_state == self.ready_state()?,
            "retained deployment differs from authenticated initialization"
        );
        let address = hex::encode(deployment.address().0.0);
        let intent = NativeIntent::empty(rng, Timestamp::from_secs(ttl)).add_deploy(deployment);
        Ok(Self {
            intent,
            address,
            contract: self.contract.clone(),
        })
    }
}

fn valid_operation_name(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= 128
        && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && !name.as_bytes()[0].is_ascii_digit()
}

fn checked_operation_names(
    expected: &[String],
    operations: Vec<(String, ContractOperation)>,
) -> Result<BTreeMap<String, ContractOperation>> {
    ensure!(
        !expected.is_empty()
            && expected.len() <= crate::artifacts::MAX_ENTRIES
            && operations.len() <= crate::artifacts::MAX_ENTRIES,
        "invalid operation count"
    );
    let mut expected_names = BTreeSet::new();
    for name in expected {
        ensure!(valid_operation_name(name), "invalid entrypoint");
        ensure!(
            expected_names.insert(name.as_str()),
            "duplicate operation name"
        );
    }
    let mut operation_map = BTreeMap::new();
    for (name, operation) in operations {
        ensure!(valid_operation_name(&name), "invalid entrypoint");
        ensure!(
            operation_map.insert(name, operation).is_none(),
            "duplicate operation name"
        );
    }
    let actual_names: BTreeSet<_> = operation_map.keys().map(String::as_str).collect();
    ensure!(
        actual_names == expected_names,
        "operation map does not match the complete operation list"
    );
    Ok(operation_map)
}

fn deployment_with_operations(
    data: onchain_runtime::state::ChargedState<Db>,
    operations: BTreeMap<String, ContractOperation>,
    rng: &mut (impl Rng + CryptoRng),
) -> ContractDeploy<Db> {
    let mut initial = ContractState::<Db> {
        data,
        ..Default::default()
    };
    for (name, operation) in operations {
        initial.operations = initial
            .operations
            .insert(EntryPointBuf(name.into_bytes()), operation);
    }
    ContractDeploy::new(rng, initial)
}

/// Initialize a trusted compiler plan with private callbacks. This prepares the
/// native deployment offline. The host binds its transaction and drives the
/// regular persistence, submission, acceptance and CAS lifecycle afterwards.
pub fn prepare_constructor_deployment(
    plan: &Plan,
    arguments: &BTreeMap<String, Json>,
    expected_operations: &[String],
    operations: Vec<(String, CircuitVerifier)>,
    host: crate::constructor::ConstructorHost<'_>,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<(ContractDeploy<Db>, crate::host::Runtime)> {
    let operations = operations
        .into_iter()
        .map(|(name, key)| (name, key.operation()));
    let operations = checked_operation_names(expected_operations, operations.collect())?;
    ensure!(
        operations.contains_key(&plan.entrypoint),
        "selected operation missing from contract"
    );
    let (data, session) = crate::constructor::initialize(plan, arguments, Some(host))?;
    let deployment = deployment_with_operations(data, operations, rng);
    let runtime = session
        .ok_or_else(|| anyhow!("missing constructor session"))?
        .finish_constructor(hex::encode(deployment.address().0.0))?;
    Ok((deployment, runtime))
}

/// Retain one deployment with all validated operation bindings for the source contract.
pub(crate) fn prepare_operation_map_deployment_target(
    plan: &Plan,
    contract: &str,
    arguments: &BTreeMap<String, Json>,
    expected_operations: &[String],
    operations: Vec<(String, ContractOperation)>,
    ttl: u64,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<PreparedOperationMapDeployment> {
    ensure!(ttl > 0, "TTL must be explicit Unix seconds");
    ensure!(
        !contract.is_empty() && contract.len() <= 4096,
        "invalid contract name"
    );
    ensure!(valid_operation_name(&plan.entrypoint), "invalid entrypoint");
    let operations = checked_operation_names(expected_operations, operations)?;
    ensure!(
        operations.contains_key(&plan.entrypoint),
        "selected operation missing from contract"
    );

    let data = crate::constructor::deployment_state(plan, arguments)?;
    let deployment = deployment_with_operations(data, operations, rng);
    let address = hex::encode(deployment.address().0.0);
    let intent = NativeIntent::empty(rng, Timestamp::from_secs(ttl)).add_deploy(deployment);
    Ok(PreparedOperationMapDeployment {
        intent,
        address,
        contract: contract.to_owned(),
    })
}

fn contract_initial_state(
    plan: &Plan,
    arguments: &BTreeMap<String, Json>,
    operation: &ContractOperation,
) -> Result<(ContractState<Db>, EntryPointBuf)> {
    ensure!(
        !plan.entrypoint.is_empty()
            && plan.entrypoint.len() <= 128
            && plan
                .entrypoint
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            && !plan.entrypoint.as_bytes()[0].is_ascii_digit(),
        "invalid entrypoint"
    );
    let entry = EntryPointBuf(plan.entrypoint.as_bytes().to_vec());
    let mut initial = ContractState::<Db>::default();
    initial.data = crate::constructor::deployment_state(plan, arguments)?;
    initial.operations = initial.operations.insert(entry.clone(), operation.clone());
    Ok((initial, entry))
}

pub(crate) fn prepare_deployment_target(
    plan: &Plan,
    arguments: &BTreeMap<String, Json>,
    verifier: &CircuitVerifier,
    ttl: u64,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<PreparedDeployment> {
    ensure!(ttl > 0, "TTL must be explicit Unix seconds");
    let operation = verifier.operation();
    let (initial, _) = contract_initial_state(plan, arguments, &operation)?;
    let deployment = ContractDeploy::new(rng, initial);
    let address = hex::encode(deployment.address().0.0);
    let intent = NativeIntent::empty(rng, Timestamp::from_secs(ttl)).add_deploy(deployment);
    Ok(PreparedDeployment {
        intent,
        address,
        entrypoint: plan.entrypoint.clone(),
    })
}

fn build(
    plan: &Plan,
    config: &Config,
    parameters: &LedgerParameters,
    operation: ContractOperation,
    circuit: &CheckedCircuit,
    ttl: u64,
) -> Result<Built> {
    build_with_rng(
        plan, config, parameters, operation, circuit, ttl, None, &mut OsRng,
    )
}
#[expect(
    clippy::too_many_arguments,
    reason = "Keep the call inputs aligned with the deployment and ready-state preparation paths"
)]
fn build_with_rng(
    plan: &Plan,
    config: &Config,
    parameters: &LedgerParameters,
    operation: ContractOperation,
    circuit: &CheckedCircuit,
    ttl: u64,
    block: Option<&BlockContext>,
    mut rng: &mut (impl Rng + CryptoRng),
) -> Result<Built> {
    ensure!(ttl > 0, "TTL must be explicit Unix seconds");
    let (initial, entry) = contract_initial_state(plan, &config.state, &operation)?;
    let deployment = ContractDeploy::new(&mut rng, initial.clone());
    build_for_deployment(
        plan,
        config,
        parameters,
        operation,
        circuit,
        ttl,
        initial,
        entry,
        deployment,
        None,
        block,
        Caller::Absent,
        None,
        &mut rng,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "Keep the call inputs aligned with the deployment and ready-state preparation paths"
)]
fn build_for_deployment(
    plan: &Plan,
    config: &Config,
    parameters: &LedgerParameters,
    operation: ContractOperation,
    circuit: &CheckedCircuit,
    ttl: u64,
    initial: ContractState<Db>,
    entry: EntryPointBuf,
    deployment: ContractDeploy<Db>,
    retained_intent: Option<&NativeIntent>,
    block: Option<&BlockContext>,
    caller: Caller<'_>,
    communication_commitment_rand: Option<Fr>,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<Built> {
    ensure!(ttl > 0, "TTL must be explicit Unix seconds");
    let user_offer = caller.offer();
    let address = deployment.address();
    let mut context = QueryContext::new(initial.data.clone(), address);
    context.call_context.balance = initial.balance.clone();
    context.call_context.caller = caller.address();
    // prepare's zero-randomness preimage is diagnostic only. Reuse only its
    // evaluated program and private fields, then repartition for this commitment.
    if let Some(block) = block {
        context.call_context.tblock = block.tblock;
        context.call_context.tblock_err = block.tblock_err;
        context.call_context.parent_block_hash = block.parent_block_hash;
        context.call_context.last_block_time = block.last_block_time;
    }
    let initial_context = context.clone();
    let evaluated = finish_preparation(
        PreparationCursor::from_context(
            plan,
            &config.inputs,
            context.clone(),
            parameters,
            block.is_some(),
        )?
        .paid_by(user_offer.clone()),
    )?;
    let call_input = evaluated.call_input()?;
    let call_output = evaluated.call_output()?;
    let randomness = match communication_commitment_rand {
        Some(randomness) if randomness != Fr::from(0u64) => randomness,
        Some(_) => return Err(anyhow!("native call commitment randomness must be nonzero")),
        None => nonzero_random(rng)?,
    };
    let commitment = onchain_runtime::communication_commitment(
        call_input.clone(),
        call_output.clone(),
        randomness,
    );
    let mut partitions = split_calls(
        &[PreTranscript {
            context: context.clone(),
            program: evaluated.program.clone(),
            comm_comm: Some(commitment),
        }],
        user_offer.as_ref(),
        parameters,
    )
    .context("native transaction partition failed")?;
    ensure!(partitions.len() == 1, "expected one call partition");
    let (mut guaranteed, fallible) = partitions.pop().unwrap();
    let mut after = context;
    let cost = &parameters.cost_model.runtime_cost_model;
    if evaluated.program.is_empty() {
        ensure!(
            guaranteed.is_none() && fallible.is_none(),
            "empty source program unexpectedly produced a native transcript"
        );
        // Ledger sequencing requires a transcript, including pure and all-inactive calls.
        guaranteed = Some(empty_transcript(&after, cost)?);
    }
    for transcript in guaranteed.iter().chain(fallible.iter()) {
        after = after
            .run_transcript(transcript, cost)
            .map_err(|_| anyhow!("native transaction transcript rejected"))?
            .context;
        ensure!(
            after.effects == transcript.effects,
            "native transaction transcript effects mismatch"
        );
        // The ledger credits inputs before debiting outputs for each transcript.
        let balance = &mut after.call_context.balance;
        for (token, amount) in transcript.effects.unshielded_inputs.clone() {
            let current = balance.get(&token).map(|value| *value).unwrap_or(0);
            *balance = balance.insert(
                token,
                current
                    .checked_add(amount)
                    .context("contract balance overflow")?,
            );
        }
        for (token, amount) in transcript.effects.unshielded_outputs.clone() {
            let current = balance.get(&token).map(|value| *value).unwrap_or(0);
            *balance = balance.insert(
                token,
                current
                    .checked_sub(amount)
                    .context("insufficient contract balance")?,
            );
        }
        after.effects = Default::default();
    }
    let guaranteed_count = guaranteed.as_ref().map_or(0, |t| t.program.len());
    let fallible_count = fallible.as_ref().map_or(0, |t| t.program.len());
    let prototype = ContractCallPrototype {
        address,
        entry_point: entry.clone(),
        op: operation,
        guaranteed_public_transcript: guaranteed,
        fallible_public_transcript: fallible,
        private_transcript_outputs: evaluated
            .preimage
            .private_transcript
            .iter()
            .copied()
            .map(field_value)
            .collect(),
        input: call_input,
        output: call_output,
        communication_commitment_rand: randomness,
        key_location: KeyLocation(Cow::Owned(plan.entrypoint.clone())),
        inner_proofs: evaluated.preimage.inner_proofs.clone(),
    };
    let ttl = Timestamp::from_secs(ttl);
    let deploy = match retained_intent {
        Some(intent) => intent.clone(),
        None => NativeIntent::empty(rng, ttl).add_deploy(deployment),
    };
    let call = NativeIntent::empty(rng, ttl).add_call::<ProofPreimage>(prototype);
    let checked = real_preimage(&call)?
        .check(circuit.as_ir())
        .map_err(|_| anyhow!("constructor preimage rejected by official checker"))?;
    ensure!(
        checked.iter().filter(|activity| activity.is_none()).count() == evaluated.program.len(),
        "constructor activity metadata mismatch"
    );
    ensure!(
        real_preimage(&call)?.communications_commitment == Some((commitment, randomness)),
        "constructor communication commitment mismatch"
    );
    let mut predicted = initial.clone();
    predicted.data = after.state;
    predicted.balance = after.call_context.balance;
    let operation_count = evaluated.program.len();
    Ok(Built {
        initial,
        predicted,
        execution: evaluated,
        initial_context,
        entry_point: entry,
        communication_commitment_rand: randomness,
        deploy,
        call,
        address: hex::encode(address.0.0),
        operations: operation_count,
        guaranteed: guaranteed_count,
        fallible: fallible_count,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "Keep the call inputs aligned with the deployment and ready-state preparation paths"
)]
pub(crate) fn prepare_call_for_target(
    plan: &Plan,
    config: &Config,
    parameters: &LedgerParameters,
    verifier: VerifierKey,
    circuit: &CheckedCircuit,
    ttl: u64,
    target: &PreparedDeployment,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<NativeIntent> {
    ensure!(
        target.entrypoint == plan.entrypoint,
        "native target entrypoint mismatch"
    );
    let Some(ContractAction::Deploy(deployment)) = target.intent.actions.iter_deref().next() else {
        return Err(anyhow!("native target deployment missing"));
    };
    ensure!(
        hex::encode(deployment.address().0.0) == target.address,
        "native target address mismatch"
    );
    let operation = ContractOperation::new(Some(verifier), None);
    let initial = deployment.initial_state.clone();
    let entry = EntryPointBuf(plan.entrypoint.as_bytes().to_vec());
    let built = build_for_deployment(
        plan,
        config,
        parameters,
        operation,
        circuit,
        ttl,
        initial,
        entry,
        (**deployment).clone(),
        Some(&target.intent),
        None,
        Caller::Absent,
        None,
        rng,
    )?;
    Ok(built.call)
}

/// Prepare a call against current public state while retaining the original deployment address.
#[cfg(test)]
#[expect(
    clippy::too_many_arguments,
    reason = "Keep the call inputs aligned with the deployment and ready-state preparation paths"
)]
pub(crate) fn prepare_call_for_current_state(
    plan: &Plan,
    contract: &str,
    selected_operation: &str,
    config: &Config,
    parameters: &LedgerParameters,
    operation: ContractOperation,
    circuit: &CheckedCircuit,
    ttl: u64,
    target: &PreparedOperationMapDeployment,
    current: &ContractState<Db>,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<(NativeIntent, ContractState<Db>)> {
    let ready = target.ready_state()?;
    let (intent, predicted, _) = prepare_call_for_ready_state(
        plan,
        contract,
        selected_operation,
        config,
        parameters,
        operation,
        circuit,
        ttl,
        target,
        &ready,
        current,
        None,
        None,
        rng,
    )?;
    Ok((intent, predicted))
}

/// Prepare a call against the authenticated ready state while retaining the
/// original partial deployment address and nonce.
#[expect(
    clippy::too_many_arguments,
    reason = "Keep the call inputs aligned with the deployment and ready-state preparation paths"
)]
pub(crate) fn prepare_call_for_ready_state(
    plan: &Plan,
    contract: &str,
    selected_operation: &str,
    config: &Config,
    parameters: &LedgerParameters,
    operation: ContractOperation,
    circuit: &CheckedCircuit,
    ttl: u64,
    target: &PreparedOperationMapDeployment,
    ready: &ContractState<Db>,
    current: &ContractState<Db>,
    block: Option<&BlockContext>,
    unshielded_scope: Option<&SnapshotUnshieldedSpendScope<'_>>,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<(NativeIntent, ContractState<Db>, Execution)> {
    let built = build_ready_state_call(
        plan,
        contract,
        selected_operation,
        config,
        parameters,
        operation,
        circuit,
        ttl,
        target,
        ready,
        current,
        block,
        unshielded_scope.map_or(Caller::Absent, Caller::User),
        None,
        rng,
    )?;
    Ok((built.call, built.predicted, built.execution))
}

#[cfg(feature = "localnet")]
#[expect(
    clippy::too_many_arguments,
    reason = "Keep the call inputs aligned with the deployment and ready-state preparation paths"
)]
pub(crate) fn prepare_checked_call_for_ready_state(
    plan: &Plan,
    contract: &str,
    selected_operation: &str,
    config: &Config,
    parameters: &LedgerParameters,
    operation: ContractOperation,
    circuit: &CheckedCircuit,
    ttl: u64,
    target: &PreparedOperationMapDeployment,
    ready: &ContractState<Db>,
    current: &ContractState<Db>,
    caller: Option<ContractAddress>,
    communication_commitment_rand: Option<Fr>,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<CheckedCurrentStateCall> {
    let built = build_ready_state_call(
        plan,
        contract,
        selected_operation,
        config,
        parameters,
        operation,
        circuit,
        ttl,
        target,
        ready,
        current,
        None,
        caller.map_or(Caller::Absent, Caller::Contract),
        communication_commitment_rand,
        rng,
    )?;
    Ok(CheckedCurrentStateCall {
        execution: built.execution,
        initial_context: built.initial_context,
        entry_point: built.entry_point,
        communication_commitment_rand: built.communication_commitment_rand,
        predicted: built.predicted,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "Keep the call inputs aligned with the deployment and ready-state preparation paths"
)]
fn build_ready_state_call(
    plan: &Plan,
    contract: &str,
    selected_operation: &str,
    config: &Config,
    parameters: &LedgerParameters,
    operation: ContractOperation,
    circuit: &CheckedCircuit,
    ttl: u64,
    target: &PreparedOperationMapDeployment,
    ready: &ContractState<Db>,
    current: &ContractState<Db>,
    block: Option<&BlockContext>,
    caller: Caller<'_>,
    communication_commitment_rand: Option<Fr>,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<Built> {
    ensure!(
        target.contract == contract,
        "native target contract mismatch"
    );
    ensure!(
        selected_operation == plan.entrypoint && valid_operation_name(selected_operation),
        "selected operation does not match plan"
    );
    ensure!(
        target.intent().actions.len() == 1,
        "native target deployment missing"
    );
    let Some(ContractAction::Deploy(deployment)) = target.intent().actions.iter_deref().next()
    else {
        return Err(anyhow!("native target deployment missing"));
    };
    ensure!(
        hex::encode(deployment.address().0.0) == target.address(),
        "native target address mismatch"
    );
    ensure!(
        current.operations == ready.operations
            && current.maintenance_authority.committee == ready.maintenance_authority.committee
            && current.maintenance_authority.threshold == ready.maintenance_authority.threshold,
        "current contract operation revision or authority differs from ready state"
    );
    let entry = EntryPointBuf(selected_operation.as_bytes().to_vec());
    ensure!(
        ready.operations.get(&entry).as_deref() == Some(&operation)
            && current.operations.get(&entry).as_deref() == Some(&operation),
        "selected operation verifier differs from ready state"
    );

    let built = build_for_deployment(
        plan,
        config,
        parameters,
        operation,
        circuit,
        ttl,
        current.clone(),
        entry,
        (**deployment).clone(),
        Some(target.intent()),
        block,
        caller,
        communication_commitment_rand,
        rng,
    )?;
    ensure!(
        built.address == target.address(),
        "native target address mismatch"
    );
    Ok(built)
}

/// In-memory constructor used by the native proof API after authenticating public material.
#[expect(
    clippy::too_many_arguments,
    reason = "Keep the call inputs aligned with the deployment and ready-state preparation paths"
)]
pub(crate) fn prepare_call(
    plan: &Plan,
    config: &Config,
    parameters: &LedgerParameters,
    verifier: &CircuitVerifier,
    circuit: &CheckedCircuit,
    ttl: u64,
    block: Option<&BlockContext>,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<(NativeIntent, NativeIntent)> {
    let built = build_with_rng(
        plan,
        config,
        parameters,
        verifier.operation(),
        circuit,
        ttl,
        block,
        rng,
    )?;
    Ok((built.deploy, built.call))
}

struct OutputDirectory {
    path: PathBuf,
    keep: bool,
}
impl OutputDirectory {
    fn new(path: &Path) -> Result<Self> {
        #[cfg_attr(not(unix), allow(unused_mut, reason = "only Unix sets a mode"))]
        let mut options = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            options.mode(0o700);
        }
        options
            .create(path)
            .context("output directory must be new")?;
        Ok(Self {
            path: path.to_owned(),
            keep: false,
        })
    }
    fn directory(&self, name: &str) -> Result<()> {
        #[cfg_attr(not(unix), allow(unused_mut, reason = "only Unix sets a mode"))]
        let mut options = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            options.mode(0o700);
        }
        options.create(self.path.join(name))?;
        Ok(())
    }
    fn write(&self, name: &str, value: &[u8]) -> Result<()> {
        let mut options = fs::OpenOptions::new();
        options.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o600);
        }
        let mut file = options.open(self.path.join(name))?;
        file.write_all(value)?;
        file.sync_all()?;
        Ok(())
    }
}
impl Drop for OutputDirectory {
    fn drop(&mut self) {
        if !self.keep {
            let _ = fs::remove_dir_all(&self.path);
        }
    }
}

/// Validate and assemble before creating the private output directory. Never overwrites.
/// Output intents contain witness material and require private storage.
pub fn assemble(
    inputs: Inputs<'_>,
    parameters: &impl ParamsProverProvider,
    output: &Path,
) -> Result<Json> {
    assemble_with_keys(inputs, output, |entry, circuit| {
        CircuitKeys::derive(entry, circuit, parameters)
    })
}

fn assemble_with_keys(
    inputs: Inputs<'_>,
    output: &Path,
    make_keys: impl FnOnce(&str, &CheckedCircuit) -> Result<CircuitKeys>,
) -> Result<Json> {
    ensure!(
        inputs.metadata.len() <= 4_194_304
            && inputs.plan.len() <= 1_048_576
            && inputs.config.len() <= 1_048_576
            && inputs.circuit.len() <= 4_194_304
            && inputs.chain_parameters.len() <= 1_048_576,
        "assembly input limit exceeded"
    );
    ensure!(!output.exists(), "output directory already exists");
    let (plan, circuit) =
        crate::compiler_record::load_files(inputs.metadata, inputs.plan, inputs.circuit)?;
    ensure!(
        crate::profile::validate_plan(plan.target.as_deref(), plan.target_profile.as_ref()),
        "plan target differs from linked native profile"
    );
    let config = crate::parse_private_config(inputs.config)?;
    let parameters = crate::chain_parameters::decode_chain_parameters(inputs.chain_parameters)?;
    ensure!(
        circuit.do_communications_commitment,
        "circuit must bind communication commitment"
    );
    let keys = make_keys(&plan.entrypoint, &circuit)?;
    let operation = keys.verifier_key.operation();
    let operation_bytes = bytes(&operation)?;
    let built = build(
        &plan,
        &config,
        &parameters,
        operation,
        &circuit,
        inputs.ttl_unix,
    )?;
    let (deploy, deploy_bytes) = roundtrip(&built.deploy)?;
    let (call, call_bytes) = roundtrip(&built.call)?;
    let (initial, initial_bytes) = roundtrip(&built.initial)?;
    let (_, predicted_bytes) = roundtrip(&built.predicted)?;
    ensure!(
        real_preimage(&call)?
            .check(circuit.as_ir())
            .map_err(|_| anyhow!("serialized constructor preimage rejected"))?
            .len()
            == built.operations,
        "serialized activity metadata mismatch"
    );
    ensure!(
        deploy.ttl.to_secs() == inputs.ttl_unix && call.ttl.to_secs() == inputs.ttl_unix,
        "serialized TTL mismatch"
    );
    let Some(ContractAction::Deploy(deployment)) = deploy.actions.iter_deref().next() else {
        return Err(anyhow!("serialized deployment missing"));
    };
    ensure!(
        bytes(&deployment.initial_state)? == bytes(&initial)?
            && hex::encode(deployment.address().0.0) == built.address,
        "serialized deployment state mismatch"
    );
    let summary = json!({"qualification":"native Rust constructor preimage checked; no proof or ledger acceptance","runtime":"native Rust","nodeInvoked":false,"address":built.address,"entrypoint":plan.entrypoint,"k":circuit.k(),"operationBytes":operation_bytes.len(),"operations":built.operations,"guaranteedOps":built.guaranteed,"fallibleOps":built.fallible,"ttlUnix":inputs.ttl_unix,"sourcePlanSha256":digest(inputs.plan),"nativeCircuitSha256":digest(inputs.circuit),"ledgerParametersSha256":digest(inputs.chain_parameters),"initialStateSha256":digest(&initial_bytes),"predictedStateSha256":digest(&predicted_bytes),"ledgerRevision":LEDGER_REVISION,"zkirRevision":ZKIR_REVISION,"zkirRelease":crate::profile::RELEASE,"runtimeProfile":crate::profile::ABI,"officialConstructorPreimageChecked":true,"nativeSerializationRoundtrip":true,"freshCryptographicRandomness":true,"keysMadeFromCircuit":true,"cryptographicProofGenerated":false,"transactionSubmitted":false});
    let mut directory = OutputDirectory::new(output)?;
    directory.directory("keys")?;
    directory.directory("zkir")?;
    for (name, value) in [
        (format!("keys/{}.prover", plan.entrypoint), keys.prover),
        (format!("keys/{}.verifier", plan.entrypoint), keys.verifier),
        (
            format!("zkir/{}.zkir", plan.entrypoint),
            inputs.circuit.to_vec(),
        ),
        (
            format!("zkir/{}.bzkir", plan.entrypoint),
            bytes(circuit.as_ir())?,
        ),
        ("initial-state.bin".into(), initial_bytes),
        ("predicted-state.bin".into(), predicted_bytes),
        ("deploy-intent.bin".into(), deploy_bytes),
        ("call-intent.bin".into(), call_bytes),
        (
            "constructor-preimage.bin".into(),
            bytes(real_preimage(&call)?)?,
        ),
        ("noctium.json".into(), inputs.metadata.to_vec()),
        ("source-plan.json".into(), inputs.plan.to_vec()),
        ("runtime-config.json".into(), inputs.config.to_vec()),
        ("ledger.params".into(), inputs.chain_parameters.to_vec()),
        (
            "native-contract.json".into(),
            serde_json::to_vec_pretty(&summary)?,
        ),
    ] {
        directory.write(&name, &value)?;
    }
    directory.keep = true;
    Ok(summary)
}

/// Check that the files a deployment submits belong to an already checked plan and circuit.
///
/// `read` returns the bytes of a file in an assembled directory. The keys, the binary circuit
/// and both intents reach the ledger or the prover. The plan and circuit text do not.
pub fn check_submitted_files(
    plan: &Plan,
    circuit: &CheckedCircuit,
    arguments: &BTreeMap<String, Json>,
    address: &str,
    parameters: &impl ParamsProverProvider,
    read: impl Fn(&str) -> Result<Vec<u8>>,
) -> Result<()> {
    let entrypoint = &plan.entrypoint;
    ensure!(
        read(&format!("zkir/{entrypoint}.bzkir"))? == bytes(circuit.as_ir())?,
        "binary circuit differs from the checked circuit"
    );
    let keys = CircuitKeys::derive(entrypoint, circuit, parameters)?;
    keys.check(
        &read(&format!("keys/{entrypoint}.prover"))?,
        &read(&format!("keys/{entrypoint}.verifier"))?,
    )?;

    let operation = keys.verifier_key.operation();
    let (expected, _) = contract_initial_state(plan, arguments, &operation)?;
    let deploy: NativeIntent =
        decode(&read("deploy-intent.bin")?).context("invalid deployment intent")?;
    let mut actions = deploy.actions.iter_deref();
    let (Some(ContractAction::Deploy(deployment)), None) = (actions.next(), actions.next()) else {
        return Err(anyhow!(
            "deployment intent must hold exactly one deployment"
        ));
    };
    ensure!(
        bytes(&deployment.initial_state)? == bytes(&expected)?,
        "deployment intent holds another initial state or verifier key than the checked circuit"
    );
    ensure!(
        hex::encode(deployment.address().0.0) == address,
        "deployment intent has another contract address"
    );

    let call: NativeIntent = decode(&read("call-intent.bin")?).context("invalid call intent")?;
    let preimage = real_preimage(&call)?;
    preimage
        .check(circuit.as_ir())
        .map_err(|_| anyhow!("call intent does not satisfy the checked circuit"))?;
    let Some(ContractAction::Call(call)) = call.actions.iter_deref().next() else {
        return Err(anyhow!("call intent must hold exactly one call"));
    };
    ensure!(
        hex::encode(call.address.0.0) == address && call.entry_point.0 == entrypoint.as_bytes(),
        "call intent names another contract or entrypoint"
    );
    Ok(())
}

/// Assemble exclusively from retained, verified public payloads and separate private inputs.
/// Callers authenticate the bundle with an external trusted manifest digest at verification.
/// The bundle's own keys must be the ones that its circuit yields.
pub fn assemble_verified(
    bundle: &VerifiedBundle,
    private_config: &[u8],
    chain_parameters: &[u8],
    ttl_unix: u64,
    parameters: &impl ParamsProverProvider,
    output: &Path,
) -> Result<Json> {
    assemble_with_keys(
        Inputs {
            metadata: bundle.file(Role::Metadata)?,
            plan: bundle.file(Role::Plan)?,
            circuit: bundle.file(Role::Circuit)?,
            chain_parameters,
            config: private_config,
            ttl_unix,
        },
        output,
        |_, _| Ok(bundle.derive_checked_keys(parameters)?),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::refusal::refused;
    struct ConstantRng(u8, usize);
    impl rand::RngCore for ConstantRng {
        fn next_u32(&mut self) -> u32 {
            u32::from_le_bytes([self.0; 4])
        }
        fn next_u64(&mut self) -> u64 {
            u64::from_le_bytes([self.0; 8])
        }
        fn fill_bytes(&mut self, bytes: &mut [u8]) {
            self.1 += 1;
            assert!(self.1 <= 128, "entropy sampling did not stop");
            bytes.fill(self.0);
        }
        fn try_fill_bytes(&mut self, bytes: &mut [u8]) -> std::result::Result<(), rand::Error> {
            self.fill_bytes(bytes);
            Ok(())
        }
    }
    impl CryptoRng for ConstantRng {}

    #[test]
    fn constructor_bounds_zero_and_noncanonical_host_entropy() {
        let (plan, config, circuit) = sample();
        for byte in [0, 255] {
            let mut rng = ConstantRng(byte, 0);
            let error = build_with_rng(
                &plan,
                &config,
                &ledger::structure::INITIAL_PARAMETERS,
                ContractOperation::new(None, None),
                &circuit,
                2_000_000_000,
                None,
                &mut rng,
            )
            .err()
            .unwrap();
            assert_eq!(error.to_string(), "host entropy rejected");
            assert_eq!(rng.1, 128);
        }
        let mut rng = ConstantRng(1, 0);
        assert_eq!(
            nonzero_random(&mut rng).unwrap(),
            Fr::from_le_bytes(&[1; 32]).unwrap()
        );
        assert_eq!(rng.1, 1);
    }
    fn selected_fixture_json() -> Json {
        let mut value: Json =
            serde_json::from_str(include_str!("../tests/fixtures/unsigned/plan.json")).unwrap();
        {
            value["target"] = json!(crate::profile::NAME);
            value["targetProfile"] = crate::profile::target_json();
        }
        value
    }
    fn selected_fixture_plan() -> Plan {
        serde_json::from_value(selected_fixture_json()).unwrap()
    }
    fn fixture_circuit() -> Vec<u8> {
        let mut circuit: Json =
            serde_json::from_slice(include_bytes!("../tests/fixtures/unsigned/circuit.zkir"))
                .unwrap();
        circuit["version"] = crate::profile::zkir_version();
        circuit.to_string().into_bytes()
    }
    fn sample() -> (Plan, Config, CheckedCircuit) {
        (
            selected_fixture_plan(),
            serde_json::from_value(
                json!({"inputs":{"left":"255","right":"255","expected":"510"},"state":{}}),
            )
            .unwrap(),
            crate::load_circuit(fixture_circuit().as_slice()).unwrap(),
        )
    }
    fn prepared_composition_offer_case() -> (Execution, CheckedCircuit, QueryContext<Db>) {
        let (plan, config, circuit) = sample();
        let initial_context = QueryContext::new(
            crate::constructor::deployment_state(&plan, &config.state).unwrap(),
            coin_structure::contract::ContractAddress::default(),
        );
        let execution = crate::prepare_with_context(
            &plan,
            &config.inputs,
            initial_context.clone(),
            &ledger::structure::INITIAL_PARAMETERS,
        )
        .unwrap();
        (execution, circuit, initial_context)
    }
    fn operation_entries(names: &[&str]) -> Vec<(String, ContractOperation)> {
        names
            .iter()
            .map(|name| (name.to_string(), ContractOperation::new(None, None)))
            .collect()
    }

    #[test]
    fn direct_composition_offer_keeps_321_behavior() {
        let (execution, circuit, initial_context) = prepared_composition_offer_case();
        let checked = CheckedNativeCall {
            execution: &execution,
            circuit: &circuit,
            initial_context,
            entry_point: EntryPointBuf(b"apply".to_vec()),
            communication_commitment_rand: Fr::from(42u64),
        };
        assert!(
            checked
                .composition_offer(&ledger::structure::INITIAL_PARAMETERS)
                .is_ok()
        );
    }
    #[test]
    fn constructor_uses_fresh_randomness_and_roundtrips_real_preimage() {
        let (plan, config, circuit) = sample();
        let parameters = &ledger::structure::INITIAL_PARAMETERS;
        // A key-free operation tests constructor/checker semantics only. CLI integration
        // separately validates real tagged prover and verifier keys before building.
        let first = build(
            &plan,
            &config,
            parameters,
            ContractOperation::new(None, None),
            &circuit,
            2_000_000_000,
        )
        .unwrap();
        let second = build(
            &plan,
            &config,
            parameters,
            ContractOperation::new(None, None),
            &circuit,
            2_000_000_000,
        )
        .unwrap();
        assert_ne!(first.address, second.address);
        let first_proof = real_preimage(&first.call).unwrap();
        let second_proof = real_preimage(&second.call).unwrap();
        assert_ne!(
            first_proof.communications_commitment,
            second_proof.communications_commitment
        );
        assert_ne!(
            first_proof.communications_commitment.unwrap().1,
            Fr::from(0u64)
        );
        let (decoded, _) = roundtrip(&first.call).unwrap();
        assert_eq!(
            real_preimage(&decoded)
                .unwrap()
                .check(circuit.as_ir())
                .unwrap()
                .len(),
            8
        );
        let (decoded, _) = roundtrip(&first.deploy).unwrap();
        assert_eq!(decoded.ttl.to_secs(), 2_000_000_000);
    }
    // The recorded claim plan and circuit are pinned to the 3.2.1 target.
    #[test]
    fn pure_call_retains_the_transcript_required_by_ledger_sequencing() {
        let plan: Plan = serde_json::from_slice(include_bytes!(
            "../tests/fixtures/curve-witness/321/CurveWitness.claim.impact.json"
        ))
        .unwrap();
        let circuit = crate::load_circuit(
            include_bytes!("../tests/fixtures/curve-witness/321/CurveWitness.claim.zkir")
                .as_slice(),
        )
        .unwrap();
        let config: Config = serde_json::from_value(json!({
            "state": {},
            "inputs": {
                "scalar": {"kind": "jubjubScalar", "value": "0"},
                "expectedScalar": {"kind": "jubjubScalar", "value": "0"},
                "$helper5": {"kind": "jubjubScalar", "value": "0"},
                "point": {"kind": "jubjubPoint", "x": "0", "y": "1"},
                "expectedPoint": {"kind": "jubjubPoint", "x": "0", "y": "1"},
                "$helper8": {"kind": "jubjubPoint", "x": "0", "y": "1"}
            }
        }))
        .unwrap();
        let built = build(
            &plan,
            &config,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractOperation::new(None, None),
            &circuit,
            2_000_000_000,
        )
        .unwrap();
        let Some(ContractAction::Call(call)) = built.call.actions.iter_deref().next() else {
            panic!("expected a call");
        };
        assert!(
            call.guaranteed_transcript
                .as_ref()
                .unwrap()
                .program
                .is_empty()
        );
        assert!(call.fallible_transcript.is_none());
        assert!(
            real_preimage(&built.call)
                .unwrap()
                .check(circuit.as_ir())
                .unwrap()
                .is_empty()
        );
    }
    #[test]
    fn wrong_inputs_reject_the_real_constructor_preimage() {
        let (plan, mut config, circuit) = sample();
        let assemble = |config: &Config| {
            build(
                &plan,
                config,
                &ledger::structure::INITIAL_PARAMETERS,
                ContractOperation::new(None, None),
                &circuit,
                2_000_000_000,
            )
        };
        assemble(&config).unwrap();
        config.inputs.insert("expected".into(), json!("509"));
        refused(
            assemble(&config),
            "constructor preimage rejected by official checker",
        );
    }
    #[test]
    fn private_output_rollback_and_no_overwrite() {
        let path =
            std::env::temp_dir().join(format!("noctium-assembly-test-{}", OsRng.r#gen::<u64>()));
        {
            let directory = OutputDirectory::new(&path).unwrap();
            directory.write("private.bin", b"synthetic").unwrap();
            refused(
                OutputDirectory::new(&path),
                "output directory must be new: File exists",
            );
            refused(
                directory.write("private.bin", b"replacement"),
                "File exists",
            );
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                assert_eq!(
                    fs::metadata(&path).unwrap().permissions().mode() & 0o777,
                    0o700
                );
                assert_eq!(
                    fs::metadata(path.join("private.bin"))
                        .unwrap()
                        .permissions()
                        .mode()
                        & 0o777,
                    0o600
                );
            }
        }
        assert!(!path.exists());
    }
    #[test]
    fn invalid_assembly_leaves_destination_absent() {
        let path =
            std::env::temp_dir().join(format!("noctium-assembly-invalid-{}", OsRng.r#gen::<u64>()));
        crate::refusal::refused(
            assemble(
                Inputs {
                    metadata: b"{}",
                    plan: b"{}",
                    circuit: b"{}",
                    chain_parameters: b"",
                    config: b"{}",
                    ttl_unix: 2_000_000_000,
                },
                &NoParameters,
                &path,
            ),
            "source plan lacks contractName",
        );
        assert!(!path.exists());
    }
    use transient_crypto::proofs::ParamsProver;
    struct NoParameters;
    impl ParamsProverProvider for NoParameters {
        async fn get_params(&self, _: u8) -> std::io::Result<ParamsProver> {
            Err(std::io::Error::other("no parameters"))
        }
    }

    /// The metadata a compiler would write for these files.
    fn recorded(plan: &[u8], circuit: &[u8]) -> Vec<u8> {
        let digest = crate::artifacts::digest;
        let entry = json!({"name": "apply", "nativePlanSha256": digest(plan),
            "nativeCircuitSha256": digest(circuit)});
        let contract = json!({"name": "BoundedScalars", "entrypoints": [entry]});
        json!({"schemaVersion": crate::compiler_record::METADATA_VERSION,
            "stateLayout": crate::state_layout::supported_json(), "contracts": [contract]})
        .to_string()
        .into_bytes()
    }
    #[test]
    fn assembly_refuses_a_circuit_or_plan_that_the_compiler_did_not_record() {
        let path =
            std::env::temp_dir().join(format!("noctium-assembly-record-{}", OsRng.r#gen::<u64>()));
        let plan = serde_json::to_vec(&selected_fixture_json()).unwrap();
        let circuit = fixture_circuit();
        let circuit = circuit.as_slice();
        let mut weaker: Json = serde_json::from_slice(circuit).unwrap();
        let steps = weaker["instructions"].as_array_mut().unwrap();
        let last = steps
            .iter()
            .rposition(|step| step["op"] == "assert")
            .unwrap();
        steps.remove(last);
        let mut other = selected_fixture_json();
        other["operations"].as_array_mut().unwrap().pop();
        let metadata = recorded(&plan, circuit);
        let refusal = |metadata: &[u8], plan: &[u8], circuit: &[u8]| {
            let inputs = Inputs {
                metadata,
                plan,
                circuit,
                chain_parameters: b"",
                config: b"{}",
                ttl_unix: 2_000_000_000,
            };
            let error = assemble(inputs, &NoParameters, &path)
                .unwrap_err()
                .to_string();
            assert!(!path.exists());
            error
        };
        let weaker = weaker.to_string().into_bytes();
        let other = other.to_string().into_bytes();
        for (reason, error) in [
            (
                "circuit differs from the compiler record",
                refusal(&metadata, &plan, &weaker),
            ),
            (
                "plan differs from the compiler record",
                refusal(&metadata, &other, circuit),
            ),
            (
                "unsupported compiler metadata version",
                refusal(b"{}", &plan, circuit),
            ),
            // The recorded files pass, and assembly stops at the next input.
            (
                "invalid private configuration (line 1, column 2)",
                refusal(&metadata, &plan, circuit),
            ),
        ] {
            assert_eq!(error, reason);
        }
    }
    #[test]
    fn malformed_private_config_discards_value_bearing_parser_cause() {
        let path =
            std::env::temp_dir().join(format!("noctium-assembly-privacy-{}", OsRng.r#gen::<u64>()));
        let selected_plan = serde_json::to_vec(&selected_fixture_json()).unwrap();
        let circuit = fixture_circuit();
        let circuit = circuit.as_slice();
        let error = assemble(
            Inputs {
                metadata: &recorded(&selected_plan, circuit),
                plan: &selected_plan,
                circuit,
                chain_parameters: b"",
                config: br#"{"inputs":"SENTINEL_SECRET_PRIVATE_CONFIG","state":{}}"#,
                ttl_unix: 2_000_000_000,
            },
            &NoParameters,
            &path,
        )
        .unwrap_err();
        for rendered in [
            format!("{error}"),
            format!("{error:#}"),
            format!("{error:?}"),
        ] {
            assert!(rendered.contains("invalid private configuration"));
            assert!(!rendered.contains("SENTINEL_SECRET_PRIVATE_CONFIG"));
        }
        assert_eq!(error.chain().count(), 1);
        assert!(!path.exists());
    }

    fn input(variable: &str) -> Result<PathBuf> {
        std::env::var_os(variable)
            .map(PathBuf::from)
            .ok_or_else(|| anyhow!("missing input: set {variable}"))
    }

    #[test]
    #[ignore = "requires fresh ConstructorPreflight artifacts and pinned K9 parameters"]
    fn constructor_deployment_bytes_match_both_targets() -> Result<()> {
        check_constructor_deployments(None)
    }

    #[test]
    #[ignore = "needs ConstructorPreflight output, the K9 parameters and the frames of constructor-frames.mjs"]
    fn constructor_deployment_bytes_match_the_sdk_frames() -> Result<()> {
        let frames = fs::read_to_string(input("NOCTIUM_CONSTRUCTOR_SDK_FRAMES")?)?;
        let output = input("NOCTIUM_CONSTRUCTOR_DEPLOY_ACTIONS")?;
        check_constructor_deployments(Some((&frames, &output)))
    }

    fn check_constructor_deployments(sdk: Option<(&str, &Path)>) -> Result<()> {
        use crate::{artifacts::digest, proof::TrustedParameters};
        use base_crypto::fab::AlignedValue;
        use onchain_runtime::state::{ChargedState, StateValue};
        use storage::arena::Sp;

        let seeds = [0u64, 19, 65535];
        let corpus_path = sdk.and_then(|_| std::env::var_os("NOCTIUM_CONSTRUCTOR_DEPLOY_CORPUS"));
        let mut rows = sdk.map_or("", |(frames, _)| frames).split_inclusive('\n');

        let dir = input("NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR")?;
        let impact = fs::read(dir.join("ConstructorPreflight.inspect.impact.json"))?;
        let circuit = fs::read(dir.join("ConstructorPreflight.inspect.zkir"))?;
        assert_eq!(
            digest(&impact),
            "25afc511782450e97bd0bae1c6f48a656cd4d537408cd210960326409c2f0466"
        );
        assert_eq!(
            digest(&circuit),
            "74ffd144ea778c893ddbd5168957931fd49a319eeb81a1e3350fa5994bc5f522"
        );
        let plan: Plan = serde_json::from_slice(&impact)?;
        let circuit = crate::load_circuit(circuit.as_slice())?;
        let params = TrustedParameters::from_bytes(
            &fs::read(input("NOCTIUM_CONSTRUCTOR_PROOF_SRS")?)?,
            circuit.k(),
            "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
        )?;
        let (_, vk) = futures::executor::block_on(circuit.keygen(&params))?;
        assert_eq!(
            digest(&bytes(&vk)?),
            "6947f823f5085f4b5dd02b705dba3f62a0f1e945820504bab3f4f6bc6395f553"
        );

        // Only test data uses fixed entropy. Compare both production paths
        // against the source layout and a single independently named operation.
        let verifier = CircuitVerifier::for_test(vk);
        let operation = verifier.operation();
        let mut corpus = Sha256::new();
        let mut actions = Vec::new();
        let ttl = 2_000_000_000;
        let mut stream = corpus_path
            .map(fs::File::create_new)
            .transpose()?
            .map(std::io::BufWriter::new);
        for value in 0..=u16::MAX {
            let seed = u64::from(value);
            let sample = seeds.contains(&seed);
            let args = if sdk.is_some() {
                let row = rows
                    .next()
                    .ok_or_else(|| anyhow!("missing SDK constructor frame {seed}"))?;
                ensure!(
                    row == format!("{{\"seedValue\":\"{seed}\"}}\n"),
                    "noncanonical SDK constructor frame {seed}"
                );
                if !sample && stream.is_none() {
                    continue;
                }
                let config = format!(r#"{{"inputs":{{}},"state":{row}}}"#);
                crate::parse_private_config(config.as_bytes())?.state
            } else {
                if !sample {
                    continue;
                }
                BTreeMap::from([("seedValue".into(), json!(seed.to_string()))])
            };
            let single =
                prepare_deployment_target(&plan, &args, &verifier, ttl, &mut ConstantRng(1, 0))?;
            let mapped = prepare_operation_map_deployment_target(
                &plan,
                "ConstructorPreflight",
                &args,
                &["inspect".into()],
                vec![("inspect".into(), operation.clone())],
                ttl,
                &mut ConstantRng(1, 0),
            )?;
            let reference = |amount: u16, keyed: bool, nonce: u8| {
                let cells = [amount.into(), false.into()]
                    .map(|cell: AlignedValue| StateValue::Cell(Sp::new(cell)));
                let mut state = ContractState::<Db> {
                    data: ChargedState::new(StateValue::Array(cells.to_vec().into())),
                    ..Default::default()
                };
                let inspect = if keyed {
                    operation.clone()
                } else {
                    ContractOperation::new(None, None)
                };
                state.operations = state
                    .operations
                    .insert(EntryPointBuf(b"inspect".to_vec()), inspect);
                ContractDeploy::new(&mut ConstantRng(nonce, 0), state)
            };
            let expected = reference(value, true, 1);
            let raw = bytes(&expected)?;
            let address = digest(&raw);
            assert_eq!(single.address, address);
            assert_eq!(mapped.address, address);
            let check_action = |intent: &NativeIntent| -> Result<Vec<u8>> {
                assert_eq!(intent.ttl.to_secs(), ttl);
                let mut entries = intent.actions.iter_deref();
                let Some(ContractAction::Deploy(actual)) = entries.next() else {
                    panic!("missing constructor deployment");
                };
                assert!(entries.next().is_none());
                let actual_bytes = bytes(actual)?;
                assert_eq!(actual_bytes, raw);
                let decoded: ContractDeploy<Db> = decode(&actual_bytes)?;
                assert_eq!(bytes(&decoded)?, actual_bytes);
                assert_eq!(hex::encode(actual.address().0.0), address);
                assert_eq!(decoded.address(), actual.address());
                Ok(actual_bytes)
            };
            let single_bytes = check_action(&single.intent)?;
            assert_eq!(check_action(&mapped.intent)?, single_bytes);
            if let Some(writer) = stream.as_mut() {
                writer.write_all(&value.to_le_bytes())?;
                writer.write_all(&u32::try_from(single_bytes.len())?.to_le_bytes())?;
                writer.write_all(&single_bytes)?;
            }
            if !sample {
                continue;
            }
            actions.push((seed, single_bytes));
            assert_ne!(expected.address(), reference(value ^ 1, true, 1).address());
            assert_ne!(expected.address(), reference(value, false, 1).address());
            assert_ne!(expected.address(), reference(value, true, 2).address());
            corpus.update(expected.address().0.0);
        }
        ensure!(rows.next().is_none(), "extra SDK constructor frame");
        if let Some(mut writer) = stream {
            writer.flush()?;
        }
        assert_eq!(
            hex::encode(corpus.finalize()),
            "d4ec7815aeec61fc0b01a48324073d9015070583df22d543ef614716dd0fc9e9"
        );
        if let Some((_, path)) = sdk {
            let mut directory = OutputDirectory::new(path)?;
            for (seed, action) in actions {
                directory.write(&format!("{seed}.deploy.bin"), &action)?;
            }
            directory.keep = true;
        }
        Ok(())
    }

    #[test]
    fn operation_map_deployment_requires_complete_unique_bounded_valid_names() {
        let (plan, config, _) = sample();
        let names = vec!["apply".to_owned(), "alias".to_owned()];
        let mut rng = ConstantRng(1, 0);
        let target = prepare_operation_map_deployment_target(
            &plan,
            "BoundedScalars",
            &config.state,
            &names,
            operation_entries(&["apply", "alias"]),
            2_000_000_000,
            &mut rng,
        )
        .unwrap();
        let Some(ContractAction::Deploy(deployment)) = target.intent.actions.iter_deref().next()
        else {
            panic!("operation map target should retain one deployment");
        };
        assert_eq!(deployment.initial_state.operations.iter().count(), 2);
        assert!(
            deployment
                .initial_state
                .operations
                .get(&EntryPointBuf(b"apply".to_vec()))
                .is_some()
        );

        for (names, entries, reason) in [
            (
                vec!["apply".to_owned(), "apply".to_owned()],
                operation_entries(&["apply", "apply"]),
                "duplicate operation name",
            ),
            (
                vec!["apply".to_owned(), "alias".to_owned()],
                operation_entries(&["apply", "apply"]),
                "duplicate operation name",
            ),
            (
                vec!["apply".to_owned(), "alias".to_owned()],
                operation_entries(&["apply"]),
                "operation map does not match the complete operation list",
            ),
            (
                vec!["apply".to_owned(), "bad-name".to_owned()],
                operation_entries(&["apply", "bad-name"]),
                "invalid entrypoint",
            ),
            (
                vec!["alias".to_owned()],
                operation_entries(&["alias"]),
                "selected operation missing from contract",
            ),
        ] {
            crate::refusal::refused_in(
                format_args!("{names:?}"),
                prepare_operation_map_deployment_target(
                    &plan,
                    "BoundedScalars",
                    &config.state,
                    &names,
                    entries,
                    2_000_000_000,
                    &mut rng,
                ),
                reason,
            );
        }

        let too_many: Vec<_> = (0..=crate::artifacts::MAX_ENTRIES)
            .map(|index| format!("op{index}"))
            .collect();
        refused(
            prepare_operation_map_deployment_target(
                &plan,
                "BoundedScalars",
                &config.state,
                &too_many,
                too_many
                    .iter()
                    .map(|name| (name.clone(), ContractOperation::new(None, None)))
                    .collect(),
                2_000_000_000,
                &mut rng,
            ),
            "invalid operation count",
        );
    }

    #[test]
    fn current_state_call_keeps_original_deployment_and_uses_current_data() {
        let (mut plan, config, circuit) = sample();
        plan.state.push(crate::StateDecl {
            name: "unused".into(),
            kind: json!({"cell":"UIntRange<511>"}),
            sealed: false,
        });
        let names = vec!["apply".to_owned(), "alias".to_owned()];
        let entries = operation_entries(&["apply", "alias"]);
        let mut rng = ConstantRng(1, 0);
        let target = prepare_operation_map_deployment_target(
            &plan,
            "BoundedScalars",
            &config.state,
            &names,
            entries,
            2_000_000_000,
            &mut rng,
        )
        .unwrap();
        let retained_bytes = bytes(&target.intent).unwrap();
        let Some(ContractAction::Deploy(deployment)) = target.intent.actions.iter_deref().next()
        else {
            panic!("operation map target should retain one deployment");
        };
        let initial_state = deployment.initial_state.clone();
        let original_address = target.address.clone();
        let operation = ContractOperation::new(None, None);

        let mut changed_state = BTreeMap::from([("total".into(), json!("0"))]);
        changed_state.insert("unused".into(), json!("7"));
        let mut current = initial_state.clone();
        current.data = create_state(&plan, &changed_state).unwrap();
        let mut call_rng = ConstantRng(1, 0);
        let (call, predicted) = prepare_call_for_current_state(
            &plan,
            "BoundedScalars",
            "apply",
            &config,
            &ledger::structure::INITIAL_PARAMETERS,
            operation,
            &circuit,
            2_000_000_000,
            &target,
            &current,
            &mut call_rng,
        )
        .unwrap();
        let Some(ContractAction::Call(call_action)) = call.actions.iter_deref().next() else {
            panic!("current state intent should contain one call");
        };
        assert_eq!(hex::encode(call_action.address.0.0), original_address);
        assert_eq!(predicted.operations, current.operations);
        assert_ne!(
            bytes(&predicted.data).unwrap(),
            bytes(&initial_state.data).unwrap()
        );
        assert_eq!(
            crate::native_state::read::read_state_cell(
                &plan,
                &QueryContext::new(predicted.data.clone(), deployment.address()),
                1,
                &[],
                "UIntRange<511>",
                "bytes:2"
            )
            .unwrap(),
            crate::value::input_value("UIntRange<511>", &json!("7")).unwrap()
        );
        assert_eq!(bytes(&target.intent).unwrap(), retained_bytes);
        assert_eq!(target.address, original_address);
    }

    #[test]
    fn current_state_call_rejects_wrong_selection_and_changed_operation_revision() {
        use rand::{Rng, rngs::OsRng};

        let (plan, config, circuit) = sample();
        let mut key_rng = OsRng;
        // Synthetic uninitialized keys test binding equality only, never proof verification.
        let verifier: VerifierKey = key_rng.r#gen();
        let names = vec!["apply".to_owned(), "alias".to_owned()];
        let entries = vec![
            (
                "apply".to_owned(),
                ContractOperation::new(Some(verifier.clone()), None),
            ),
            ("alias".to_owned(), ContractOperation::new(None, None)),
        ];
        let mut rng = ConstantRng(1, 0);
        let target = prepare_operation_map_deployment_target(
            &plan,
            "BoundedScalars",
            &config.state,
            &names,
            entries,
            2_000_000_000,
            &mut rng,
        )
        .unwrap();
        let Some(ContractAction::Deploy(deployment)) = target.intent.actions.iter_deref().next()
        else {
            panic!("operation map target should retain one deployment");
        };
        let current = deployment.initial_state.clone();

        refused(
            prepare_call_for_current_state(
                &plan,
                "BoundedScalars",
                "alias",
                &config,
                &ledger::structure::INITIAL_PARAMETERS,
                ContractOperation::new(Some(verifier.clone()), None),
                &circuit,
                2_000_000_000,
                &target,
                &current,
                &mut rng,
            ),
            "selected operation does not match plan",
        );
        refused(
            prepare_call_for_current_state(
                &plan,
                "BoundedScalars",
                "apply",
                &config,
                &ledger::structure::INITIAL_PARAMETERS,
                ContractOperation::new(None, None),
                &circuit,
                2_000_000_000,
                &target,
                &current,
                &mut rng,
            ),
            "selected operation verifier differs from ready state",
        );

        let mut changed = current.clone();
        changed.operations = changed.operations.insert(
            EntryPointBuf(b"apply".to_vec()),
            ContractOperation::new(None, None),
        );
        refused(
            prepare_call_for_current_state(
                &plan,
                "BoundedScalars",
                "apply",
                &config,
                &ledger::structure::INITIAL_PARAMETERS,
                ContractOperation::new(Some(verifier), None),
                &circuit,
                2_000_000_000,
                &target,
                &changed,
                &mut rng,
            ),
            "current contract operation revision or authority differs from ready state",
        );
    }

    #[test]
    fn legacy_single_entrypoint_target_keeps_its_retained_address() {
        use rand::{Rng, rngs::OsRng};

        let (plan, config, circuit) = sample();
        let verifier: VerifierKey = OsRng.r#gen();
        let mut rng = ConstantRng(1, 0);
        let target = prepare_deployment_target(
            &plan,
            &config.state,
            &CircuitVerifier::for_test(verifier.clone()),
            2_000_000_000,
            &mut rng,
        )
        .unwrap();
        let retained = bytes(&target.intent).unwrap();
        let call = prepare_call_for_target(
            &plan,
            &config,
            &ledger::structure::INITIAL_PARAMETERS,
            verifier,
            &circuit,
            2_000_000_000,
            &target,
            &mut rng,
        )
        .unwrap();
        let Some(ContractAction::Call(call)) = call.actions.iter_deref().next() else {
            panic!("legacy target helper should return a call");
        };
        assert_eq!(hex::encode(call.address.0.0), target.address);
        assert_eq!(bytes(&target.intent).unwrap(), retained);
    }
}
