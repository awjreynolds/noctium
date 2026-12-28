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
pub use crate::transaction_types::NativeIntent;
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
        ContractAction, ContractCall, ContractDeploy, LedgerParameters, ProofKind,
        ProofPreimageVersioned, StandardTransaction,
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
    curve::Fr,
    proofs::{KeyLocation, ParamsProverProvider, ProofPreimage, VerifierKey, Zkir},
};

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
    let address = deployment.address();
    let (initial_context, context, evaluated, user_offer) =
        prepare_deployment_execution(plan, config, parameters, &initial, address, caller, block)?;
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
    let replayed = replay_deployment_transcripts(
        context,
        &evaluated,
        user_offer.as_ref(),
        parameters,
        commitment,
    )?;
    let guaranteed_count = replayed.guaranteed.as_ref().map_or(0, |t| t.program.len());
    let fallible_count = replayed.fallible.as_ref().map_or(0, |t| t.program.len());
    let (deploy, call, evaluated) = checked_deployment_intents(
        DeploymentCallParts {
            address,
            entry_point: entry.clone(),
            operation,
            evaluated,
            guaranteed: replayed.guaranteed,
            fallible: replayed.fallible,
            call_input,
            call_output,
            commitment,
            randomness,
        },
        plan,
        circuit,
        Timestamp::from_secs(ttl),
        deployment,
        retained_intent,
        rng,
    )?;
    let mut predicted = initial.clone();
    predicted.data = replayed.context.state;
    predicted.balance = replayed.context.call_context.balance;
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

struct DeploymentCallParts {
    address: coin_structure::contract::ContractAddress,
    entry_point: EntryPointBuf,
    operation: ContractOperation,
    evaluated: Execution,
    guaranteed: Option<Transcript<Db>>,
    fallible: Option<Transcript<Db>>,
    call_input: base_crypto::fab::AlignedValue,
    call_output: base_crypto::fab::AlignedValue,
    commitment: Fr,
    randomness: Fr,
}

fn checked_deployment_intents(
    parts: DeploymentCallParts,
    plan: &Plan,
    circuit: &CheckedCircuit,
    ttl: Timestamp,
    deployment: ContractDeploy<Db>,
    retained_intent: Option<&NativeIntent>,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<(NativeIntent, NativeIntent, Execution)> {
    let prototype = ContractCallPrototype {
        address: parts.address,
        entry_point: parts.entry_point,
        op: parts.operation,
        guaranteed_public_transcript: parts.guaranteed,
        fallible_public_transcript: parts.fallible,
        private_transcript_outputs: parts
            .evaluated
            .preimage
            .private_transcript
            .iter()
            .copied()
            .map(field_value)
            .collect(),
        input: parts.call_input,
        output: parts.call_output,
        communication_commitment_rand: parts.randomness,
        key_location: KeyLocation(Cow::Owned(plan.entrypoint.clone())),
        inner_proofs: parts.evaluated.preimage.inner_proofs.clone(),
    };
    let deploy = match retained_intent {
        Some(intent) => intent.clone(),
        None => NativeIntent::empty(rng, ttl).add_deploy(deployment),
    };
    let call = NativeIntent::empty(rng, ttl).add_call::<ProofPreimage>(prototype);
    let checked = real_preimage(&call)?
        .check(circuit.as_ir())
        .map_err(|_| anyhow!("constructor preimage rejected by official checker"))?;
    ensure!(
        checked.iter().filter(|activity| activity.is_none()).count()
            == parts.evaluated.program.len(),
        "constructor activity metadata mismatch"
    );
    ensure!(
        real_preimage(&call)?.communications_commitment
            == Some((parts.commitment, parts.randomness)),
        "constructor communication commitment mismatch"
    );
    Ok((deploy, call, parts.evaluated))
}

struct ReplayedDeployment {
    context: QueryContext<Db>,
    guaranteed: Option<Transcript<Db>>,
    fallible: Option<Transcript<Db>>,
}

fn prepare_deployment_execution(
    plan: &Plan,
    config: &Config,
    parameters: &LedgerParameters,
    initial: &ContractState<Db>,
    address: coin_structure::contract::ContractAddress,
    caller: Caller<'_>,
    block: Option<&BlockContext>,
) -> Result<(
    QueryContext<Db>,
    QueryContext<Db>,
    Execution,
    Option<UserOffer>,
)> {
    let user_offer = caller.offer();
    let mut context = QueryContext::new(initial.data.clone(), address);
    context.call_context.balance = initial.balance.clone();
    context.call_context.caller = caller.address();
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
    Ok((initial_context, context, evaluated, user_offer))
}

fn replay_deployment_transcripts(
    context: QueryContext<Db>,
    evaluated: &Execution,
    user_offer: Option<&UserOffer>,
    parameters: &LedgerParameters,
    commitment: Fr,
) -> Result<ReplayedDeployment> {
    let mut partitions = split_calls(
        &[PreTranscript {
            context: context.clone(),
            program: evaluated.program.clone(),
            comm_comm: Some(commitment),
        }],
        user_offer,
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
    Ok(ReplayedDeployment {
        context: after,
        guaranteed,
        fallible,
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

#[cfg(test)]
mod tests;

mod output;
pub use output::{assemble, assemble_verified, check_submitted_files};
