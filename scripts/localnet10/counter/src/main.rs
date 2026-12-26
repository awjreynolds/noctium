//! Make the transactions of one counter contract with the Ledger 10 rc.2 and ZKIR 4.0.0-rc.2 crates.
//!
//! Usage: localnet10-counter CIRCUIT SHA256 WRITE PARAMETERS CHAIN_PARAMETERS OUTPUT
//! CIRCUIT is ZKIR 4.0 text for `round += 1`. SHA256 is its digest as the compiler recorded it.
//! WRITE says how it stores `round`: `cached` (compactc) or `uncached` (Noctium).
use anyhow::{Result, anyhow, ensure};
use base_crypto::{fab::AlignedValue, hash::persistent_hash, rng::SplittableRng, time::Timestamp};
use futures::executor::block_on;
use ledger::{
    construct::{ContractCallPrototype, PreTranscript, partition_transcripts},
    proving_versions::VersionedProvingProvider,
    structure::{
        ContractAction, ContractDeploy, Intent, LedgerParameters, LedgerState, ProofMarker,
        ProofVersioned, Signature, Transaction,
    },
    verify::WellFormedStrictness,
};
use onchain_runtime::{
    context::QueryContext,
    ops::{Key, Op, expect_checked},
    result_mode::ResultModeVerify,
    state::{ContractOperation, ContractState, StateValue},
};
use rand::{Rng, SeedableRng, rngs::StdRng};
use serialize::{Serializable, Tagged, tagged_deserialize, tagged_serialize};
use std::{
    borrow::Cow,
    fs, io,
    path::{Path, PathBuf},
    time::{SystemTime, UNIX_EPOCH},
};
use storage::{arena::Sp, db::InMemoryDB as Db, storage::HashMap};
use transient_crypto::{
    commitment::PureGeneratorPedersen,
    proofs::{
        KeyLocation, ParamsProver, ParamsProverProvider, Proof, ProvingKeyMaterial, Resolver,
        VerifierKey, Zkir,
    },
};
use zkir::IrSource;

const NETWORK: &str = "undeployed";
const ENTRY: &str = "increment";
const SEGMENT: u16 = 1;
const LIFETIME_SECONDS: u64 = 45 * 60;

type Sealed = Transaction<Signature, ProofMarker, PureGeneratorPedersen, Db>;

struct Parameters(PathBuf);
impl ParamsProverProvider for Parameters {
    async fn get_params(&self, k: u8) -> io::Result<ParamsProver> {
        let file = fs::File::open(self.0.join(format!("bls_midnight_2p{k}")))?;
        ParamsProver::read(io::BufReader::new(file))
    }
}

struct Keys(ProvingKeyMaterial);
impl Resolver for Keys {
    async fn resolve_key(&self, _: KeyLocation) -> io::Result<Option<ProvingKeyMaterial>> {
        Ok(Some(self.0.clone()))
    }
}

fn tagged<T: Serializable + Tagged>(value: &T) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    tagged_serialize(value, &mut bytes)?;
    Ok(bytes)
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn read_circuit(path: &Path, sha256: &str) -> Result<IrSource> {
    let bytes = fs::read(path)?;
    let path = path.display();
    ensure!(!sha256.is_empty(), "{path}: no recorded SHA-256");
    let found = hex(&persistent_hash(&bytes).0);
    ensure!(found == sha256, "{path}: SHA-256 {found}, not {sha256}");
    Ok(IrSource::load(&bytes[..])?)
}

struct Counter {
    keys: Keys,
    parameters: Parameters,
    chain: LedgerParameters,
    state: ContractState<Db>,
    operation: ContractOperation,
    program: Vec<Op<ResultModeVerify, Db>>,
    now: u64,
}

impl Counter {
    fn new(
        circuit: &IrSource,
        write: &str,
        parameters: Parameters,
        chain: LedgerParameters,
    ) -> Result<Self> {
        let (prover, verifier) = block_on(circuit.keygen(&parameters))?;
        println!(
            "k {}, {}, {}, {}",
            circuit.k(),
            IrSource::tag(),
            VerifierKey::tag(),
            Proof::tag()
        );
        let keys = Keys(ProvingKeyMaterial {
            prover_key: tagged(&prover)?,
            verifier_key: tagged(&verifier)?,
            ir_source: tagged(circuit)?,
        });
        let operation = ContractOperation::new(Some(verifier), None);
        let round = StateValue::Cell(Sp::new(AlignedValue::from(0u64)));
        let state = ContractState::new(
            StateValue::Array(vec![round].into()),
            HashMap::new().insert(ENTRY.as_bytes().into(), operation.clone()),
            Default::default(),
        );
        let cached = match write {
            "cached" => true,
            "uncached" => false,
            _ => return Err(anyhow!("WRITE is cached or uncached")),
        };
        let path = vec![Key::Value(expect_checked(AlignedValue::from(0u8)))].into();
        let program = vec![
            Op::Idx {
                cached: false,
                push_path: true,
                path,
            },
            Op::Addi { immediate: 1 },
            Op::Ins { cached, n: 1 },
        ];
        let now = SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs();
        Ok(Self {
            keys,
            parameters,
            chain,
            state,
            operation,
            program,
            now,
        })
    }

    fn prove(
        &self,
        calls: Vec<ContractCallPrototype<Db>>,
        deploys: Vec<ContractDeploy<Db>>,
    ) -> Result<Sealed> {
        let mut rng = StdRng::from_entropy();
        let ttl = Timestamp::from_secs(self.now + LIFETIME_SECONDS);
        let intent = Intent::new(&mut rng, None, None, calls, vec![], deploys, None, ttl);
        let intents = HashMap::new().insert(SEGMENT, intent);
        let provider = VersionedProvingProvider {
            rng: rng.split(),
            resolver: &self.keys,
            params: &self.parameters,
        };
        let unproven = Transaction::from_intents(NETWORK, intents);
        let proven = unproven.prove(provider, &self.chain.cost_model.runtime_cost_model);
        Ok(block_on(proven)
            .map_err(|error| anyhow!("proving failed: {error:?}"))?
            .seal(rng))
    }

    /// A call on the state as deployed. The gas follows from the parameters of the chain, which
    /// are not the `INITIAL_PARAMETERS` of the crate.
    fn call(&self, deployed: &ContractDeploy<Db>) -> Result<Sealed> {
        let address = deployed.address();
        let transcript = PreTranscript {
            context: QueryContext::new(self.state.data.clone(), address),
            program: self.program.clone(),
            comm_comm: None,
        };
        let parts = partition_transcripts(&[transcript], &self.chain)
            .map_err(|error| anyhow!("no transcript: {error:?}"))?;
        let (guaranteed, fallible) = parts[0].clone();
        let call = ContractCallPrototype {
            address,
            entry_point: ENTRY.as_bytes().into(),
            op: self.operation.clone(),
            guaranteed_public_transcript: guaranteed,
            fallible_public_transcript: fallible,
            private_transcript_outputs: vec![],
            input: ().into(),
            output: ().into(),
            communication_commitment_rand: StdRng::from_entropy().r#gen(),
            key_location: KeyLocation(Cow::Borrowed(ENTRY)),
            inner_proofs: vec![],
        };
        self.prove(vec![call], vec![])
    }

    /// The verdict of the rc.2 crates themselves, before the node is asked.
    fn accepts(&self, deployed: &ContractDeploy<Db>, transaction: &Sealed) -> bool {
        let mut ledger = LedgerState::new(NETWORK);
        ledger.contract = ledger
            .contract
            .insert(deployed.address(), self.state.clone());
        let mut strictness = WellFormedStrictness::default();
        strictness.enforce_balancing = false;
        transaction
            .well_formed(&ledger, strictness, Timestamp::from_secs(self.now))
            .is_ok()
    }
}

/// The transaction with another proof, and the proof it had.
fn replace_proof(
    transaction: &Sealed,
    change: impl FnOnce(&Proof) -> Proof,
) -> Result<(Sealed, Proof)> {
    let Transaction::Standard(standard) = transaction else {
        return Err(anyhow!("not a standard transaction"));
    };
    let mut standard = standard.clone();
    let mut intent = (*standard.intents.get(&SEGMENT).ok_or(anyhow!("no intent"))?).clone();
    let Some(ContractAction::Call(call)) = intent.actions.iter_deref().next() else {
        return Err(anyhow!("not a call"));
    };
    let mut call = (**call).clone();
    let ProofVersioned::V4(proof) = &call.proof else {
        return Err(anyhow!("not a proof of ZKIR 4"));
    };
    let previous = proof.clone();
    call.proof = ProofVersioned::V4(change(&previous));
    intent.actions = vec![ContractAction::Call(Sp::new(call))].into();
    standard.intents = standard.intents.insert(SEGMENT, intent);
    Ok((Transaction::Standard(standard), previous))
}

fn main() -> Result<()> {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let [circuit, sha256, write, parameters, chain, output] = &arguments[..] else {
        return Err(anyhow!(
            "usage: CIRCUIT SHA256 WRITE PARAMETERS CHAIN_PARAMETERS OUTPUT"
        ));
    };
    let circuit = read_circuit(circuit.as_ref(), sha256)?;
    let chain = tagged_deserialize(&fs::read(chain)?[..])?;
    let counter = Counter::new(&circuit, write, Parameters(parameters.into()), chain)?;
    let deployed = ContractDeploy::new(&mut StdRng::from_entropy(), counter.state.clone());
    let deploy = counter.prove(vec![], vec![deployed.clone()])?;
    let call = counter.call(&deployed)?;

    let (_, foreign) = replace_proof(&counter.call(&deployed)?, Proof::clone)?;
    let (foreign, _) = replace_proof(&call, |_| foreign)?;
    let (altered, _) = replace_proof(&call, |proof| {
        let mut proof = proof.clone();
        let middle = proof.bytes.len() / 2;
        proof.bytes[middle] ^= 1;
        proof
    })?;
    for (name, transaction, valid) in [
        ("call", &call, true),
        ("altered", &altered, false),
        ("foreign", &foreign, false),
    ] {
        ensure!(
            counter.accepts(&deployed, transaction) == valid,
            "{name}: wrong verdict"
        );
    }

    let output = Path::new(output);
    fs::create_dir_all(output)?;
    for (name, transaction) in [
        ("deploy", &deploy),
        ("call", &call),
        ("altered", &altered),
        ("foreign", &foreign),
    ] {
        fs::write(output.join(format!("{name}.tx")), tagged(transaction)?)?;
    }
    fs::write(output.join("address"), hex(&deployed.address().0.0))?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const CIRCUIT: &[u8] = include_bytes!("../counter.compactc.zkir");

    #[test]
    fn only_the_recorded_circuit_is_read() {
        let recorded = hex(&persistent_hash(CIRCUIT).0);
        let middle = CIRCUIT.len() / 2;
        let mut changed = CIRCUIT.to_vec();
        changed[middle] ^= 1;
        let path = std::env::temp_dir().join(format!("counter-{}.zkir", std::process::id()));
        for (bytes, sha256, refusal) in [
            (CIRCUIT, recorded.as_str(), None),
            (CIRCUIT, "", Some("no recorded SHA-256")),
            (&changed, &recorded, Some(", not ")),
        ] {
            fs::write(&path, bytes).unwrap();
            let found = read_circuit(&path, sha256)
                .err()
                .map(|error| error.to_string());
            match refusal {
                None => assert_eq!(found, None),
                Some(reason) => assert!(found.unwrap().contains(reason)),
            }
        }
        fs::remove_file(path).unwrap();
    }
}
