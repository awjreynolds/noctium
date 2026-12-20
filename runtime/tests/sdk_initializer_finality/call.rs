use super::VERIFIER;
use anyhow::{Context, Result, ensure};
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Db, Plan,
    artifacts::digest,
    assembly::{CheckedNativeCall, assemble_checked_calls},
    client::Snapshot,
    deployment_audit::{decode, encode},
    funding::CONTRACT_SEGMENT,
    prepare_with_context,
    proof::{ProvedNativeIntent, TrustedParameters},
    zkir::IrSource,
};
use onchain_runtime::{
    context::QueryContext,
    state::{ContractState, EntryPointBuf},
};
use rand::{RngCore, rngs::OsRng};
use serde_json::json;
use std::{collections::BTreeMap, env, fs, io, path::PathBuf};
use transient_crypto::{
    curve::Fr,
    proofs::{
        KeyLocation, ParamsVerifier, Proof, ProofPreimage, ProvingKeyMaterial, ProvingProvider,
        Resolver, Zkir,
    },
};

pub(super) struct InspectMaterial {
    pub(super) plan: Plan,
    pub(super) impact: Vec<u8>,
    pub(super) circuit: IrSource,
    pub(super) verifier_params: ParamsVerifier,
    parameters: TrustedParameters,
    keys: ProvingKeyMaterial,
}

impl InspectMaterial {
    pub(super) async fn load() -> Result<Self> {
        let dir = PathBuf::from(env::var("NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR")?);
        let impact = fs::read(dir.join("ConstructorPreflight.inspect.impact.json"))?;
        let zkir = fs::read(dir.join("ConstructorPreflight.inspect.zkir"))?;
        ensure!(
            digest(&impact) == super::read::INSPECT_PLAN_SHA256
                && digest(&zkir)
                    == "4a98441e53bda302bad87ff66cfd8073077708cacabd74491f90a8df4a80fba0",
            "wrong inspect relation"
        );
        let plan: Plan = serde_json::from_slice(&impact)?;
        let circuit = IrSource::load(zkir.as_slice())?;
        ensure!(
            plan.entrypoint == "inspect" && circuit.k() == 7,
            "wrong inspect target"
        );

        let srs = fs::read(env::var("NOCTIUM_CONSTRUCTOR_PROOF_SRS")?)?;
        let parameters = TrustedParameters::from_bytes(
            &srs,
            7,
            "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d",
        )?;
        let verifier_params = ParamsVerifier::read(srs.as_slice())?;
        let (pk, vk) = circuit.keygen(&parameters).await?;
        let keys = ProvingKeyMaterial {
            prover_key: encode(&pk)?,
            verifier_key: encode(&vk)?,
            ir_source: encode(&circuit)?,
        };
        ensure!(
            digest(&keys.prover_key)
                == "2fb3cbf72ff4b751805d2a81397ac782642caa6e0cea9d57f911557efcb5423e"
                && digest(&keys.verifier_key) == VERIFIER,
            "wrong inspect key material"
        );
        Ok(Self {
            impact,
            plan,
            circuit,
            verifier_params,
            parameters,
            keys,
        })
    }

    pub(super) async fn prove(
        &self,
        snapshot: &Snapshot,
        address: ContractAddress,
        before: &[u8],
        seed: u64,
        inputs: BTreeMap<String, serde_json::Value>,
    ) -> Result<(ProvedNativeIntent, Vec<u8>, Fr, serde_json::Value)> {
        let initial: ContractState<Db> = decode(before)?;
        let live = snapshot
            .state
            .contract
            .get(&address)
            .context("missing deployed contract")?;
        ensure!(
            encode(&*live)? == before,
            "deployed state changed before inspect"
        );

        let entry_point = EntryPointBuf(b"inspect".to_vec());
        let operation = initial
            .operations
            .get(&entry_point)
            .context("inspect operation slot")?;
        ensure!(
            encode(operation.v3_vk().context("inspect verifier slot")?)? == self.keys.verifier_key,
            "installed inspect verifier differs from the generated key"
        );

        let params = &snapshot.state.parameters;
        let mut context = QueryContext::new(initial.data.clone(), address);
        context.call_context.tblock = snapshot.block.tblock;
        context.call_context.tblock_err = snapshot.block.tblock_err;
        context.call_context.parent_block_hash = snapshot.block.parent_block_hash;
        context.call_context.last_block_time = snapshot.block.last_block_time;
        let execution = prepare_with_context(&self.plan, &inputs, context.clone(), params)?;
        let result = serde_json::to_value(execution.returns_json())?;
        ensure!(
            result == json!({"amountResult": seed.to_string()}),
            "inspect amountResult differs from seed {seed}"
        );

        let opening = (0..128)
            .find_map(|_| {
                let mut bytes = [0; 32];
                OsRng.fill_bytes(&mut bytes);
                Fr::from_le_bytes(&bytes).filter(|value| *value != Fr::from(0u64))
            })
            .context("generate inspect commitment opening")?;
        let ttl = snapshot
            .block
            .tblock
            .to_secs()
            .checked_add(1800)
            .context("inspect TTL")?;
        let intent = assemble_checked_calls(
            &[CheckedNativeCall {
                execution: &execution,
                circuit: &self.circuit,
                initial_context: context,
                entry_point,
                communication_commitment_rand: opening,
            }],
            params,
            ttl,
            &mut OsRng,
        )?;
        let key = KeyLocation(format!("{}:inspect", hex::encode(address.0.0)).into());
        let (_, proved) = intent
            .prove(
                CONTRACT_SEGMENT,
                InspectProver {
                    material: self,
                    key: &key,
                },
                &params.cost_model.runtime_cost_model,
            )
            .await?;
        let mut predicted = initial;
        predicted.data = execution.after.state;
        Ok((proved, encode(&predicted)?, opening, result))
    }
}

#[derive(Clone, Copy)]
struct InspectProver<'a> {
    material: &'a InspectMaterial,
    key: &'a KeyLocation,
}

impl Resolver for InspectProver<'_> {
    async fn resolve_key(&self, key: KeyLocation) -> io::Result<Option<ProvingKeyMaterial>> {
        Ok((&key == self.key).then(|| self.material.keys.clone()))
    }
}

impl ProvingProvider for InspectProver<'_> {
    async fn check(&self, preimage: &ProofPreimage) -> Result<Vec<Option<usize>>> {
        ensure!(
            &preimage.key_location == self.key,
            "wrong inspect proof target"
        );
        Ok(preimage.check(&self.material.circuit)?)
    }

    async fn prove(self, preimage: &ProofPreimage, binding: Option<Fr>) -> Result<Proof> {
        let expected = self.check(preimage).await?;
        let mut bound = preimage.clone();
        bound.binding_input = binding.context("missing inspect intent binding")?;
        let (proof, activity) = bound
            .prove::<IrSource>(OsRng, &self.material.parameters, &self)
            .await?;
        ensure!(activity == expected, "inspect proof activity changed");
        Ok(proof)
    }

    fn split(&mut self) -> Self {
        *self
    }

    fn resolver(&self) -> &impl Resolver {
        self
    }
}
