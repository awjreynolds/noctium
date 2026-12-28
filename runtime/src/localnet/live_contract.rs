use super::*;
use crate::{
    artifacts::{self, ContractBundleSet, Role},
    proof::{CurrentStateContext, Error, TrustedParameters, WitnessContractTarget},
    CheckedCircuit, load_circuit,
};
use anyhow::{Context, ensure};
use onchain_runtime::state::{ChargedState, ContractState};
use rand::{SeedableRng, rngs::StdRng};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, path::Path};
use transient_crypto::proofs::Zkir;

pub(super) type Inputs = BTreeMap<String, Json>;

struct LiveEntry {
    plan: crate::Plan,
    circuit: CheckedCircuit,
    parameters: TrustedParameters,
}

pub(super) struct LiveContract {
    funded: FundedLedgerTest,
    target: WitnessContractTarget,
    address: ContractAddress,
    ttl: u64,
    entries: BTreeMap<String, LiveEntry>,
    current: Option<CurrentStateContext>,
    state: ChargedState<Db>,
    deployment: Json,
    calls: Vec<Json>,
}

pub(super) struct LiveCall {
    pub(super) returns: BTreeMap<String, Json>,
    pub(super) state: ChargedState<Db>,
    pub(super) changed: bool,
}

fn receipt_record(receipt: &FinalizedReceipt) -> Json {
    json!({
        "height": receipt.height,
        "blockHash": receipt.block_hash,
        "finalizedHeight": receipt.finalized_height,
        "finalizedHash": receipt.finalized_hash,
        "transactionId": receipt.transaction_id,
        "stateSha256": hex::encode(Sha256::digest(&receipt.contract_state)),
    })
}

impl LiveContract {
    pub(super) async fn deploy(prefix: &str, state: &Json) -> anyhow::Result<Self> {
        let setting = |name: &str| {
            let name = format!("{prefix}_{name}");
            env::var(&name).with_context(|| format!("missing {name}"))
        };
        let directory = setting("BUNDLES")?;
        let pins: BTreeMap<String, String> = serde_json::from_str(&setting("MANIFESTS")?)?;
        let cache = ProofCache::new(
            setting("PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let mut bundles = Vec::new();
        let mut entries = BTreeMap::new();
        for (entry, pin) in &pins {
            let bundle = artifacts::verify(&Path::new(&directory).join(entry), Some(pin))?;
            let plan: crate::Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
            ensure!(
                plan.entrypoint == *entry,
                "the {entry} bundle holds another plan"
            );
            let circuit = load_circuit(bundle.file(Role::Circuit)?)?;
            let parameters = cache.parameters(circuit.k()).await?;
            entries.insert(
                entry.clone(),
                LiveEntry {
                    plan,
                    circuit,
                    parameters,
                },
            );
            bundles.push(bundle);
        }
        let (first, _) = pins.first_key_value().context("no bundle is given")?;
        let funded = FundedLedgerTest::connect(&setting("NODE")?, &cache).await?;
        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(bundles)?,
            &serde_json::to_vec(&json!({"state": state}))?,
            ttl,
            &mut StdRng::from_entropy(),
        )?;
        let address = ContractAddress(HashOutput(
            hex::decode(target.contract_address())?
                .try_into()
                .map_err(|_| anyhow::anyhow!("invalid contract address"))?,
        ));
        let (current, receipt) = funded.deploy(&target, first).await?;
        ensure!(
            receipt.chain.genesis == DEVELOPMENT_GENESIS
                && receipt.contract_address == target.contract_address(),
            "the deployment finalized on another chain or contract"
        );
        let deployed: ContractState<Db> = native_decode(&receipt.contract_state)?;
        Ok(Self {
            funded,
            target,
            address,
            ttl,
            entries,
            current: Some(current),
            state: deployed.data,
            deployment: receipt_record(&receipt),
            calls: Vec::new(),
        })
    }

    pub(super) fn state(&self) -> &ChargedState<Db> {
        &self.state
    }

    pub(super) fn plan(&self, entry: &str) -> anyhow::Result<&crate::Plan> {
        Ok(&self.entry(entry)?.plan)
    }

    fn entry(&self, entry: &str) -> anyhow::Result<&LiveEntry> {
        self.entries
            .get(entry)
            .with_context(|| format!("no {entry} bundle is given"))
    }

    fn prepare(&self, entry: &str, inputs: &Inputs) -> anyhow::Result<crate::Execution> {
        crate::prepare(
            &self.entry(entry)?.plan,
            inputs,
            &self.state,
            &self.funded.node.sync()?.state.parameters,
            self.address,
        )
    }

    pub(super) async fn call(&mut self, entry: &str, inputs: Inputs) -> anyhow::Result<LiveCall> {
        let execution = self.prepare(entry, &inputs)?;
        let mut current = self.current.take();
        let LiveEntry {
            circuit,
            parameters,
            ..
        } = self.entry(entry)?;
        ensure!(
            crate::check(&execution, circuit)? == execution.activity_schedule,
            "the circuit refuses the prepared {entry} call"
        );
        let operation = self.target.operation(entry, parameters, self.ttl)?;
        let (bound, receipt) = self
            .funded
            .call_with_bound(&operation, &mut current, parameters, inputs)
            .await?;
        self.current = current;
        bound.check_receipt(&receipt)?;
        let finalized: ContractState<Db> = native_decode(&receipt.contract_state)?;
        ensure!(
            receipt.contract_address == self.target.contract_address()
                && finalized.data.get_ref() == execution.after.state.get_ref(),
            "the finalized {entry} call left another state"
        );
        let returns = execution.returns_json();
        let changed = finalized.data.get_ref() != self.state.get_ref();
        self.calls.push(json!({
            "entrypoint": entry, "returns": returns, "stateChanged": changed,
            "receipt": receipt_record(&receipt),
        }));
        self.state = finalized.data;
        Ok(LiveCall {
            returns,
            state: self.state.clone(),
            changed,
        })
    }

    pub(super) fn refuses(
        &mut self,
        entry: &str,
        inputs: Inputs,
        reason: &str,
    ) -> anyhow::Result<()> {
        ensure_refused(entry, self.prepare(entry, &inputs), reason)?;
        let mut current = self.current.take();
        let refused = {
            let parameters = &self.entry(entry)?.parameters;
            let refusal = self
                .target
                .operation(entry, parameters, self.ttl)?
                .prepare_call(
                    &mut current,
                    parameters,
                    inputs,
                    &self.funded.node.sync()?.state.parameters,
                    &mut StdRng::from_entropy(),
                );
            matches!(refusal, Err(Error::InvalidPrivateInput)) && current.is_some()
        };
        self.current = current;
        ensure!(refused, "{entry} was not refused with its state kept");
        Ok(())
    }

    pub(super) fn report(&self, compared: Json) -> anyhow::Result<()> {
        let mut report = json!({
            "contractAddress": self.target.contract_address(),
            "genesis": DEVELOPMENT_GENESIS,
            "deployment": self.deployment,
            "calls": self.calls,
        });
        let fields = report.as_object_mut().context("the report is an object")?;
        let Json::Object(compared) = compared else {
            anyhow::bail!("the compared results must be named")
        };
        fields.extend(compared);
        println!("{report}");
        Ok(())
    }
}

impl LiveContract {
    async fn delayed_bound(
        &mut self,
        entry: &str,
        prefix: &str,
        intervening: &str,
        limit: &str,
    ) -> anyhow::Result<()> {
        let inputs = |value: &str| Inputs::from([("limit".into(), json!(value))]);
        self.refuses(
            entry,
            inputs("18446744073709551616"),
            "unsigned value outside declared type",
        )?;
        let snapshot = self
            .funded
            .node
            .finalized_contract_state(&self.target.contract_address())?;
        let binding = self.target.deployment_binding(entry)?;
        let mut earlier = Some(binding.admit_committed_state(
            &snapshot.bytes,
            binding.expected_state(),
            &snapshot.block_hash,
            true,
        )?);
        let parameters = &self.entry(entry)?.parameters;
        let operation = self.target.operation(entry, parameters, self.ttl)?;
        let prepared = operation.prepare_call(
            &mut earlier,
            parameters,
            inputs(limit),
            &self.funded.node.sync()?.state.parameters,
            &mut StdRng::from_entropy(),
        )?;
        let proved = prepared
            .prove(
                &crate::proof::LocalProver::new(StdRng::from_entropy()),
                parameters,
                1_048_576,
                futures::future::pending(),
            )
            .await?;
        let cache = ProofCache::new(
            env::var(format!("{prefix}_PARAMETER_CACHE"))?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let earlier_wallet =
            FundedLedgerTest::connect_wallet(&env::var(format!("{prefix}_NODE"))?, &cache, 2)
                .await?;
        let bound = earlier_wallet.bind(&proved, TestFunding::Ordinary).await?;
        let first = self.call(entry, inputs(intervening)).await?;
        assert!(first.changed);
        let expected = |value: &str| {
            crate::create_state(
                self.plan(entry)?,
                &Inputs::from([("total".into(), json!(value))]),
            )
        };
        assert_eq!(first.state, expected(intervening)?);
        let receipt = earlier_wallet.submit_and_finalize(&bound).await?;
        bound.check_receipt(&receipt)?;
        let finalized: ContractState<Db> = native_decode(&receipt.contract_state)?;
        assert_eq!(finalized.data, expected(limit)?);
        let live = self
            .funded
            .node
            .finalized_contract_state(&self.target.contract_address())?;
        assert_eq!(live.bytes, receipt.contract_state);
        self.calls.push(json!({"entrypoint":entry,"preparedAt":snapshot.height,"receipt":receipt_record(&receipt)}));
        self.report(json!({"intervening":intervening,"final":limit}))
    }
}

#[test]
#[ignore = "requires CounterRaise and a funded development node"]
fn raise_after_an_intervening_call() -> anyhow::Result<()> {
    futures::executor::block_on(async {
        let mut contract = LiveContract::deploy("NOCTIUM_RAISE", &json!({})).await?;
        contract
            .delayed_bound("update", "NOCTIUM_RAISE", "3", "7")
            .await
    })
}

#[test]
#[ignore = "requires CounterLower and a funded development node"]
fn lower_after_an_intervening_call() -> anyhow::Result<()> {
    futures::executor::block_on(async {
        let mut contract = LiveContract::deploy("NOCTIUM_LOWER", &json!({})).await?;
        contract
            .delayed_bound("update", "NOCTIUM_LOWER", "15", "7")
            .await
    })
}
