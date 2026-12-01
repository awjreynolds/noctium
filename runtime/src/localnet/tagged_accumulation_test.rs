use super::*;
use crate::{
    artifacts::{self, ContractBundleSet, Role},
    proof::{LocalProver, WitnessContractTarget},
    zkir::IrSource,
};
use anyhow::{Context, ensure};
use coin_structure::{
    coin::{ShieldedTokenType, TokenType, UnshieldedTokenType},
    contract::ContractAddress,
};
use futures::executor::block_on;
use onchain_runtime::state::ContractState;
use rand::{SeedableRng, rngs::StdRng};
use std::{collections::BTreeMap, env, path::Path};
use transient_crypto::proofs::Zkir;

#[test]
#[ignore = "requires the pinned tagged-accumulation bundle and funded development node"]
fn funded_tagged_accumulation_balances_and_rejects_wrong_amount() -> anyhow::Result<()> {
    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let root = setting("NOCTIUM_TAGGED_ACCUMULATION_BUNDLES")?;
        let inputs_manifest = setting("NOCTIUM_TAGGED_ACCUMULATION_INPUTS_MANIFEST")?;
        let outputs_manifest = setting("NOCTIUM_TAGGED_ACCUMULATION_OUTPUTS_MANIFEST")?;
        let manifest = setting("NOCTIUM_TAGGED_ACCUMULATION_SETTLE_MANIFEST")?;
        let load = |name: &str, pin: &str| {
            artifacts::verify(&Path::new(&root).join(name), Some(pin))
                .map_err(anyhow::Error::from)
        };
        let bundle = load("settle", &manifest)?;
        let inputs_bundle = load("inputsOnly", &inputs_manifest)?;
        let outputs_bundle = load("outputsOnly", &outputs_manifest)?;
        let plan: crate::Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
        let circuit = IrSource::load(bundle.file(Role::Circuit)?)?;
        let cache = ProofCache::new(
            setting("NOCTIUM_TAGGED_ACCUMULATION_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let parameters = cache.parameters(circuit.k()).await?;
        let funded = FundedLedgerTest::connect(
            &setting("NOCTIUM_TAGGED_ACCUMULATION_NODE")?, &cache,
        ).await?;
        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(vec![inputs_bundle, outputs_bundle, bundle])?,
            br#"{"state":{}}"#, ttl, &mut rng,
        )?;
        let operation = target.operation("settle", &parameters, ttl)?;
        let (deployed, deployment) = funded.deploy(&target, "settle").await?;
        let mut current = Some(deployed);
        let address: [u8; 32] = hex::decode(target.contract_address())?
            .try_into().map_err(|_| anyhow::anyhow!("contract address length"))?;
        let own = ContractAddress(HashOutput(address));
        let domain = HashOutput(std::array::from_fn(|index| (index + 1) as u8));
        let color = own.custom_unshielded_token_type(domain);
        let unshielded = TokenType::Unshielded(UnshieldedTokenType(color.0));
        let shielded = TokenType::Shielded(ShieldedTokenType(color.0));
        let inputs = |wrong: bool| BTreeMap::from([
            ("domain".into(), json!({"kind":"bytes", "values":domain.0})),
            ("wrongAmount".into(), json!(wrong)),
        ]);
        let prepared = operation.prepare_call(&mut current, &parameters, inputs(false), &mut rng)?;
        let proved = prepared.prove(
            &LocalProver::new(StdRng::from_entropy()), &parameters, 1_048_576,
            futures::future::pending(),
        ).await?;
        let execution = crate::prepare(
            &plan, &inputs(false),
            &funded.node.sync()?.state.contract.get(&own).context("deployed state")?.data,
            &ledger::structure::INITIAL_PARAMETERS, own,
        )?;
        ensure!(crate::check(&execution, &circuit)? == execution.activity_schedule,
            "settlement relation did not check");
        let effects = &execution.after.effects;
        ensure!(effects.unshielded_mints.get(&domain).map(|value| *value) == Some(17)
            && effects.shielded_mints.get(&domain).map(|value| *value) == Some(23),
            "synthetic mint totals differ");
        ensure!(effects.unshielded_inputs.get(&unshielded).map(|value| *value) == Some(24)
            && effects.unshielded_outputs.get(&unshielded).map(|value| *value) == Some(7)
            && effects.unshielded_inputs.get(&shielded).map(|value| *value) == Some(30)
            && effects.unshielded_outputs.get(&shielded).map(|value| *value) == Some(7),
            "tagged input or output totals differ");
        ensure!(effects.unshielded_inputs.size() == 2
            && effects.unshielded_outputs.size() == 2,
            "unexpected token keys in settlement");
        let binding = proved.contract_binding().context("missing contract binding")?;
        let (bound, receipt) = funded.finalize(proved.native()).await?;
        bound.check_receipt(&receipt)?;
        current = Some(binding.admit_committed_state(
            &receipt.contract_state, bound.expected_state(), &receipt.finalized_hash, false,
        )?);
        let finalized: ContractState<Db> = native_decode(&receipt.contract_state)?;
        ensure!(finalized.balance.get(&unshielded).map(|value| *value) == Some(17)
            && finalized.balance.get(&shielded).map(|value| *value) == Some(23),
            "finalized balances differ");

        let before_wrong = funded.node.sync()?.state.contract.get(&own)
            .context("contract before wrong amount")?.clone();
        let wrong = operation.prepare_call(&mut current, &parameters, inputs(true), &mut rng)?;
        let wrong_proof = wrong.prove(
            &LocalProver::new(StdRng::from_entropy()), &parameters, 1_048_576,
            futures::future::pending(),
        ).await?;
        let wrong_error = funded.finalize(wrong_proof.native()).await.err()
            .context("wrong settlement amount was admitted")?;
        ensure!(matches!(wrong_error.downcast_ref::<crate::client::Error>(),
            Some(crate::client::Error::Funding)),
            "wrong amount failed at an unexpected boundary: {wrong_error:?}");
        let after_wrong = funded.node.sync()?.state.contract.get(&own)
            .context("contract after wrong amount")?.clone();
        ensure!(after_wrong.data == before_wrong.data && after_wrong.balance == before_wrong.balance,
            "wrong amount changed contract state");
        println!("{}", json!({
            "bundleManifestSha256": {
                "inputsOnly": inputs_manifest,
                "outputsOnly": outputs_manifest,
                "settle": manifest,
            },
            "deployment": {"height":deployment.height,"finalizedHash":deployment.finalized_hash},
            "contractAddress": target.contract_address(),
            "domain": hex::encode(domain.0),
            "color": hex::encode(color.0.0),
            "taggedTotals": {
                "unshieldedInput":"24", "unshieldedOutput":"7",
                "shieldedInput":"30", "shieldedOutput":"7"
            },
            "finalizedBalance":{"unshielded":"17","shielded":"23"},
            "call":{"height":receipt.height,"finalizedHash":receipt.finalized_hash,
                "transactionId":receipt.transaction_id},
            "wrongAmountRejectedAt":"bound-transaction-funding",
            "wrongAmountError":format!("{wrong_error:?}"),
            "stateUntouchedAfterRejection":true,
        }));
        Ok(())
    })
}
