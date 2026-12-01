use super::*;
use crate::{
    artifacts::{self, ContractBundleSet, Role},
    client::ContractEvent,
    funding::CONTRACT_SEGMENT,
    proof::{LocalProver, WitnessContractTarget},
    zkir::IrSource,
};
use anyhow::{Context, ensure};
use base_crypto::hash::HashOutput;
use futures::executor::block_on;
use ledger::structure::{ContractAction, Transaction};
use rand::{SeedableRng, rngs::StdRng};
use serde_json::json;
use std::{collections::BTreeMap, env, path::Path};
use transient_crypto::proofs::Zkir;

#[test]
#[ignore = "deploys one synthetic mint contract and finalizes two funded calls on loopback"]
fn funded_two_domain_shielded_mints_match_control() -> anyhow::Result<()> {
    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let endpoint = setting("NOCTIUM_SHIELDED_MINT_TOTALS_NODE")?;
        ensure!(endpoint == "http://127.0.0.1:19944", "expected funded loopback node");
        let manifest = setting("NOCTIUM_SHIELDED_MINT_TOTALS_MANIFEST_SHA256")?;
        let bundle = artifacts::verify(
            Path::new(&setting("NOCTIUM_SHIELDED_MINT_TOTALS_BUNDLE")?),
            Some(&manifest),
        )?;
        let circuit = IrSource::load(bundle.file(Role::Circuit)?)?;
        let cache = ProofCache::new(
            setting("NOCTIUM_SHIELDED_MINT_TOTALS_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let parameters = cache.parameters(circuit.k()).await?;
        let funded = FundedLedgerTest::connect(&endpoint, &cache).await?;
        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(vec![bundle])?,
            br#"{"state":{}}"#,
            ttl,
            &mut rng,
        )?;
        let operation = target.operation("accumulate", &parameters, ttl)?;
        let (deployed, deployment) = funded.deploy(&target, "accumulate").await?;
        ensure!(deployment.event == ContractEvent::Deploy, "deployment did not finalize");
        let mut current = Some(deployed);
        let domain = HashOutput([3; 32]);
        let other_domain = HashOutput([4; 32]);
        let inputs = |enable_other: bool| BTreeMap::from([
            ("domain".into(), json!({"kind":"bytes", "values":domain.0})),
            ("otherDomain".into(), json!({"kind":"bytes", "values":other_domain.0})),
            ("first".into(), json!("17")),
            ("second".into(), json!("2")),
            ("other".into(), json!("3")),
            ("enableFirst".into(), json!(true)),
            ("enableOther".into(), json!(enable_other)),
        ]);
        let mut receipts = Vec::new();
        for enable_other in [false, true] {
            let proved = operation
                .prepare_call(&mut current, &parameters, inputs(enable_other), &mut rng)?
                .prove(
                    &LocalProver::new(StdRng::from_entropy()),
                    &parameters,
                    1_048_576,
                    futures::future::pending(),
                )
                .await?;
            let Some(ContractAction::Call(call)) = proved.native().actions.get(0) else {
                anyhow::bail!("mint proof omitted its contract call");
            };
            let transcript = call.guaranteed_transcript.as_ref()
                .context("mint call omitted its guaranteed transcript")?;
            let effects = &transcript.effects;
            ensure!(effects.shielded_mints.get(&domain).map(|value| *value) == Some(19),
                "same-domain mint total differs from control");
            ensure!(effects.shielded_mints.get(&other_domain).map(|value| *value)
                == enable_other.then_some(3), "distinct-domain mint total mismatch");
            ensure!(effects.shielded_mints.size() == 1 + usize::from(enable_other),
                "mint transcript has unexpected domains");
            ensure!(effects.unshielded_mints.size() == 0
                && effects.claimed_shielded_spends.size() == 0
                && effects.claimed_shielded_receives.size() == 0,
                "mint transcript has unexpected settlement effects");

            let binding = proved.contract_binding().context("missing checked contract binding")?;
            let (bound, receipt) = funded.finalize(proved.native()).await?;
            ensure!(receipt.event == ContractEvent::Call
                && receipt.contract_address == target.contract_address(),
                "mint receipt has the wrong event or contract");
            ensure!(receipt.contract_state == deployment.contract_state,
                "mint call changed contract state");
            let Transaction::Standard(signed) = native_decode::<crate::funding::SealedTransaction>(bound.bytes())? else {
                anyhow::bail!("mint receipt must identify a standard transaction");
            };
            ensure!(signed.guaranteed_coins.is_none(),
                "synthetic mint produced a shielded offer");
            let intent = signed.intents.get(&CONTRACT_SEGMENT)
                .context("mint transaction omitted contract segment")?;
            ensure!(intent.guaranteed_unshielded_offer.is_none(),
                "synthetic mint produced recipient settlement outputs");
            let Some(ContractAction::Call(signed_call)) = intent.actions.iter_deref().next() else {
                anyhow::bail!("signed mint transaction omitted its call");
            };
            let signed_effects = &signed_call.guaranteed_transcript.as_ref()
                .context("signed mint call omitted its transcript")?.effects;
            ensure!(signed_effects.shielded_mints == effects.shielded_mints
                && signed_effects.unshielded_mints.size() == 0
                && signed_effects.claimed_shielded_spends.size() == 0,
                "funding changed the exact shielded mint effect map");
            current = Some(binding.admit_committed_state(
                &receipt.contract_state,
                bound.expected_state(),
                &receipt.finalized_hash,
                false,
            )?);
            receipts.push(receipt);
        }
        ensure!(receipts[0].transaction_id != receipts[1].transaction_id,
            "control and two-domain call share one transaction");
        println!("{}", json!({
            "bundleManifestSha256": manifest,
            "contractAddress": target.contract_address(),
            "deployment": {"height":deployment.height,"finalizedHash":deployment.finalized_hash},
            "control": {"height":receipts[0].height,"finalizedHash":receipts[0].finalized_hash,
                "transactionId":receipts[0].transaction_id,"domainTotal":"19","otherDomain":null},
            "twoDomain": {"height":receipts[1].height,"finalizedHash":receipts[1].finalized_hash,
                "transactionId":receipts[1].transaction_id,"domainTotal":"19","otherDomainTotal":"3"},
            "settlementOutputs":0,
            "stateUnchanged":true,
        }));
        Ok(())
    })
}
