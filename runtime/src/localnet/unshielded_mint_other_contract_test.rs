use super::*;
use crate::{
    artifacts::{self, ContractBundleSet, Role},
    assembly::{CheckedNativeCall, assemble_checked_calls},
    proof::{CompositionMaterial, PreparedComposition, WitnessContractTarget},
    zkir::IrSource,
};
use anyhow::{Context, ensure};
use coin_structure::{coin::TokenType, contract::ContractAddress};
use futures::{executor::block_on, future::pending};
use ledger::{
    error::{EffectsCheckError, MalformedTransaction},
    structure::{ContractAction, StandardTransaction, Transaction},
    verify::WellFormedStrictness,
};
use onchain_runtime::{context::QueryContext, state::{ContractState, EntryPointBuf}};
use rand::{SeedableRng, rngs::StdRng};
use std::{collections::BTreeMap, env, path::Path};
use transient_crypto::{curve::Fr, proofs::Zkir};

fn bytes(value: [u8; 32]) -> Json {
    json!({"kind":"bytes", "values":value})
}

#[test]
#[ignore = "requires two pinned recipient-mint bundles and a funded development node"]
fn funded_mint_to_second_contract_settles_both_balances() -> anyhow::Result<()> {
    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let bundle_root = setting("NOCTIUM_OTHER_CONTRACT_MINT_BUNDLES")?;
        let mint_pin = setting("NOCTIUM_OTHER_CONTRACT_MINT_MANIFEST")?;
        let receive_pin = setting("NOCTIUM_OTHER_CONTRACT_RECEIVE_MANIFEST")?;
        let load_bundle = |entry: &str, pin: &str| {
            artifacts::verify(&Path::new(&bundle_root).join(entry), Some(pin))
                .map_err(anyhow::Error::from)
        };
        let mint_bundle = load_bundle("mint", &mint_pin)?;
        let receive_bundle = load_bundle("acceptMint", &receive_pin)?;
        let mint_plan: crate::Plan = serde_json::from_slice(mint_bundle.file(Role::Plan)?)?;
        let receive_plan: crate::Plan = serde_json::from_slice(receive_bundle.file(Role::Plan)?)?;
        let mint_circuit = IrSource::load(mint_bundle.file(Role::Circuit)?)?;
        let receive_circuit = IrSource::load(receive_bundle.file(Role::Circuit)?)?;
        let cache = ProofCache::new(
            setting("NOCTIUM_OTHER_CONTRACT_MINT_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let mint_parameters = cache.parameters(mint_circuit.k()).await?;
        let receive_parameters = cache.parameters(receive_circuit.k()).await?;
        let funded = FundedLedgerTest::connect(
            &setting("NOCTIUM_OTHER_CONTRACT_MINT_NODE")?, &cache,
        ).await?;
        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let mut make_target = || -> anyhow::Result<WitnessContractTarget> {
            Ok(WitnessContractTarget::from_state_config(
                ContractBundleSet::new(vec![
                    load_bundle("mint", &mint_pin)?,
                    load_bundle("acceptMint", &receive_pin)?,
                ])?,
                br#"{"state":{}}"#,
                ttl,
                &mut rng,
            )?)
        };
        let issuer = make_target()?;
        let recipient = make_target()?;
        ensure!(issuer.contract_address() != recipient.contract_address(), "contracts share an address");
        let (_, issuer_deployment) = funded.deploy(&issuer, "mint").await?;
        let (_, recipient_deployment) = funded.deploy(&recipient, "acceptMint").await?;
        let address = |target: &WitnessContractTarget| -> anyhow::Result<ContractAddress> {
            let raw: [u8; 32] = hex::decode(target.contract_address())?
                .try_into().map_err(|_| anyhow::anyhow!("contract address length"))?;
            Ok(ContractAddress(HashOutput(raw)))
        };
        let issuer_address = address(&issuer)?;
        let recipient_address = address(&recipient)?;
        let domain = HashOutput(std::array::from_fn(|index| (index + 1) as u8));
        let amount = 7u64;
        let color = issuer_address.custom_unshielded_token_type(domain);
        let token = TokenType::Unshielded(color);
        let snapshot = funded.node.sync()?;
        let issuer_before = snapshot.state.contract.get(&issuer_address).context("issuer state")?;
        let recipient_before = snapshot.state.contract.get(&recipient_address).context("recipient state")?;
        ensure!(issuer_before.balance.get(&token).is_none()
            && recipient_before.balance.get(&token).is_none(),
            "fresh contracts already hold the minted color");
        let mint_inputs = |destination: [u8; 32]| BTreeMap::from([
            ("domain".into(), bytes(domain.0)),
            ("amount".into(), json!(amount.to_string())),
            ("isContract".into(), json!(true)),
            ("recipient".into(), bytes(destination)),
            ("enabled".into(), json!(true)),
        ]);
        let receive_inputs = BTreeMap::from([
            ("color".into(), bytes(color.0.0)),
            ("amount".into(), json!(amount.to_string())),
            ("enabled".into(), json!(true)),
        ]);
        let assemble = |destination: [u8; 32]| -> anyhow::Result<_> {
            let issuer_data = issuer_before.data.clone();
            let recipient_data = recipient_before.data.clone();
            let minted = crate::prepare(
                &mint_plan, &mint_inputs(destination), &issuer_data,
                &snapshot.state.parameters, issuer_address,
            )?;
            ensure!(crate::check(&minted, &mint_circuit)? == minted.activity_schedule,
                "issuer relation did not check");
            ensure!(minted.returns_json()["color"] == bytes(color.0.0),
                "issuer returned the wrong color");
            let received = crate::prepare(
                &receive_plan, &receive_inputs, &recipient_data,
                &snapshot.state.parameters, recipient_address,
            )?;
            ensure!(crate::check(&received, &receive_circuit)? == received.activity_schedule,
                "recipient relation did not check");
            ensure!(minted.after.effects.unshielded_mints.get(&domain).map(|value| *value) == Some(amount),
                "issuer domain total differs");
            ensure!(minted.after.effects.claimed_unshielded_spends.size() == 1
                && minted.after.effects.unshielded_inputs.size() == 0,
                "issuer settlement shape differs");
            ensure!(received.after.effects.unshielded_inputs.get(&token).map(|value| *value)
                == Some(u128::from(amount)), "recipient input differs");
            let calls = [
                CheckedNativeCall {
                    execution: &minted, circuit: &mint_circuit,
                    initial_context: QueryContext::new(issuer_data, issuer_address),
                    entry_point: EntryPointBuf(b"mint".to_vec()),
                    communication_commitment_rand: Fr::from(53u64),
                },
                CheckedNativeCall {
                    execution: &received, circuit: &receive_circuit,
                    initial_context: QueryContext::new(recipient_data, recipient_address),
                    entry_point: EntryPointBuf(b"acceptMint".to_vec()),
                    communication_commitment_rand: Fr::from(101u64),
                },
            ];
            Ok(assemble_checked_calls(&calls, &snapshot.state.parameters, ttl, &mut StdRng::from_entropy())?)
        };
        let selections = [
            CompositionMaterial { bundle: &mint_bundle, parameters: &mint_parameters },
            CompositionMaterial { bundle: &receive_bundle, parameters: &receive_parameters },
        ];
        let wrong_destination = [41u8; 32];
        let wrong = PreparedComposition::from_intent(
            assemble(wrong_destination)?, &snapshot.state, &selections,
        )?.prove_locally(StdRng::from_entropy(), pending()).await?;
        let wrong_tx = Transaction::Standard(StandardTransaction {
            network_id: snapshot.state.network_id.clone(),
            binding_randomness: wrong.native().binding_commitment,
            intents: [(crate::funding::CONTRACT_SEGMENT, wrong.native().clone())].into_iter().collect(),
            guaranteed_coins: None,
            fallible_coins: Default::default(),
        });
        let mut strictness = WellFormedStrictness::default();
        strictness.enforce_balancing = false;
        let wrong_error = wrong_tx.seal(StdRng::from_entropy())
            .well_formed(&snapshot.state, strictness, snapshot.block.tblock).err();
        ensure!(matches!(wrong_error,
            Some(MalformedTransaction::EffectsCheckFailure(
                EffectsCheckError::RealUnshieldedSpendsSubsetCheckFailure(_)
            ))), "mismatched destination did not fail the spend claim check: {wrong_error:?}");
        let intended = assemble(recipient_address.0.0)?;
        let proved = PreparedComposition::from_intent(intended, &snapshot.state, &selections)?
            .prove_locally(StdRng::from_entropy(), pending()).await?;
        ensure!(proved.native().actions.len() == 2
            && proved.native().actions.iter_deref().all(|action| matches!(action, ContractAction::Call(_))),
            "proved transaction omitted a call");
        let (bound, receipt) = funded.finalize(proved.native()).await?;
        bound.check_receipt(&receipt)?;
        let issuer_after: ContractState<Db> = native_decode(&receipt.contract_state)?;
        let recipient_bytes = receipt.secondary_states.get(recipient.contract_address())
            .context("finalized recipient state missing")?;
        let recipient_after: ContractState<Db> = native_decode(recipient_bytes)?;
        ensure!(issuer_after.balance.get(&token).is_none(), "issuer received its own mint");
        ensure!(recipient_after.balance.get(&token).map(|value| *value) == Some(u128::from(amount)),
            "recipient balance did not settle");
        ensure!(bound.secondary_states().get(recipient.contract_address()) == Some(recipient_bytes),
            "signed transaction did not bind recipient state");
        println!("{}", json!({
            "issuerBundleManifestSha256": mint_pin,
            "recipientBundleManifestSha256": receive_pin,
            "issuerDeploymentHeight": issuer_deployment.height,
            "recipientDeploymentHeight": recipient_deployment.height,
            "issuerAddress": issuer.contract_address(),
            "recipientAddress": recipient.contract_address(),
            "domain": hex::encode(domain.0),
            "color": hex::encode(color.0.0),
            "amount": amount.to_string(),
            "height": receipt.height,
            "finalizedHash": receipt.finalized_hash,
            "transactionId": receipt.transaction_id,
            "issuerBalance": "0",
            "recipientBalance": amount.to_string(),
            "mismatchedDestinationRejected": true,
            "composedCalls": 2,
        }));
        Ok(())
    })
}
