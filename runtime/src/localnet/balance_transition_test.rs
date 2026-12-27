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
use onchain_runtime::{
    context::QueryContext, error::TranscriptRejected, state::{ContractState, EntryPointBuf},
    vm_error::OnchainProgramError,
};
use rand::{SeedableRng, rngs::StdRng};
use std::{collections::BTreeMap, env, path::Path};
use transient_crypto::{curve::Fr, proofs::Zkir};

fn bytes(value: [u8; 32]) -> Json {
    json!({"kind":"bytes", "values":value})
}

#[test]
#[ignore = "requires pinned balance-transition bundles and a funded development node"]
fn funded_balance_transition_preserves_predicate_but_rejects_stale_exact_read() -> anyhow::Result<()> {
    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let root = setting("NOCTIUM_BALANCE_TRANSITION_BUNDLES")?;
        let mint_pin = setting("NOCTIUM_BALANCE_TRANSITION_MINT_MANIFEST")?;
        let receive_pin = setting("NOCTIUM_BALANCE_TRANSITION_RECEIVE_MANIFEST")?;
        let inspect_pin = setting("NOCTIUM_BALANCE_TRANSITION_INSPECT_MANIFEST")?;
        let load = |entry: &str, pin: &str| {
            artifacts::verify(&Path::new(&root).join(entry), Some(pin))
                .map_err(anyhow::Error::from)
        };
        let mint_bundle = load("mint", &mint_pin)?;
        let receive_bundle = load("acceptMint", &receive_pin)?;
        let inspect_bundle = load("inspect", &inspect_pin)?;
        let mint_plan: crate::Plan = serde_json::from_slice(mint_bundle.file(Role::Plan)?)?;
        let receive_plan: crate::Plan = serde_json::from_slice(receive_bundle.file(Role::Plan)?)?;
        let inspect_plan: crate::Plan = serde_json::from_slice(inspect_bundle.file(Role::Plan)?)?;
        let mint_circuit = IrSource::load(mint_bundle.file(Role::Circuit)?)?;
        let receive_circuit = IrSource::load(receive_bundle.file(Role::Circuit)?)?;
        let inspect_circuit = IrSource::load(inspect_bundle.file(Role::Circuit)?)?;
        let cache = ProofCache::new(
            setting("NOCTIUM_BALANCE_TRANSITION_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let mint_parameters = cache.parameters(mint_circuit.k()).await?;
        let receive_parameters = cache.parameters(receive_circuit.k()).await?;
        let inspect_parameters = cache.parameters(inspect_circuit.k()).await?;
        let funded = FundedLedgerTest::connect(
            &setting("NOCTIUM_BALANCE_TRANSITION_NODE")?, &cache,
        ).await?;
        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let mut target = || -> anyhow::Result<WitnessContractTarget> {
            Ok(WitnessContractTarget::from_state_config(
                ContractBundleSet::new(vec![
                    load("mint", &mint_pin)?, load("acceptMint", &receive_pin)?,
                    load("inspect", &inspect_pin)?,
                ])?,
                br#"{"state":{"recorded":"99"}}"#, ttl, &mut rng,
            )?)
        };
        let issuer = target()?;
        let recipient = target()?;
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
        let color = issuer_address.custom_unshielded_token_type(domain);
        let token = TokenType::Unshielded(color);
        let mut first_receipt = None;
        let mut second_receipt = None;
        let mut prepared_below = None;
        let mut prepared_flip = None;
        let mut prepared_exact = None;

        for amount in [17u64, 1u64] {
            let snapshot = funded.node.sync()?;
            let issuer_state = snapshot.state.contract.get(&issuer_address).context("issuer state")?;
            let recipient_state = snapshot.state.contract.get(&recipient_address).context("recipient state")?;
            let mint_inputs = BTreeMap::from([
                ("domain".into(), bytes(domain.0)),
                ("amount".into(), json!(amount.to_string())),
                ("recipient".into(), bytes(recipient_address.0.0)),
            ]);
            let receive_inputs = BTreeMap::from([
                ("color".into(), bytes(color.0.0)),
                ("amount".into(), json!(amount.to_string())),
            ]);
            let minted = crate::prepare(&mint_plan, &mint_inputs, &issuer_state.data,
                &snapshot.state.parameters, issuer_address)?;
            let received = crate::prepare(&receive_plan, &receive_inputs, &recipient_state.data,
                &snapshot.state.parameters, recipient_address)?;
            ensure!(crate::check(&minted, &mint_circuit)? == minted.activity_schedule
                && crate::check(&received, &receive_circuit)? == received.activity_schedule,
                "mint or receive relation did not check");
            let calls = [
                CheckedNativeCall {
                    execution: &minted, circuit: &mint_circuit,
                    initial_context: QueryContext::new(issuer_state.data.clone(), issuer_address),
                    entry_point: EntryPointBuf(b"mint".to_vec()),
                    communication_commitment_rand: Fr::from(53u64),
                },
                CheckedNativeCall {
                    execution: &received, circuit: &receive_circuit,
                    initial_context: QueryContext::new(recipient_state.data.clone(), recipient_address),
                    entry_point: EntryPointBuf(b"acceptMint".to_vec()),
                    communication_commitment_rand: Fr::from(101u64),
                },
            ];
            let intent = assemble_checked_calls(&calls, &snapshot.state.parameters, ttl,
                &mut StdRng::from_entropy())?;
            let selections = [
                CompositionMaterial { bundle: &mint_bundle, parameters: &mint_parameters },
                CompositionMaterial { bundle: &receive_bundle, parameters: &receive_parameters },
            ];
            let proved = PreparedComposition::from_intent(intent, &snapshot.state, &selections)?
                .prove_locally(StdRng::from_entropy(), pending()).await?;
            let (bound, receipt) = funded.finalize(proved.native()).await?;
            bound.check_receipt(&receipt)?;
            let after: ContractState<Db> = native_decode(receipt.secondary_states
                .get(recipient.contract_address()).context("recipient receipt state")?)?;
            let expected = if amount == 17 { 17 } else { 18 };
            ensure!(after.balance.get(&token).map(|value| *value) == Some(expected),
                "recipient balance did not change to {expected}");
            if amount == 17 {
                first_receipt = Some(receipt);
                let after_snapshot = funded.node.sync()?;
                let after_state = after_snapshot.state.contract.get(&recipient_address)
                    .context("recipient state after first mint")?;
                let prepare_read = |limit: u128, read_exact: bool| -> anyhow::Result<crate::Execution> {
                    let mut context = QueryContext::new(after_state.data.clone(), recipient_address);
                    context.call_context.balance = after_state.balance.clone();
                    let inputs = BTreeMap::from([
                        ("color".into(), bytes(color.0.0)),
                        ("isUnshielded".into(), json!(true)),
                        ("limit".into(), json!(limit.to_string())),
                        ("enabled".into(), json!(true)),
                        ("readExact".into(), json!(read_exact)),
                    ]);
                    let execution = crate::prepare_with_context(&inspect_plan, &inputs, context,
                        &after_snapshot.state.parameters)?;
                    ensure!(crate::check(&execution, &inspect_circuit)? == execution.activity_schedule,
                        "prepared balance relation did not check");
                    Ok(execution)
                };
                prepared_below = Some(prepare_read(20, false)?);
                prepared_flip = Some(prepare_read(18, false)?);
                prepared_exact = Some(prepare_read(20, true)?);
            } else {
                second_receipt = Some(receipt);
            }
        }

        let snapshot = funded.node.sync()?;
        let recipient_state = snapshot.state.contract.get(&recipient_address).context("recipient state")?;
        let mut current = QueryContext::new(recipient_state.data.clone(), recipient_address);
        current.call_context.balance = recipient_state.balance.clone();
        let cost = &snapshot.state.parameters.cost_model.runtime_cost_model;
        ensure!(current.query(&prepared_below.context("missing prepared predicate")?.program,
            None, cost).is_ok(), "unchanged predicate truth rejected");
        for (case, prepared) in [("a flipped predicate", prepared_flip), ("a stale amount", prepared_exact)] {
            let stale = prepared.with_context(|| format!("{case} was not prepared"))?;
            let refusal = current.query(&stale.program, None, cost).err()
                .with_context(|| format!("the ledger accepted {case}"))?;
            ensure!(matches!(refusal,
                TranscriptRejected::Execution(OnchainProgramError::ReadMismatch { .. })),
                "the ledger refused {case} for another reason: {refusal:?}");
        }

        let inputs = BTreeMap::from([
            ("color".into(), bytes(color.0.0)),
            ("isUnshielded".into(), json!(true)),
            ("limit".into(), json!(20u128.to_string())),
            ("enabled".into(), json!(true)),
            ("readExact".into(), json!(true)),
        ]);
        let fresh = crate::prepare_with_context(&inspect_plan, &inputs, current.clone(),
            &snapshot.state.parameters)?;
        ensure!(fresh.returns_json()["exactAmount"] == json!("18")
            && fresh.returns_json()["belowLimit"] == json!(true),
            "fresh balance call returned the wrong value");
        ensure!(crate::check(&fresh, &inspect_circuit)? == fresh.activity_schedule,
            "fresh balance relation did not check");
        let call = CheckedNativeCall {
            execution: &fresh, circuit: &inspect_circuit,
            initial_context: current,
            entry_point: EntryPointBuf(b"inspect".to_vec()),
            communication_commitment_rand: Fr::from(151u64),
        };
        let intent = assemble_checked_calls(&[call], &snapshot.state.parameters, ttl,
            &mut StdRng::from_entropy())?;
        let selection = [CompositionMaterial {
            bundle: &inspect_bundle, parameters: &inspect_parameters,
        }];
        let proved = PreparedComposition::from_intent(intent, &snapshot.state, &selection)?
            .prove_locally(StdRng::from_entropy(), pending()).await?;
        let (bound, receipt) = funded.finalize(proved.native()).await?;
        bound.check_receipt(&receipt)?;
        let finalized: ContractState<Db> = native_decode(&receipt.contract_state)?;
        ensure!(finalized.data == fresh.after.state
            && finalized.balance.get(&token).map(|value| *value) == Some(18),
            "finalized read state differs from the checked execution");
        let recorded = stored_cell(&inspect_plan, &finalized.data, "recorded")?;
        ensure!(recorded == json!("18"), "the call recorded {recorded}");
        let first = first_receipt.context("first mint receipt missing")?;
        let second = second_receipt.context("second mint receipt missing")?;
        println!("{}", json!({
            "mintManifestSha256": mint_pin,
            "receiveManifestSha256": receive_pin,
            "inspectManifestSha256": inspect_pin,
            "issuerDeploymentHeight": issuer_deployment.height,
            "recipientDeploymentHeight": recipient_deployment.height,
            "recipientAddress": recipient.contract_address(),
            "color": hex::encode(color.0.0),
            "firstMint": {"height": first.height, "finalizedHash": first.finalized_hash,
                "transactionId": first.transaction_id},
            "secondMint": {"height": second.height, "finalizedHash": second.finalized_hash,
                "transactionId": second.transaction_id},
            "secondBalance": "18",
            "staleExactRejectedAtNativeQuery": true,
            "flippedPredicateRejectedAtNativeQuery": true,
            "unchangedPredicateAcceptedAtNativeQuery": true,
            "admittedCall": {"height": receipt.height,
                "finalizedHash": receipt.finalized_hash,
                "transactionId": receipt.transaction_id},
            "recordedAfterCall": recorded,
        }));
        Ok(())
    })
}
