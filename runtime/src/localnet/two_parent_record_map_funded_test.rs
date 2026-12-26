use super::*;
use crate::{
    artifacts::{self, ContractBundleSet, Role},
    proof::WitnessContractTarget,
    zkir::IrSource,
};
use anyhow::{Context, bail, ensure};
use futures::executor::block_on;
use onchain_runtime::state::ContractState;
use rand::{SeedableRng, rngs::StdRng};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, path::Path};
use transient_crypto::{curve::Fr, proofs::Zkir};

fn bytes(byte: u8) -> Json {
    json!({"kind":"bytes", "values":vec![byte; 32]})
}

fn path(owner: u8, group: u8) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("owner".into(), bytes(owner)),
        ("group".into(), bytes(group)),
    ])
}

fn key(owner: u8, group: u8) -> BTreeMap<String, Json> {
    let mut values = path(owner, group);
    values.insert("active".into(), json!(true));
    values.insert("amount".into(), json!("513"));
    values
}

fn default_inputs(owner: u8, group: u8, enabled: bool) -> BTreeMap<String, Json> {
    let mut values = key(owner, group);
    values.insert("enabled".into(), json!(enabled));
    values
}

fn upsert_inputs(owner: u8, group: u8, code: u16, enabled: bool) -> BTreeMap<String, Json> {
    let mut values = default_inputs(owner, group, enabled);
    values.insert("accepted".into(), json!(true));
    values.insert("code".into(), json!(code.to_string()));
    values
}

fn receipt_record(receipt: &FinalizedReceipt) -> Json {
    json!({
        "height": receipt.height,
        "finalizedHeight": receipt.finalized_height,
        "finalizedHash": receipt.finalized_hash,
        "transactionId": receipt.transaction_id,
        "stateBytes": receipt.contract_state.len(),
        "stateSha256": hex::encode(Sha256::digest(&receipt.contract_state)),
    })
}

#[test]
#[ignore = "requires authenticated TwoParentRecordMap bundles and the owned funded development node"]
fn two_parent_record_defaults_finalize_without_changing_siblings() -> anyhow::Result<()> {
    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let endpoint = setting("NOCTIUM_TWO_PARENT_RECORD_FUNDED_NODE")?;
        let directory = setting("NOCTIUM_TWO_PARENT_RECORD_FUNDED_BUNDLES")?;
        let pins: BTreeMap<String, String> =
            serde_json::from_str(&setting("NOCTIUM_TWO_PARENT_RECORD_FUNDED_MANIFESTS")?)?;
        let entries = ["setup", "defaultMemo", "upsert", "inspect"];
        let mut bundles = Vec::with_capacity(entries.len());
        let mut degrees = BTreeMap::new();
        let mut plans = BTreeMap::new();
        let mut circuits = BTreeMap::new();
        let mut artifact_sha = BTreeMap::new();
        for entry in entries {
            let pin = pins
                .get(entry)
                .with_context(|| format!("missing {entry} manifest pin"))?;
            let bundle = artifacts::verify(&Path::new(&directory).join(entry), Some(pin))?;
            let plan_bytes = bundle.file(Role::Plan)?;
            let circuit_bytes = bundle.file(Role::Circuit)?;
            let plan: crate::Plan = serde_json::from_slice(plan_bytes)?;
            ensure!(
                plan.entrypoint == entry,
                "wrong TwoParentRecordMap entrypoint bundle"
            );
            let circuit = IrSource::load(circuit_bytes)?;
            degrees.insert(entry.to_owned(), circuit.k());
            artifact_sha.insert(
                entry.to_owned(),
                json!({
                    "plan":hex::encode(Sha256::digest(plan_bytes)),
                    "relation":hex::encode(Sha256::digest(circuit_bytes)),
                }),
            );
            plans.insert(entry.to_owned(), plan);
            circuits.insert(entry.to_owned(), circuit);
            bundles.push(bundle);
        }

        let cache = ProofCache::new(
            setting("NOCTIUM_TWO_PARENT_RECORD_FUNDED_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded = FundedLedgerTest::connect(&endpoint, &cache).await?;
        let mut parameters = BTreeMap::new();
        for entry in entries {
            parameters.insert(entry, cache.parameters(degrees[entry]).await?);
        }
        let ttl = funded
            .node
            .sync()?
            .block
            .tblock
            .to_secs()
            .checked_add(1800)
            .context("funded replay TTL overflow")?;
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(bundles)?,
            br#"{"state":{"memos":[]}}"#,
            ttl,
            &mut StdRng::from_entropy(),
        )?;
        let mut operations = BTreeMap::new();
        for entry in entries {
            operations.insert(entry, target.operation(entry, &parameters[entry], ttl)?);
        }
        let address = ContractAddress(HashOutput(
            hex::decode(target.contract_address())?
                .try_into()
                .map_err(|_| anyhow::anyhow!("invalid contract address"))?,
        ));
        let mut model_state = crate::create_state(
            &plans["setup"],
            &BTreeMap::from([("memos".into(), json!([]))]),
        )?;
        let (deployed, deployment) = funded.deploy(&target, "setup").await?;
        let mut current = Some(deployed);
        let decoded: ContractState<Db> = native_decode(&deployment.contract_state)?;
        ensure!(
            deployment.contract_address == target.contract_address()
                && decoded.data.get_ref() == model_state.get_ref(),
            "deployment did not finalize the empty record Map"
        );

        let mut steps = Vec::new();
        for (owner, group) in [(1, 10), (1, 11), (2, 10)] {
            steps.push((
                "setup",
                path(owner, group),
                BTreeMap::<String, Json>::new(),
                false,
            ));
        }
        for (owner, group, code) in [(1, 11, 22), (2, 10, 99)] {
            steps.push((
                "upsert",
                upsert_inputs(owner, group, code, true),
                BTreeMap::from([
                    ("presentBefore".into(), json!(false)),
                    ("presentAfter".into(), json!(true)),
                ]),
                false,
            ));
        }
        steps.push((
            "defaultMemo",
            default_inputs(1, 10, false),
            BTreeMap::from([
                ("presentBefore".into(), json!(false)),
                ("presentAfter".into(), json!(false)),
            ]),
            true,
        ));
        steps.push((
            "upsert",
            upsert_inputs(1, 10, 41, false),
            BTreeMap::from([
                ("presentBefore".into(), json!(false)),
                ("presentAfter".into(), json!(false)),
            ]),
            true,
        ));
        steps.push((
            "defaultMemo",
            default_inputs(1, 10, true),
            BTreeMap::from([
                ("presentBefore".into(), json!(false)),
                ("presentAfter".into(), json!(true)),
            ]),
            false,
        ));
        steps.push((
            "upsert",
            upsert_inputs(1, 10, 41, true),
            BTreeMap::from([
                ("presentBefore".into(), json!(true)),
                ("presentAfter".into(), json!(true)),
            ]),
            false,
        ));

        let mut calls = Vec::with_capacity(steps.len());
        let mut prior_state = deployment.contract_state.clone();
        for (entry, inputs, expected_returns, unchanged) in steps {
            let snapshot = funded.node.sync()?;
            let execution = crate::prepare(
                &plans[entry],
                &inputs,
                &model_state,
                &snapshot.state.parameters,
                address,
            )?;
            ensure!(
                crate::check(&execution, &circuits[entry])? == execution.activity_schedule,
                "native TwoParentRecordMap {entry} relation did not check"
            );
            ensure!(
                execution.returns_json() == expected_returns,
                "native TwoParentRecordMap {entry} returns differ from expectations"
            );
            let (bound, receipt) = funded
                .call_with_bound(&operations[entry], &mut current, &parameters[entry], inputs)
                .await?;
            bound.check_receipt(&receipt)?;
            ensure!(
                receipt.chain.genesis == DEVELOPMENT_GENESIS
                    && receipt.contract_address == target.contract_address()
                    && receipt.contract_state == bound.expected_state(),
                "finalized record Map receipt has wrong chain, contract or state bytes"
            );
            let finalized: ContractState<Db> = native_decode(&receipt.contract_state)?;
            ensure!(
                finalized.data.get_ref() == execution.after.state.get_ref(),
                "finalized state differs from checked native execution"
            );
            if unchanged {
                ensure!(
                    prior_state == receipt.contract_state,
                    "inactive branch changed finalized contract state"
                );
            }
            prior_state = receipt.contract_state.clone();
            let mut record = receipt_record(&receipt);
            record["entrypoint"] = json!(entry);
            record["checkedReturns"] = json!(execution.returns_json());
            calls.push(record);
            model_state = execution.after.state;
            if entry == "defaultMemo" && !unchanged {
                let selected = crate::prepare(
                    &plans["inspect"],
                    &key(1, 10),
                    &model_state,
                    &snapshot.state.parameters,
                    address,
                )?;
                ensure!(
                    crate::check(&selected, &circuits["inspect"])? == selected.activity_schedule
                        && selected.returns_json()
                            == BTreeMap::from([
                                ("present".into(), json!(true)),
                                ("storedAccepted".into(), json!(false)),
                                ("storedCode".into(), json!("0")),
                            ]),
                    "finalized default is not the typed false/zero record"
                );
            }
        }

        let snapshot = funded.node.sync()?;
        let inspect = |owner, group, accepted, code: u16| -> anyhow::Result<()> {
            let execution = crate::prepare(
                &plans["inspect"],
                &key(owner, group),
                &model_state,
                &snapshot.state.parameters,
                address,
            )?;
            ensure!(
                crate::check(&execution, &circuits["inspect"])? == execution.activity_schedule,
                "typed inspect relation failed"
            );
            ensure!(
                execution.returns_json()
                    == BTreeMap::from([
                        ("present".into(), json!(true)),
                        ("storedAccepted".into(), json!(accepted)),
                        ("storedCode".into(), json!(code.to_string())),
                    ]),
                "finalized typed record value differs from expectation"
            );
            ensure!(
                execution.after.state.get_ref() == model_state.get_ref(),
                "inspect changed the finalized state"
            );
            Ok(())
        };
        inspect(1, 10, true, 41)?;
        inspect(1, 11, true, 22)?;
        inspect(2, 10, true, 99)?;

        let prepare = |entry: &str, owner, group| {
            let inputs = match entry {
                "upsert" => upsert_inputs(owner, group, 41, true),
                _ => default_inputs(owner, group, true),
            };
            crate::prepare(
                &plans[entry],
                &inputs,
                &model_state,
                &snapshot.state.parameters,
                address,
            )
        };
        let mut refusals = crate::refusal::Refusals::default();
        for entry in ["defaultMemo", "upsert"] {
            prepare(entry, 1, 10).with_context(|| format!("{entry} below existing parents"))?;
            for (parent, owner, group) in [("owner", 3, 10), ("group", 1, 12)] {
                refusals.add(
                    &format!("{entry} below a missing {parent}"),
                    prepare(entry, owner, group),
                    "native map membership query rejected",
                );
            }
        }
        let mut altered = crate::prepare(
            &plans["inspect"],
            &key(1, 10),
            &model_state,
            &snapshot.state.parameters,
            address,
        )?;
        altered.preimage.check(&circuits["inspect"])?;
        let mut codes: Vec<_> = altered
            .preimage
            .public_transcript_outputs
            .iter_mut()
            .filter(|value| **value == Fr::from(41u64))
            .collect();
        let [code] = codes.as_mut_slice() else {
            bail!("the stored code 41 is not in exactly one public field");
        };
        **code = Fr::from(42u64);
        refusals.add(
            "an altered typed code",
            altered.preimage.check(&circuits["inspect"]),
            "Public transcript input mismatch",
        );

        println!(
            "{}",
            json!({
                "contractAddress": target.contract_address(),
                "genesis": funded.node.policy.genesis,
                "bundleManifestSha256": pins,
                "artifactSha256": artifact_sha,
                "k": degrees,
                "deployment": receipt_record(&deployment),
                "calls": calls,
                "selectedFinal": {"accepted":true,"code":41},
                "siblingValues": [[1,11,true,22],[2,10,true,99]],
                "refused": refusals.reasons(),
            })
        );
        Ok(())
    })
}
