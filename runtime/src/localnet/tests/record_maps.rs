#[test]
#[ignore = "requires the authenticated RootFixedByteRecordValuedMap bundle and the funded development node"]
fn root_fixed_byte_record_valued_map_finalizes_on_funded_ledger() -> anyhow::Result<()> {
    use crate::{
        artifacts::{self, ContractBundleSet, Role},
        load_circuit,
        proof::WitnessContractTarget,
    };
    use anyhow::{Context, ensure};
    use base_crypto::{
        fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom},
        hash::HashOutput,
    };
    use coin_structure::contract::ContractAddress;
    use onchain_runtime::state::{ContractState, StateValue};
    use rand::{SeedableRng, rngs::StdRng};
    use sha2::{Digest, Sha256};
    use std::{collections::BTreeMap, env, path::Path};
    use transient_crypto::proofs::Zkir;

    futures::executor::block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let path = setting("NOCTIUM_ROOT_RECORD_MAP_BUNDLE")?;
        let manifest = setting("NOCTIUM_ROOT_RECORD_MAP_MANIFEST")?;
        let bundle = artifacts::verify(Path::new(&path), Some(&manifest))?;
        let plan: crate::Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
        let circuit = load_circuit(bundle.file(Role::Circuit)?)?;
        let cache = ProofCache::new(
            setting("NOCTIUM_ROOT_RECORD_MAP_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded = FundedLedgerTest::connect(&setting("NOCTIUM_ROOT_RECORD_MAP_NODE")?, &cache)
            .await
            .context("connect funded development node and admit DUST material")?;
        let parameters = cache
            .parameters(circuit.k())
            .await
            .with_context(|| format!("load root Map k{} parameters", circuit.k()))?;
        let snapshot = funded
            .node
            .sync()
            .context("replay finalized localnet ledger")?;
        let ttl = snapshot.block.tblock.to_secs() + 1800;
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(vec![bundle])?,
            br#"{"state":{}}"#,
            ttl,
            &mut StdRng::from_entropy(),
        )?;
        let address = ContractAddress(HashOutput(
            hex::decode(target.contract_address())?
                .try_into()
                .map_err(|_| anyhow::anyhow!("invalid fixture address"))?,
        ));
        let update = target.operation("update", &parameters, ttl)?;
        let (state, deployment) = funded.deploy(&target, "update").await?;
        let initial: ContractState<Db> = native_decode(&deployment.contract_state)?;
        let bytes = |value: &[u8]| json!({"kind":"bytes", "values":value});
        let mut last = [3u8; 33];
        last[32] = 4;
        let mut inputs = BTreeMap::from([
            ("tag".into(), bytes(&[7])),
            ("firstId".into(), bytes(&[3; 33])),
            ("lateId".into(), bytes(&last)),
            ("firstReceiptLabel".into(), bytes(&[11])),
            ("firstReceiptDigest".into(), bytes(&[21; 33])),
            ("lateReceiptLabel".into(), bytes(&[12])),
            ("lateReceiptDigest".into(), bytes(&[22; 33])),
            ("firstAccount".into(), bytes(&[5; 32])),
            ("lateAccount".into(), bytes(&[6; 32])),
            ("firstProfileLabel".into(), bytes(&[31])),
            ("firstProfileDigest".into(), bytes(&[41; 33])),
            ("lateProfileLabel".into(), bytes(&[32])),
            ("lateProfileDigest".into(), bytes(&[42; 33])),
        ]);
        let execution = crate::prepare(
            &plan,
            &inputs,
            &initial.data,
            &snapshot.state.parameters,
            address,
        )?;
        crate::check(&execution, &circuit)?;
        let returns = execution.returns_json();
        ensure!(
            returns
                == BTreeMap::from([
                    ("first".into(), json!(true)),
                    ("late".into(), json!(true)),
                    ("firstStoredLabel".into(), bytes(&[11])),
                    ("firstStoredDigest".into(), bytes(&[21; 33])),
                    ("lateStoredLabel".into(), bytes(&[12])),
                    ("lateStoredDigest".into(), bytes(&[22; 33])),
                    ("firstRemaining".into(), json!(false)),
                    ("lateRemaining".into(), json!(true)),
                    ("retainedLabel".into(), bytes(&[12])),
                    ("retainedDigest".into(), bytes(&[22; 33])),
                    ("firstProfile".into(), json!(true)),
                    ("lateProfile".into(), json!(true)),
                    ("firstProfileStoredLabel".into(), bytes(&[31])),
                    ("firstProfileStoredDigest".into(), bytes(&[41; 33])),
                    ("lateProfileStoredLabel".into(), bytes(&[32])),
                    ("lateProfileStoredDigest".into(), bytes(&[42; 33])),
                    ("firstProfileRemaining".into(), json!(false)),
                    ("lateProfileRemaining".into(), json!(true)),
                    ("retainedProfileLabel".into(), bytes(&[32])),
                    ("retainedProfileDigest".into(), bytes(&[42; 33])),
                ]),
            "root record-valued Map returned a different lifecycle"
        );
        let late = inputs.insert("lateId".into(), bytes(&last[..32]));
        let mut refusals = crate::refusal::Refusals::default();
        refusals.add(
            "a key of 32 bytes instead of 33",
            crate::prepare(
                &plan,
                &inputs,
                &initial.data,
                &snapshot.state.parameters,
                address,
            ),
            "invalid input 'lateId': byte input length mismatch",
        );
        inputs.insert("lateId".into(), late.context("missing retained key input")?);
        let call = funded
            .call(&update, &mut Some(state), &parameters, inputs)
            .await?;
        let observed: ContractState<Db> = native_decode(&call.contract_state)?;
        ensure!(
            observed.data == execution.after.state,
            "finalized state differs from preparation"
        );
        let StateValue::Array(slots) = observed.data.get_ref() else {
            anyhow::bail!("expected root state slots");
        };
        let (Some(StateValue::Map(receipts)), Some(StateValue::Map(profiles))) =
            (slots.get(0), slots.get(1))
        else {
            anyhow::bail!("expected both root record-valued Maps");
        };
        // The Lean evaluator reaches these two associations for the same inputs.
        let aligned = |parts: &[&[u8]]| {
            AlignedValue::new(
                FabValue(parts.iter().map(|part| ValueAtom::from(*part)).collect()),
                Alignment::concat(
                    &parts
                        .iter()
                        .map(|part| {
                            Alignment::singleton(AlignmentAtom::Bytes {
                                length: part.len() as u32,
                            })
                        })
                        .collect::<Vec<_>>(),
                ),
            )
            .context("invalid expected record alignment")
        };
        let atoms = |value: &AlignedValue| {
            value
                .value
                .0
                .iter()
                .map(|atom| hex::encode(&atom.0))
                .collect()
        };
        let mut finalized = BTreeMap::new();
        for (name, map, key, value) in [
            (
                "receipts",
                receipts,
                aligned(&[&[7], &last])?,
                aligned(&[&[12], &[22; 33]])?,
            ),
            (
                "profiles",
                profiles,
                aligned(&[&[6; 32]])?,
                aligned(&[&[32], &[42; 33]])?,
            ),
        ] {
            let [item] = map
                .iter()
                .collect::<Vec<_>>()
                .try_into()
                .map_err(|entries: Vec<_>| {
                    anyhow::anyhow!("{name} holds {} entries", entries.len())
                })?;
            let (actual_key, entry) = &*item;
            let StateValue::Cell(cell) = &**entry else {
                anyhow::bail!("{name} does not hold a record");
            };
            ensure!(
                **actual_key == key && **cell == value,
                "finalized {name} lost the exact key or record value"
            );
            let shown: [Vec<String>; 2] = [atoms(actual_key), atoms(cell)];
            finalized.insert(name, json!({"key": shown[0], "value": shown[1]}));
        }
        let receipt = |value: &FinalizedReceipt| {
            json!({
                "height": value.height, "blockHash": value.block_hash,
                "finalizedHeight": value.finalized_height, "finalizedHash": value.finalized_hash,
                "transactionId": value.transaction_id, "extrinsicHash": value.extrinsic_hash,
                "extrinsicIndex": value.extrinsic_index,
            })
        };
        println!(
            "{}",
            json!({
                "manifestSha256": manifest,
                "k": circuit.k(),
                "contractAddress": target.contract_address(),
                "deploy": receipt(&deployment),
                "call": receipt(&call),
                "returns": returns,
                "stateSha256": hex::encode(Sha256::digest(&call.contract_state)),
                "stateBytes": call.contract_state.len(),
                "finalizedMaps": finalized,
                "exactLateByteKeyAndRecordValue": true,
                "refused": refusals.reasons(),
            })
        );
        Ok(())
    })
}
