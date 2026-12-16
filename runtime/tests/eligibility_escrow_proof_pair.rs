#![cfg(feature = "zkir-321")]

//! Two independently prepared operations in one checked native intent.
use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    Db, Execution, Plan,
    assembly::{CheckedNativeCall, assemble_checked_calls},
    check, create_state, field_decimal, prepare,
    zkir::IrSource,
};
use onchain_runtime::{
    context::QueryContext,
    state::{ChargedState, EntryPointBuf},
    transcript::Transcript,
};
use rand::rngs::OsRng;
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::{curve::Fr, hash::transient_hash, repr::FieldRepr};

fn serialized_hex(value: &impl serialize::Serializable) -> anyhow::Result<String> {
    let mut bytes = Vec::new();
    serialize::Serializable::serialize(value, &mut bytes)?;
    Ok(hex::encode(bytes))
}

fn metadata(part: &Transcript<Db>) -> anyhow::Result<serde_json::Value> {
    Ok(json!({
        "operationCount": part.program.len(),
        "computeTime": part.gas.compute_time.into_picoseconds(),
        "readTime": part.gas.read_time.into_picoseconds(),
        "bytesWritten": part.gas.bytes_written,
        "bytesDeleted": part.gas.bytes_deleted,
        "effects": serialized_hex(&part.effects)?,
    }))
}

fn bytes(value: &[u8; 32]) -> serde_json::Value {
    json!({"kind":"bytes", "values": value.as_slice()})
}

#[test]
#[ignore = "requires fresh pair artifacts and official K8/K9 SRS files"]
fn eligibility_registry_and_vault_proofs_bind_one_intent() -> anyhow::Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_ELIGIBILITY_PAIR_DIR")?);
    let load = |name: &str| -> anyhow::Result<(Plan, IrSource)> {
        let plan_bytes = fs::read(directory.join(format!("{name}.impact.json")))?;
        let circuit_bytes = fs::read(directory.join(format!("{name}.zkir")))?;
        let (plan_sha, circuit_sha) = match name {
            "EligibilityRegistry.authorize" => (
                "963d5b97685e56b046fad1a0dfe2b68d802f0e9637a931da15e63998041b9b78",
                "ff0d31391cd834d439147235444ebaa6a84cb5511b2af87528c04eaf03ce0c0a",
            ),
            "EscrowVault.release" => (
                "776c5a1ebe4d256024b17ef4cdd58bffd1b6ffda638d4b86c4708270830c5b76",
                "d087876748058e6882cf76cc22e790bfc15fbd93db4bb20f195d78cfcbd12b6a",
            ),
            _ => anyhow::bail!("unexpected entrypoint"),
        };
        anyhow::ensure!(hex::encode(Sha256::digest(&plan_bytes)) == plan_sha);
        anyhow::ensure!(hex::encode(Sha256::digest(&circuit_bytes)) == circuit_sha);
        let plan = serde_json::from_slice(&plan_bytes)?;
        let circuit = IrSource::load(circuit_bytes.as_slice())?;
        Ok((plan, circuit))
    };
    let (registry_plan, registry_circuit) = load("EligibilityRegistry.authorize")?;
    let (vault_plan, vault_circuit) = load("EscrowVault.release")?;
    assert_eq!(registry_plan.entrypoint, "authorize");
    assert_eq!(vault_plan.entrypoint, "release");
    // Distinct bytes expose byte-order and limb-order errors in the public claim.
    let registry = ContractAddress(HashOutput(std::array::from_fn(|i| i as u8)));
    let vault = ContractAddress(HashOutput([0xbbu8; 32]));
    let beneficiary = Fr::from(7u64);
    let credential = Fr::from(9u64);
    let tag = transient_hash(&[Fr::from(17u64), credential, beneficiary]);
    let tag_text = field_decimal(tag);
    let registry_initial = create_state(
        &registry_plan,
        &BTreeMap::from([
            ("eligibleBeneficiary".into(), json!("7")),
            ("eligibilityTag".into(), json!(tag_text)),
            ("used".into(), json!(false)),
        ]),
    )?;
    let vault_state = |destination: &[u8; 32]| {
        create_state(
            &vault_plan,
            &BTreeMap::from([
                ("registry".into(), bytes(destination)),
                ("locked".into(), json!("42")),
                ("credited".into(), json!("0")),
                ("payee".into(), json!("0")),
            ]),
        )
    };
    let vault_initial = vault_state(&registry.0.0)?;
    let registry_inputs = BTreeMap::from([
        ("beneficiary".into(), json!("7")),
        ("tag".into(), json!(tag_text)),
        ("credential".into(), json!("9")),
    ]);
    let registry_execution = prepare(
        &registry_plan,
        &registry_inputs,
        &registry_initial,
        &INITIAL_PARAMETERS,
        registry,
    )?;
    assert_eq!(
        check(&registry_execution, &registry_circuit)?,
        registry_execution.activity_schedule
    );
    let expected_registry = create_state(
        &registry_plan,
        &BTreeMap::from([
            ("eligibleBeneficiary".into(), json!("7")),
            ("eligibilityTag".into(), json!(tag_text)),
            ("used".into(), json!(true)),
        ]),
    )?;
    assert_eq!(
        registry_execution.after.state.get_ref(),
        expected_registry.get_ref()
    );
    let vault_inputs = |tag_value: &str| {
        BTreeMap::from([
            ("opening".into(), json!("11")),
            ("beneficiary".into(), json!("7")),
            ("tag".into(), json!(tag_value)),
        ])
    };
    let vault_execution = prepare(
        &vault_plan,
        &vault_inputs(&tag_text),
        &vault_initial,
        &INITIAL_PARAMETERS,
        vault,
    )?;
    assert_eq!(
        check(&vault_execution, &vault_circuit)?,
        vault_execution.activity_schedule
    );
    let expected_vault = create_state(
        &vault_plan,
        &BTreeMap::from([
            ("registry".into(), bytes(&registry.0.0)),
            ("locked".into(), json!("0")),
            ("credited".into(), json!("42")),
            ("payee".into(), json!("7")),
        ]),
    )?;
    assert_eq!(
        vault_execution.after.state.get_ref(),
        expected_vault.get_ref()
    );

    let assemble = |caller: &Execution, starting: &ChargedState<Db>| {
        assemble_checked_calls(
            &[
                CheckedNativeCall {
                    execution: caller,
                    circuit: &vault_circuit,
                    initial_context: QueryContext::new(starting.clone(), vault),
                    entry_point: EntryPointBuf(b"release".to_vec()),
                    communication_commitment_rand: Fr::from(53u64),
                },
                CheckedNativeCall {
                    execution: &registry_execution,
                    circuit: &registry_circuit,
                    initial_context: QueryContext::new(registry_initial.clone(), registry),
                    entry_point: EntryPointBuf(b"authorize".to_vec()),
                    communication_commitment_rand: Fr::from(11u64),
                },
            ],
            &INITIAL_PARAMETERS,
            1_800_000_000,
            &mut OsRng,
        )
    };
    let checked = assemble(&vault_execution, &vault_initial)?;
    use futures::executor::block_on;
    use ledger::structure::ProofVersioned;
    use noctium_runtime::proof::TrustedParameters;
    use serialize::tagged_serialize;
    use transient_crypto::proofs::{
        KeyLocation, ParamsVerifier, Proof, ProofPreimage, ProvingKeyMaterial, ProvingProvider,
        Resolver, VerifierKey, Zkir,
    };

    struct Slot {
        circuit: IrSource,
        params: TrustedParameters,
        verifier_params: ParamsVerifier,
        verifier: VerifierKey,
        keys: ProvingKeyMaterial,
    }
    impl Slot {
        fn new(circuit: IrSource, k: u8, pin: &str, directory: &PathBuf) -> anyhow::Result<Self> {
            assert_eq!(circuit.k(), k);
            let bytes = fs::read(directory.join(format!("bls_midnight_2p{k}")))?;
            let params = TrustedParameters::from_bytes(&bytes, k, pin)?;
            let verifier_params = ParamsVerifier::read(bytes.as_slice())?;
            let (prover, verifier) = block_on(circuit.keygen(&params))?;
            let mut keys = ProvingKeyMaterial {
                prover_key: Vec::new(),
                verifier_key: Vec::new(),
                ir_source: Vec::new(),
            };
            tagged_serialize(&prover, &mut keys.prover_key)?;
            tagged_serialize(&verifier, &mut keys.verifier_key)?;
            tagged_serialize(&circuit, &mut keys.ir_source)?;
            Ok(Self {
                circuit,
                params,
                verifier_params,
                verifier,
                keys,
            })
        }
    }
    #[derive(Clone, Copy)]
    struct Local<'a>(&'a BTreeMap<KeyLocation, Slot>);
    impl Resolver for Local<'_> {
        async fn resolve_key(
            &self,
            key: KeyLocation,
        ) -> std::io::Result<Option<ProvingKeyMaterial>> {
            Ok(self.0.get(&key).map(|slot| slot.keys.clone()))
        }
    }
    impl ProvingProvider for Local<'_> {
        async fn check(&self, preimage: &ProofPreimage) -> anyhow::Result<Vec<Option<usize>>> {
            Ok(preimage.check(&self.0[&preimage.key_location].circuit)?)
        }
        async fn prove(
            self,
            preimage: &ProofPreimage,
            binding: Option<Fr>,
        ) -> anyhow::Result<Proof> {
            let slot = &self.0[&preimage.key_location];
            let mut bound = preimage.clone();
            bound.binding_input = binding.expect("ledger supplies a shared intent binding");
            let (proof, activity) = bound.prove::<IrSource>(OsRng, &slot.params, &self).await?;
            assert_eq!(activity, self.check(preimage).await?);
            Ok(proof)
        }
        fn split(&mut self) -> Self {
            *self
        }
        fn resolver(&self) -> &impl Resolver {
            self
        }
    }

    let srs_dir = PathBuf::from(env::var("NOCTIUM_ELIGIBILITY_PAIR_SRS_DIR")?);
    let slots = [
        Slot::new(
            vault_circuit,
            9,
            "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
            &srs_dir,
        )?,
        Slot::new(
            registry_circuit,
            8,
            "909b707551eaaea79828e883cde6fc46ab15986c3b1d791bed462c9e2805c933",
            &srs_dir,
        )?,
    ];
    let location = |address: &[u8], name: &[u8]| {
        KeyLocation(
            format!(
                "{}:{}",
                hex::encode(address),
                std::str::from_utf8(name).unwrap()
            )
            .into(),
        )
    };
    let materials = checked
        .calls()
        .zip(slots)
        .map(|(call, slot)| (location(&call.address.0.0, &call.entry_point.0), slot))
        .collect::<BTreeMap<_, _>>();
    assert_eq!(materials.len(), 2);
    let costs = &INITIAL_PARAMETERS.cost_model.runtime_cost_model;
    let (_, proved) = block_on(checked.prove(1, Local(&materials), costs))?;
    assert_eq!(proved.binding_commitment, checked.binding_commitment);
    let calls = proved.calls().collect::<Vec<_>>();
    assert_eq!(calls.len(), 2);
    assert!(calls[0].calls(calls[1]));

    let other = noctium_runtime::assembly::NativeIntent::empty(&mut OsRng, checked.ttl);
    let parent: transient_crypto::commitment::Pedersen = proved.binding_commitment.into();
    let commitment = transient_hash(&[Fr::from(11u64), beneficiary, tag]);
    let mut exports = Vec::new();
    assert_eq!(checked.calls().count(), calls.len());
    for (index, (before, call)) in checked.calls().zip(&calls).enumerate() {
        assert_eq!(before.address, call.address);
        assert_eq!(before.entry_point, call.entry_point);
        assert_eq!(
            before.communication_commitment,
            call.communication_commitment
        );
        let slot = &materials[&location(&call.address.0.0, &call.entry_point.0)];
        let ProofVersioned::V3(proof) = &call.proof else {
            anyhow::bail!("expected a V3 proof in each slot");
        };
        let ProofVersioned::V3(swapped) = &calls[1 - index].proof else {
            anyhow::bail!("expected a V3 proof in the other slot");
        };
        let statement = call.public_inputs(parent)?;
        let other_statement = call.public_inputs(other.binding_commitment.into())?;
        assert_ne!(statement[0], other_statement[0]);
        assert_eq!(statement[1..], other_statement[1..]);
        slot.verifier
            .verify(&slot.verifier_params, proof, statement.iter().copied())?;
        // Derive each communications header independently of the ledger statement.
        let (communication, changed) = if index == 1 {
            (
                commitment,
                transient_hash(&[Fr::from(11u64), tag, beneficiary]),
            )
        } else {
            (transient_hash(&[Fr::from(53u64)]), Fr::from(0u64))
        };
        assert_eq!(before.communication_commitment, communication);
        assert_eq!(statement[1], communication);
        assert_ne!(changed, communication);
        let mut wrong_header = statement.clone();
        wrong_header[1] = changed;
        anyhow::ensure!(
            slot.verifier
                .verify(&slot.verifier_params, proof, wrong_header.into_iter())
                .is_err(),
            "proof {index} accepted a changed communications header"
        );
        let (execution, offsets, output, public_value) = if index == 1 {
            assert_eq!(call.address, registry);
            assert_eq!(call.entry_point.0, b"authorize");
            let preimage = &registry_execution.preimage;
            anyhow::ensure!(preimage.inputs == [beneficiary, tag]);
            anyhow::ensure!(preimage.private_transcript == [credential]);
            anyhow::ensure!(
                preimage.public_transcript_outputs == [beneficiary, tag, Fr::from(0u64)]
            );
            assert_eq!(registry_execution.activity_schedule, vec![None; 12]);
            assert_eq!(statement.len(), 40);
            // Zero commitment, old spent flag, new flag.
            (
                &registry_execution,
                [1, 28, 38],
                "NOCTIUM_REGISTRY_FIELDS",
                tag,
            )
        } else {
            assert_eq!(call.address, vault);
            assert_eq!(call.entry_point.0, b"release");
            let preimage = &vault_execution.preimage;
            anyhow::ensure!(preimage.inputs.is_empty());
            anyhow::ensure!(preimage.private_transcript == [Fr::from(11u64), beneficiary, tag]);
            assert_eq!(vault_execution.activity_schedule, vec![None; 27]);
            assert_eq!(statement.len(), 87);
            assert_eq!(statement[10], Fr::from(31u64));
            assert_eq!(&statement[10..12], &statement[25..27]);
            // Change both copies together so the read and claim still agree.
            for limb in 0..2 {
                let mut redirected = statement.clone();
                assert_ne!(redirected[10 + limb], Fr::from(0u64));
                redirected[10 + limb] = Fr::from(0u64);
                redirected[25 + limb] = Fr::from(0u64);
                anyhow::ensure!(
                    slot.verifier
                        .verify(&slot.verifier_params, proof, redirected.into_iter())
                        .is_err(),
                    "vault proof accepted a new registry address at limb {limb}"
                );
            }
            assert_eq!(statement[29], commitment);
            assert_eq!(statement[74], Fr::from(42u64));
            assert_eq!(statement[85], beneficiary);
            // Registry commitment, credit, payee.
            (
                &vault_execution,
                [29, 74, 85],
                "NOCTIUM_VAULT_FIELDS",
                commitment,
            )
        };
        let preimage = &execution.preimage;
        // Preserve the ledger's actual partition before proof preview adds Noops.
        let groups = before
            .guaranteed_transcript
            .iter()
            .chain(&before.fallible_transcript)
            .flat_map(|part| part.program.iter_deref())
            .map(|op| {
                let mut fields = Vec::new();
                op.field_repr(&mut fields);
                fields
            })
            .collect::<Vec<_>>();
        assert!(
            groups
                .iter()
                .flatten()
                .eq(preimage.public_transcript_inputs.iter())
        );
        assert_eq!(statement[2..], preimage.public_transcript_inputs);
        for offset in offsets {
            let mut altered = statement.clone();
            altered[offset] = if statement[offset] == Fr::from(0u64) {
                Fr::from(1u64)
            } else {
                Fr::from(0u64)
            };
            anyhow::ensure!(
                slot.verifier
                    .verify(&slot.verifier_params, proof, altered.into_iter())
                    .is_err(),
                "proof {index} accepted a change at field {offset}"
            );
        }
        if let Some(path) = env::var_os(output) {
            let public = groups
                .into_iter()
                .map(|g| g.into_iter().map(field_decimal).collect::<Vec<_>>())
                .collect::<Vec<_>>();
            exports.push((path, json!({
                "tagOrCommitment": field_decimal(public_value),
                "groups": public,
                "statement": statement.iter().copied().map(field_decimal).collect::<Vec<_>>(),
                "communication": field_decimal(communication),
                "address": hex::encode(before.address.0.0),
                "entryPoint": hex::encode(&before.entry_point.0),
                "parentPedersen": serialized_hex(&parent)?,
                "noopConstant": costs.noop_constant.into_picoseconds(),
                "noopCoefficient": costs.noop_coeff_arg.into_picoseconds(),
                "guaranteed": before.guaranteed_transcript.as_deref().map(metadata).transpose()?,
                "fallible": before.fallible_transcript.as_deref().map(metadata).transpose()?,
            })));
        }
        assert!(
            slot.verifier
                .verify(&slot.verifier_params, swapped, statement.into_iter())
                .is_err(),
            "swapped proof verified"
        );
        assert!(
            slot.verifier
                .verify(&slot.verifier_params, proof, other_statement.into_iter())
                .is_err(),
            "proof verified against another intent commitment"
        );
    }
    for (path, public) in exports {
        serde_json::to_writer(fs::File::create_new(path)?, &public)?;
    }
    println!("verified separate escrow pair proofs on one unfunded intent");
    Ok(())
}
