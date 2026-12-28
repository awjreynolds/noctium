#[test]
#[ignore = "requires NOCTIUM_MINT_BINDING_ARTIFACTS, NOCTIUM_CLAIM_MINT_PROOF_SRS and NOCTIUM_MINT_PROOF_SRS"]
fn confidential_token_mint_proves_linked_intent() -> anyhow::Result<()> {
    use futures::executor::block_on;
    use ledger::structure::{INITIAL_PARAMETERS, ProofPreimageVersioned, ProofVersioned};
    use noctium_runtime::{assembly::NativeIntent, proof::TrustedParameters};
    use rand::rngs::OsRng;
    use serialize::tagged_serialize;
    use std::sync::OnceLock;
    use transient_crypto::proofs::{
        KeyLocation, ParamsVerifier, Proof, ProofPreimage, ProvingKeyMaterial, ProvingProvider,
        Resolver, VerifierKey, Zkir,
    };

    // Generate both key pairs locally. No deployed verifier or funded ledger
    // snapshot is involved in this unbalanced intent.
    struct Slot {
        circuit: CheckedCircuit,
        params: TrustedParameters,
        verifier_params: ParamsVerifier,
        verifier: VerifierKey,
        keys: ProvingKeyMaterial,
        proved_inputs: OnceLock<(Fr, Vec<Option<usize>>)>,
    }
    impl Slot {
        fn new(
            circuit: CheckedCircuit,
            path_var: &str,
            k: u8,
            digest: &str,
            expected_verifier: &str,
        ) -> anyhow::Result<Self> {
            assert_eq!(circuit.k(), k);
            let bytes = std::fs::read(std::env::var(path_var)?)?;
            let params = TrustedParameters::from_bytes(&bytes, k, digest)?;
            let verifier_params = ParamsVerifier::read(bytes.as_slice())?;
            let (prover, verifier) = block_on(circuit.keygen(&params))?;
            let mut keys = ProvingKeyMaterial {
                prover_key: Vec::new(),
                verifier_key: Vec::new(),
                ir_source: Vec::new(),
            };
            tagged_serialize(&prover, &mut keys.prover_key)?;
            tagged_serialize(&verifier, &mut keys.verifier_key)?;
            // Independently generated with the pinned upstream zkir compile.
            assert_eq!(
                noctium_runtime::artifacts::digest(&keys.verifier_key),
                expected_verifier,
                "unexpected k={k} verifier key"
            );
            tagged_serialize(circuit.as_ir(), &mut keys.ir_source)?;
            Ok(Self {
                circuit,
                params,
                verifier_params,
                verifier,
                keys,
                proved_inputs: OnceLock::new(),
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
            Ok(preimage.check(self.0[&preimage.key_location].circuit.as_ir())?)
        }
        async fn prove(
            self,
            preimage: &ProofPreimage,
            binding: Option<Fr>,
        ) -> anyhow::Result<Proof> {
            let slot = &self.0[&preimage.key_location];
            let mut bound = preimage.clone();
            bound.binding_input = binding.expect("ledger must supply the intent binding");
            let (proof, activity) = bound.prove::<noctium_runtime::zkir::IrSource>(OsRng, &slot.params, &self).await?;
            assert_eq!(activity, self.check(preimage).await?);
            anyhow::ensure!(
                slot.proved_inputs
                    .set((bound.binding_input, activity))
                    .is_ok(),
                "duplicate proof in linked call slot"
            );
            Ok(proof)
        }
        fn split(&mut self) -> Self {
            *self
        }
        fn resolver(&self) -> &impl Resolver {
            self
        }
    }

    let case_dir = std::env::var_os("NOCTIUM_LINKED_MINT_CASE_DIR").map(std::path::PathBuf::from);
    if let Some(dir) = &case_dir {
        let info = dir.symlink_metadata()?;
        anyhow::ensure!(info.is_dir(), "expected a private linked case directory");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            anyhow::ensure!(
                info.permissions().mode() & 0o077 == 0,
                "linked case directory must be private"
            );
        }
    }
    let (intent, caller, mint, successor) = prepare_linked_mint()?;
    let slots = [
        Slot::new(
            caller,
            "NOCTIUM_CLAIM_MINT_PROOF_SRS",
            9,
            "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
            "0d3f540f456585849c9f5869c78d9821a96444906c0b5269a05cfdc726f855cc",
        )?,
        Slot::new(
            mint,
            "NOCTIUM_MINT_PROOF_SRS",
            15,
            MINT_SRS_SHA,
            "1554ffa150762a2cb616184a5f014af4cba965457776a7a1d0dc2ea834dee1a6",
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
    let materials = intent
        .calls()
        .zip(slots)
        .map(|(call, slot)| (location(&call.address.0.0, &call.entry_point.0), slot))
        .collect::<BTreeMap<_, _>>();
    assert_eq!(materials.len(), 2);
    let costs = &INITIAL_PARAMETERS.cost_model.runtime_cost_model;
    let (_, proved) = block_on(intent.prove(1, Local(&materials), costs))?;
    assert_eq!(proved.binding_commitment, intent.binding_commitment);
    let calls = proved.calls().collect::<Vec<_>>();
    let [caller, mint] = calls.as_slice() else {
        anyhow::bail!("expected a linked claimMint and mint pair");
    };
    let target = linked_mint_target(caller, mint)?;

    // The ledger hashes the common commitment together with each call's
    // address, entrypoint, costs and effects. Only the first field changes
    // when the same call is checked against a different intent commitment.
    let other = NativeIntent::empty(&mut OsRng, intent.ttl);
    let mut statements = Vec::with_capacity(calls.len());
    for (index, (before, call)) in intent.calls().zip(&calls).enumerate() {
        assert_eq!(call.address, before.address);
        assert_eq!(call.entry_point, before.entry_point);
        assert_eq!(
            call.communication_commitment,
            before.communication_commitment
        );
        let slot = &materials[&location(&call.address.0.0, &call.entry_point.0)];
        let ProofVersioned::V4(proof) = &call.proof else {
            anyhow::bail!("expected a v4 attached proof");
        };
        let other_call = if index == 0 { mint } else { caller };
        let ProofVersioned::V4(swapped) = &other_call.proof else {
            anyhow::bail!("expected a v4 proof on the other call");
        };
        let statement = call.public_inputs(proved.binding_commitment.into())?;
        let other_statement = call.public_inputs(other.binding_commitment.into())?;
        let (Some((binding, fields)), Some((other_binding, other_fields))) =
            (statement.split_first(), other_statement.split_first())
        else {
            anyhow::bail!("missing linked call binding");
        };
        assert_ne!(binding, other_binding);
        assert_eq!(fields, other_fields);
        slot.verifier
            .verify(&slot.verifier_params, proof, statement.iter().copied())?;
        assert!(
            slot.verifier
                .verify(&slot.verifier_params, swapped, statement.iter().copied())
                .is_err(),
            "the other call's proof verified in this slot"
        );
        assert!(
            slot.verifier
                .verify(&slot.verifier_params, proof, other_statement.into_iter())
                .is_err(),
            "attached proof verified against a different intent"
        );
        statements.push(statement);
    }

    // Verify both proofs and both rejection controls before exporting either
    // role. Keep the original programs and gas, before the ledger adds Noops.
    for (index, (before, statement)) in intent.calls().zip(&statements).enumerate() {
        let ProofPreimageVersioned::V2(preimage) = &before.proof else {
            anyhow::bail!("expected a v2 linked preimage");
        };
        let key = location(&before.address.0.0, &before.entry_point.0);
        anyhow::ensure!(
            preimage.key_location == key,
            "unexpected linked call identity"
        );
        let slot = &materials[&key];
        let (binding, skips) = slot.proved_inputs.get().expect("linked proof inputs");
        let (commitment, opening) = preimage
            .communications_commitment
            .ok_or_else(|| anyhow::anyhow!("missing linked commitment"))?;
        anyhow::ensure!(
            commitment == before.communication_commitment,
            "linked commitment changed"
        );
        LinkedMintCase {
            index,
            target,
            instructions: slot.circuit.instructions.len(),
            preimage,
            guaranteed: before.guaranteed_transcript.as_deref(),
            fallible: before.fallible_transcript.as_deref(),
            address: &before.address.0.0,
            entry_point: &before.entry_point.0,
            parent: proved.binding_commitment.into(),
            costs,
            binding: *binding,
            commitment,
            opening,
            statement,
            skips,
        }
        .write_case(case_dir.as_deref(), (index == 1).then_some(&successor))?;
    }
    println!(
        "{}",
        json!({
            "operations": ["TokenMinter.claimMint", "ConfidentialToken.mint"],
            "verifiedAttachedProofs": calls.len(),
            "differentIntentRejected": true,
            "swappedProofsRejected": true,
        })
    );
    Ok(())
}

// Only the unfunded linked fixture supplies both state transitions. Read state
// independently of the proof tapes, using the exact executions sent to assembly.
struct LinkedState<'a> {
    plan: &'a Plan,
    before: &'a ChargedState<Db>,
    after: &'a ChargedState<Db>,
}

fn linked_mint_successor(
    mint: LinkedState<'_>,
    caller: LinkedState<'_>,
    inputs: &BTreeMap<String, Json>,
    recipient: &[u8; 32],
    seed: &[u8; 32],
    amount: u64,
    route: &[u8; 32],
) -> anyhow::Result<Json> {
    use anyhow::ensure;

    fn scalar(value: Fr) -> String {
        hex::encode(value.as_le_bytes())
    }
    fn fields(values: &[Fr]) -> Vec<String> {
        values.iter().copied().map(scalar).collect()
    }
    fn one(cell: &AlignedValue) -> anyhow::Result<Fr> {
        let mut values = Vec::new();
        cell.value_only_field_repr(&mut values);
        let [field] = values.as_slice() else {
            anyhow::bail!("expected one scalar in linked state cell");
        };
        Ok(*field)
    }
    fn frame(state: &LinkedState<'_>, slots: usize, changed: &[&str]) -> anyhow::Result<()> {
        ensure!(
            state.plan.state.len() == slots,
            "unexpected linked state layout"
        );
        for side in [state.before, state.after] {
            ensure!(
                matches!(side.get_ref(), StateValue::Array(root) if root.len() == slots),
                "unexpected linked state width"
            );
        }
        for field in &state.plan.state {
            if !changed.contains(&field.name.as_str()) {
                ensure!(
                    state_slot(state.plan, state.before, &field.name)
                        == state_slot(state.plan, state.after, &field.name),
                    "linked execution changed an unrelated state slot"
                );
            }
        }
        Ok(())
    }

    frame(
        &mint,
        12,
        &["pending", "creditEpochs", "memos", "totalSupply"],
    )?;
    frame(&caller, 2, &["issuanceCount"])?;
    let zero = Fr::from(0u64);
    let unit = Fr::from(1u64);
    let empty = [zero, unit, zero, unit];
    let (plan, before, after) = (mint.plan, mint.before, mint.after);
    assert_token_metadata(plan, before);
    ensure!(
        state_cell(plan, before, "initialized") == &AlignedValue::from(true),
        "expected initialized token"
    );
    for (name, old_size, new_size) in [
        ("encryptionKeys", 1, 1),
        ("balances", 1, 1),
        ("pending", 1, 1),
        ("memos", 0, 1),
        ("creditEpochs", 0, 1),
        ("escrow", 0, 0),
        ("escrowSpendEpochs", 0, 0),
    ] {
        for (state, size) in [(before, old_size), (after, new_size)] {
            ensure!(
                matches!(state_slot(plan, state, name), StateValue::Map(map) if map.size() == size),
                "unexpected linked account map size"
            );
        }
    }
    let key = map_record(plan, before, "encryptionKeys", recipient);
    let prior = map_record(plan, before, "pending", recipient);
    let pending = map_record(plan, after, "pending", recipient);
    let epochs = map_record(plan, after, "creditEpochs", recipient);
    let (length, memos) = memo_records(plan, after, recipient);
    ensure!(
        key.len() == 2
            && prior == empty
            && map_record(plan, before, "balances", recipient) == empty,
        "expected one freshly registered recipient"
    );
    ensure!(
        pending.len() == 4
            && epochs == [unit]
            && length == 1
            && memos.len() == 1
            && memos[0].len() == 3,
        "unexpected linked credit shape"
    );
    let old_supply = one(state_cell(plan, before, "totalSupply"))?;
    let supply = one(state_cell(plan, after, "totalSupply"))?;
    ensure!(
        old_supply == zero && supply == Fr::from(amount),
        "unexpected linked supply"
    );
    let old_count = state_cell(caller.plan, caller.before, "issuanceCount");
    let count = state_cell(caller.plan, caller.after, "issuanceCount");
    ensure!(
        state_cell(caller.plan, caller.before, "route") == &AlignedValue::from(*route)
            && old_count == &AlignedValue::from(0u64)
            && count == &AlignedValue::from(1u64),
        "unexpected linked route or caller count"
    );

    // $helper8 is the checked freshSeed reply in this pinned witness plan.
    ensure!(
        inputs["recipient"] == bytes(recipient)
            && inputs["value"] == json!(amount.to_string())
            && inputs["$helper8"] == bytes(seed)
            && inputs["epoch"] == json!("1")
            && inputs["recipientPk"] == point_json_from_coordinates([key[0], key[1]]),
        "linked credit input mismatch"
    );
    for (field, value) in ["previousC1X", "previousC1Y", "previousC2X", "previousC2Y"]
        .into_iter()
        .zip(&prior)
    {
        ensure!(
            inputs[field] == json!(field_decimal(*value)),
            "linked prior ciphertext mismatch"
        );
    }
    Ok(json!({
        "recipient": hex::encode(recipient),
        "seed": hex::encode(seed),
        "amount": scalar(Fr::from(amount)),
        "epoch": scalar(unit),
        "key": fields(&key),
        "pendingBefore": fields(&prior),
        "pendingAfter": fields(&pending),
        "memo": fields(&memos[0]),
        "supplyBefore": scalar(old_supply),
        "supplyAfter": scalar(supply),
        "epochAfter": scalar(epochs[0]),
        "countBefore": scalar(one(old_count)?),
        "countAfter": scalar(one(count)?),
        "route": hex::encode(route),
    }))
}

fn linked_mint_target<P: ledger::structure::ProofKind<Db>>(
    caller: &ledger::structure::ContractCall<P, Db>,
    mint: &ledger::structure::ContractCall<P, Db>,
) -> anyhow::Result<([u8; 32], Fr)> {
    anyhow::ensure!(
        caller.entry_point.0 == b"claimMint" && mint.entry_point.0 == b"mint" && caller.calls(mint),
        "unexpected linked mint target"
    );
    Ok((mint.address.0.0, mint.communication_commitment))
}

// Use the original, unpadded transcript and the header from the proved call.
// The execution-only preimage has diagnostic binding and opening placeholders.
struct LinkedMintCase<'a> {
    index: usize,
    target: ([u8; 32], Fr),
    instructions: usize,
    preimage: &'a transient_crypto::proofs::ProofPreimage,
    guaranteed: Option<&'a onchain_runtime::transcript::Transcript<Db>>,
    fallible: Option<&'a onchain_runtime::transcript::Transcript<Db>>,
    address: &'a [u8],
    entry_point: &'a [u8],
    parent: transient_crypto::commitment::Pedersen,
    costs: &'a onchain_runtime::cost_model::CostModel,
    binding: Fr,
    commitment: Fr,
    opening: Fr,
    statement: &'a [Fr],
    skips: &'a [Option<usize>],
}

impl LinkedMintCase<'_> {
    #[cfg(feature = "localnet")]
    fn check_and_write(self, case_dir: Option<&std::path::Path>) -> anyhow::Result<&'static str> {
        self.write_case(case_dir, None)
    }

    fn write_case(
        self,
        case_dir: Option<&std::path::Path>,
        successor: Option<&Json>,
    ) -> anyhow::Result<&'static str> {
        use onchain_runtime::transcript::Transcript;
        use serialize::Serializable;
        use transient_crypto::repr::FieldRepr;

        fn fields(values: &[Fr]) -> Vec<String> {
            values
                .iter()
                .map(|value| hex::encode(value.as_le_bytes()))
                .collect()
        }

        fn serialized_hex(value: &impl Serializable) -> anyhow::Result<String> {
            let mut bytes = Vec::new();
            Serializable::serialize(value, &mut bytes)?;
            Ok(hex::encode(bytes))
        }

        fn metadata(part: &Transcript<Db>) -> anyhow::Result<Json> {
            Ok(json!({
                "operationCount": part.program.len(),
                "computeTime": part.gas.compute_time.into_picoseconds(),
                "readTime": part.gas.read_time.into_picoseconds(),
                "bytesWritten": part.gas.bytes_written,
                "bytesDeleted": part.gas.bytes_deleted,
                "effects": serialized_hex(&part.effects)?,
            }))
        }

        let Self {
            index,
            target: (mint_address, mint_commitment),
            instructions,
            preimage,
            guaranteed,
            fallible,
            address,
            entry_point,
            parent,
            costs,
            binding,
            commitment,
            opening,
            statement,
            skips,
        } = self;
        let zero = Fr::from(0u64);
        anyhow::ensure!(
            binding != zero && commitment != zero && opening != zero,
            "invalid linked mint header"
        );
        let filename = match (index, entry_point) {
            (0, b"claimMint") => {
                anyhow::ensure!(
                    instructions == 208
                        && preimage.inputs.is_empty()
                        && preimage.private_transcript.len() == 34
                        && preimage.public_transcript_outputs.len() == 2
                        && statement.len() == 43
                        && skips.len() == 15,
                    "linked claimMint dimensions changed"
                );
                "claim-linked.json"
            }
            (1, b"mint") => {
                anyhow::ensure!(
                    instructions == 317
                        && preimage.inputs.len() == 3
                        && statement.len() == 300
                        && skips.len() == 75,
                    "linked mint dimensions changed"
                );
                "mint-linked.json"
            }
            _ => anyhow::bail!("unexpected linked mint slot or entry point"),
        };
        let groups = guaranteed
            .iter()
            .chain(fallible.iter())
            .flat_map(|part| part.program.iter_deref())
            .map(|operation| {
                let mut group = Vec::new();
                operation.field_repr(&mut group);
                group
            })
            .collect::<Vec<_>>();
        anyhow::ensure!(
            groups
                .iter()
                .flatten()
                .eq(preimage.public_transcript_inputs.iter()),
            "linked operation fields differ from active inputs"
        );
        let mut active = groups.iter();
        let mut expected = vec![binding, commitment];
        for skip in skips {
            match skip {
                None => expected.extend_from_slice(
                    active
                        .next()
                        .ok_or_else(|| anyhow::anyhow!("missing linked operation"))?,
                ),
                Some(width) => expected.extend(std::iter::repeat_n(zero, *width)),
            }
        }
        anyhow::ensure!(
            active.next().is_none() && expected == statement,
            "linked proof schedule differs from verified ledger fields"
        );
        if let Some(dir) = case_dir {
            let mut case = json!({
                "headerInputs": fields(&preimage.inputs),
                "bindingInput": hex::encode(binding.as_le_bytes()),
                "communicationsCommitment": hex::encode(commitment.as_le_bytes()),
                "opening": hex::encode(opening.as_le_bytes()),
                "publicTape": fields(&preimage.public_transcript_outputs),
                "privateTape": fields(&preimage.private_transcript),
                "activeTape": fields(&preimage.public_transcript_inputs),
                "activeGroups": groups.iter().map(|group| fields(group)).collect::<Vec<_>>(),
                "proofPublicFields": fields(statement),
                "proofSkips": skips,
                "address": hex::encode(address),
                "entryPoint": hex::encode(entry_point),
                "parentPedersen": serialized_hex(&parent)?,
                "noopConstant": costs.noop_constant.into_picoseconds(),
                "noopCoefficient": costs.noop_coeff_arg.into_picoseconds(),
                "guaranteed": guaranteed.map(metadata).transpose()?,
                "fallible": fallible.map(metadata).transpose()?,
            });
            if index == 0 {
                case["mintAddress"] = Json::String(hex::encode(mint_address));
                case["mintCommitment"] = Json::String(hex::encode(mint_commitment.as_le_bytes()));
            }
            if let Some(snapshot) = successor {
                anyhow::ensure!(index == 1, "linked successor belongs to the mint case");
                case["successor"] = snapshot.clone();
            }
            let mut options = std::fs::OpenOptions::new();
            options.write(true).create_new(true);
            #[cfg(unix)]
            std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
            let file = options.open(dir.join(filename))?;
            serde_json::to_writer(file, &case)?;
        }
        Ok(filename)
    }
}

#[cfg(feature = "localnet")]
include!("funded_fields.rs");
