// Exercise the pinned VM directly. Keep range checks separate from comparison
// so a preceding constraint cannot hide a missing bound on either operand.
fn check_mint_bit_widths() -> anyhow::Result<()> {
    use transient_crypto::proofs::{KeyLocation, ProofPreimage};
    assert_eq!(transient_crypto::curve::FR_BITS, 255);
    let zero = Fr::from(0u64);
    let one = Fr::from(1u64);
    let mut limit = one;
    let mut preimage = ProofPreimage {
        inputs: vec![],
        private_transcript: vec![],
        public_transcript_inputs: vec![],
        public_transcript_outputs: vec![],
        binding_input: zero,
        communications_commitment: None,
        key_location: KeyLocation("mint-bit-controls".into()),
    };
    let load = |instructions: Json| {
        let ir = json!({
            "version": {"major": 3, "minor": 2}, "inputs": [], "outputs": [],
            "do_communications_commitment": false, "instructions": instructions
        });
        IrSource::load(ir.to_string().as_bytes())
    };
    let input = |name: &str| json!({
        "op": "public_input", "guard": null, "type": "Scalar<BLS12-381>", "output": name
    });
    for width in 1..=248 {
        let midpoint = limit;
        limit = limit + limit;
        let high = limit - one;
        let range = load(json!([
            input("%a"), {"op":"constrain_bits","bits":width,"val":"%a"},
            {"op":"output","vals":[]}
        ]))?;
        preimage.public_transcript_inputs.clear();
        preimage.public_transcript_outputs = vec![high];
        assert!(preimage.check(&range)?.is_empty());
        preimage.public_transcript_outputs = vec![limit];
        assert!(preimage.check(&range).is_err(), "range overflow at width {width}");

        let comparison = load(json!([
            input("%a"), input("%b"),
            {"op":"less_than","bits":width,"a":"%a","b":"%b","output":"%result"},
            {"op":"impact","guard":"0x01","inputs":["%result"]},
            {"op":"output","vals":[]}
        ]))?;
        // The adjacent values across the top bit distinguish reversed bit order.
        for (a, b, expected) in [
            (zero, high, one),
            (high, zero, zero),
            (high, high, zero),
            (midpoint - one, midpoint, one),
            (midpoint, midpoint - one, zero),
        ] {
            preimage.public_transcript_outputs = vec![a, b];
            preimage.public_transcript_inputs = vec![expected];
            assert_eq!(preimage.check(&comparison)?, [None]);
            preimage.public_transcript_inputs = vec![one - expected];
            assert!(preimage.check(&comparison).is_err(), "wrong comparison at width {width}");
        }
        for operands in [[limit, zero], [zero, limit]] {
            preimage.public_transcript_outputs = operands.to_vec();
            for guess in [zero, one] {
                preimage.public_transcript_inputs = vec![guess];
                assert!(preimage.check(&comparison).is_err(), "comparison overflow at width {width}");
            }
        }
    }
    println!("Rust bit controls: all 248 decoder widths checked");
    Ok(())
}

#[test]
#[ignore = "local upstream ZKIR bit predicates"]
fn confidential_token_mint_bit_widths() -> anyhow::Result<()> {
    check_mint_bit_widths()
}

#[test]
#[ignore = "requires fresh pinned mint artifacts and the official K15 SRS"]
fn confidential_token_mint_upstream_history_matrix() -> anyhow::Result<()> {
    use futures::executor::block_on;
    use noctium_runtime::proof::TrustedParameters;
    use rand::rngs::OsRng;
    use transient_crypto::{proofs::{ParamsVerifier, Zkir}, repr::FieldRepr};

    fn fields(values: &[Fr]) -> Vec<String> {
        values.iter().map(|value| hex::encode(value.as_le_bytes())).collect()
    }

    check_mint_bit_widths()?;
    let directory = mint_artifacts();
    let (fixture, circuit, registered) = ObservedMint::register(&directory)?;
    let first_inputs = fixture.inputs(&registered, 10, 1, 0x31, 2);
    let first = fixture.prepare(&registered, &first_inputs)?;
    assert_eq!(check(&first, &circuit)?, first.activity_schedule);
    let credited = first.after.state;
    assert_eq!(fixture.supply(&credited)?, 10);

    let parameter_bytes = std::fs::read(
        std::env::var_os("NOCTIUM_MINT_PROOF_SRS").expect("set official K15 SRS"),
    )?;
    let parameters = TrustedParameters::from_bytes(&parameter_bytes, 15, MINT_SRS_SHA)?;
    let verifier_parameters = ParamsVerifier::read(parameter_bytes.as_slice())?;
    let (prover_key, verifier_key) = block_on(circuit.keygen(&parameters))?;
    let mut rows = Vec::new();
    for (memo_present, epoch_present, expected_operations) in
        [(false, false, 75), (false, true, 71), (true, false, 71), (true, true, 67)]
    {
        let mut state = credited.clone();
        let StateValue::Array(root) = state.get_ref() else { panic!("root array") };
        let mut root = root.clone();
        for (present, name) in [(memo_present, "memos"), (epoch_present, "creditEpochs")] {
            if !present {
                let index = fixture.plan.state.iter().position(|slot| slot.name == name).unwrap();
                root = root.insert(index, StateValue::Map(Default::default())).unwrap();
            }
        }
        state = ChargedState::new(StateValue::Array(root));
        assert_eq!(fixture.has_entry(&state, "memos"), memo_present);
        assert_eq!(fixture.has_entry(&state, "creditEpochs"), epoch_present);
        let epoch = if epoch_present { 2 } else { 1 };
        let inputs = fixture.inputs(&state, 7, epoch, 0x41, 10);
        let execution = fixture.prepare(&state, &inputs)?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(execution.program.len(), expected_operations);
        assert_eq!(execution.activity_schedule.len(), 75);
        assert_eq!(fixture.supply(&execution.after.state)?, 17);
        assert_eq!(map_record(&fixture.plan, &execution.after.state, "creditEpochs", &fixture.account),
                   [Fr::from(epoch)]);
        assert_eq!(memo_records(&fixture.plan, &execution.after.state, &fixture.account).0,
                   if memo_present { 2 } else { 1 });
        assert_eq!(fixture.supply(&state)?, 10);

        // Build the public statement from the independently produced Impact
        // operations. The upstream VM must produce exactly these fields and
        // the same skip positions before proof verification.
        let (commitment, _) = execution.preimage.communications_commitment.unwrap();
        let mut statement = vec![execution.preimage.binding_input, commitment];
        let active_groups: Vec<Vec<Fr>> = execution.program.iter().map(|operation| {
            let mut group = Vec::new();
            operation.field_repr(&mut group);
            group
        }).collect();
        let active_fields: Vec<Fr> = active_groups.iter().flatten().copied().collect();
        assert_eq!(execution.preimage.public_transcript_inputs, active_fields);
        let mut active = execution.program.iter();
        for group in &execution.activity_schedule {
            match group {
                None => active.next().expect("missing Impact operation").field_repr(&mut statement),
                Some(width) => statement.extend(std::iter::repeat_n(Fr::from(0u64), *width)),
            }
        }
        assert!(active.next().is_none());
        assert_eq!(statement.len(), 300);
        assert_eq!(statement[298], Fr::from(17u64));
        let (proof, proved, skips) = block_on(circuit.prove(
            OsRng, &parameters, prover_key.clone(), &execution.preimage))?;
        assert_eq!(proved, statement);
        assert_eq!(skips, execution.activity_schedule);
        assert_eq!(skips.len(), 75);
        verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;
        // Both header fields precede the padded Impact groups. The Lean model
        // accepts them as parameters, so check their order at the proof boundary.
        assert_ne!(statement[0], statement[1], "header swap would be vacuous");
        let mut swapped = statement.clone();
        swapped.swap(0, 1);
        assert!(
            verifier_key.verify(&verifier_parameters, &proof, swapped.into_iter()).is_err(),
            "proof accepted swapped binding and communication commitment"
        );
        let mut changed_write = statement.clone();
        changed_write[298] = changed_write[298] + Fr::from(1u64);
        assert!(verifier_key.verify(&verifier_parameters, &proof,
                                   changed_write.into_iter()).is_err());

        if memo_present && epoch_present {
            let mut stale = inputs.clone();
            stale.insert("epoch".into(), json!("1"));
            let bad = fixture.prepare(&state, &stale)?;
            assert!(check(&bad, &circuit).is_err(), "stale epoch passed upstream guard");
            let old = fixture.pending(&state);
            let alternate = Ciphertext {
                c1: old.c1 + EmbeddedGroupAffine::generator(),
                c2: old.c2 + fixture.key,
            };
            let mut changed_read = inputs.clone();
            insert_ciphertext_inputs(&mut changed_read, "previous", alternate);
            let bad = fixture.prepare(&state, &changed_read)?;
            assert!(check(&bad, &circuit).is_err(), "changed pending read passed upstream VM");
        }
        if let Some(case_dir) = std::env::var_os("NOCTIUM_MINT_CASE_DIR") {
            let case_dir = std::path::PathBuf::from(case_dir);
            assert!(case_dir.is_dir(), "case directory must already exist");
            let source_sha = std::env::var("NOCTIUM_MINT_SOURCE_SHA256")?;
            assert_eq!(source_sha.len(), 64, "source digest must be SHA-256");
            let case = json!({
                "schema": 1,
                "sourceSha256": source_sha,
                "artifactSha256": "b4d9c814a7ba02e90d2ae05a8b6617f16b16be9f158e4999c4e0f3a48e2a153e",
                "memoPresent": memo_present,
                "epochPresent": epoch_present,
                "headerInputs": fields(&execution.preimage.inputs),
                "bindingInput": hex::encode(execution.preimage.binding_input.as_le_bytes()),
                "communicationsCommitment": hex::encode(commitment.as_le_bytes()),
                "publicTape": fields(&execution.preimage.public_transcript_outputs),
                "privateTape": fields(&execution.preimage.private_transcript),
                "activeTape": fields(&execution.preimage.public_transcript_inputs),
                "activeGroups": active_groups.iter().map(|group| fields(group)).collect::<Vec<_>>(),
                "impactSkips": execution.activity_schedule,
                "statementFromImpact": fields(&statement),
                "proofPublicFields": fields(&proved),
                "proofSkips": skips,
                "verified": true,
            });
            let name = format!("mint-{}-{}.json", u8::from(memo_present), u8::from(epoch_present));
            std::fs::write(case_dir.join(name), serde_json::to_vec(&case)?)?;
        }
        rows.push(json!({"memoPresent":memo_present,"epochPresent":epoch_present,
                         "activeOperations":execution.program.len(),"publicFields":statement.len(),
                         "supply":"17","verified":true}));
    }
    println!("NOCTIUM_MINT_HISTORIES={}", Json::Array(rows));
    Ok(())
}
