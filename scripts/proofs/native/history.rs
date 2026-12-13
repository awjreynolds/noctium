#[test]
#[ignore = "requires fresh pinned mint artifacts and the official K15 SRS"]
fn confidential_token_mint_upstream_history_matrix() -> anyhow::Result<()> {
    use futures::executor::block_on;
    use noctium_runtime::proof::TrustedParameters;
    use rand::rngs::OsRng;
    use transient_crypto::{proofs::{ParamsVerifier, Zkir}, repr::FieldRepr};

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
        verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;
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
        rows.push(json!({"memoPresent":memo_present,"epochPresent":epoch_present,
                         "activeOperations":execution.program.len(),"publicFields":statement.len(),
                         "supply":"17","verified":true}));
    }
    println!("NOCTIUM_MINT_HISTORIES={}", Json::Array(rows));
    Ok(())
}
