fn mint_vm_preimage(label: &'static str) -> transient_crypto::proofs::ProofPreimage {
    use transient_crypto::proofs::{KeyLocation, ProofPreimage};
    ProofPreimage {
        inputs: vec![],
        private_transcript: vec![],
        public_transcript_inputs: vec![],
        public_transcript_outputs: vec![],
        binding_input: Fr::from(0u64),
        communications_commitment: None,
        key_location: KeyLocation(label.into()),
        inner_proofs: vec![],
    }
}

fn mint_vm_load(instructions: Json) -> anyhow::Result<CheckedCircuit> {
    let ir = json!({
        "version": {"major": 4, "minor": 0}, "inputs": [], "outputs": [],
        "do_communications_commitment": false, "instructions": instructions
    });
    load_circuit(ir.to_string().as_bytes())
}

fn mint_vm_input(name: &str) -> Json {
    json!({
        "op": "public_input", "guard": null, "type": "Scalar<BLS12-381>", "output": name
    })
}

// Exercise the pinned VM directly. Keep range checks separate from comparison
// so a preceding constraint cannot hide a missing bound on either operand.
fn check_mint_bit_widths() -> anyhow::Result<()> {
    assert_eq!(transient_crypto::curve::FR_BITS, 255);
    let zero = Fr::from(0u64);
    let one = Fr::from(1u64);
    let mut limit = one;
    let mut preimage = mint_vm_preimage("mint-bit-controls");
    for width in 1..=248 {
        let midpoint = limit;
        limit = limit + limit;
        let high = limit - one;
        let range = mint_vm_load(json!([
            mint_vm_input("%a"), {"op":"constrain_bits","bits":width,"val":"%a"},
            {"op":"output","vals":[]}
        ]))?;
        preimage.public_transcript_inputs.clear();
        preimage.public_transcript_outputs = vec![high];
        assert!(preimage.check(range.as_ir())?.is_empty());
        preimage.public_transcript_outputs = vec![limit];
        refused_in(width, preimage.check(range.as_ir()), "Bit bound failed:");

        let comparison = mint_vm_load(json!([
            mint_vm_input("%a"), mint_vm_input("%b"),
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
            assert_eq!(preimage.check(comparison.as_ir())?, [None]);
            preimage.public_transcript_inputs = vec![one - expected];
            refused_in(width, preimage.check(comparison.as_ir()), "Public transcript input mismatch for input");
        }
        for operands in [[limit, zero], [zero, limit]] {
            preimage.public_transcript_outputs = operands.to_vec();
            for guess in [zero, one] {
                preimage.public_transcript_inputs = vec![guess];
                refused_in(width, preimage.check(comparison.as_ir()), "Bit bound failed:");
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

fn check_mint_scalar_controls() -> anyhow::Result<()> {
    let [zero, one, two, three, five, six] = [0u64, 1, 2, 3, 5, 6].map(Fr::from);
    let high = zero - one;
    let mut preimage = mint_vm_preimage("mint-scalar-controls");
    let impact = json!({"op":"impact","guard":"0x01","inputs":["%result"]});
    let end = json!({"op":"output","vals":[]});
    let mut check_output = |ir: &CheckedCircuit, args: Vec<Fr>, correct: Fr, wrong: Fr| -> anyhow::Result<()> {
        preimage.public_transcript_outputs = args;
        preimage.public_transcript_inputs = vec![correct];
        assert_eq!(preimage.check(ir.as_ir())?, [None]);
        preimage.public_transcript_inputs = vec![wrong];
        refused(preimage.check(ir.as_ir()), "Public transcript input mismatch for input");
        Ok(())
    };
    // Independent constants distinguish addition from multiplication. The
    // second case for each arithmetic operator crosses the field modulus.
    for (op, a, b, correct, wrong) in [
        ("add", two, three, five, six),
        ("add", high, one, zero, one),
        ("mul", two, three, six, five),
        ("mul", high, high, one, zero),
        ("test_eq", high, high, one, zero),
        ("test_eq", two, three, zero, one),
    ] {
        let ir = mint_vm_load(json!([
            mint_vm_input("%a"), mint_vm_input("%b"),
            {"op":op,"a":"%a","b":"%b","output":"%result"}, impact, end
        ]))?;
        check_output(&ir, vec![a, b], correct, wrong)?;
    }
    let select = json!({"op":"cond_select","bit":"%bit","a":"%a","b":"%b","output":"%result"});
    let selection = mint_vm_load(json!([
        mint_vm_input("%bit"), mint_vm_input("%a"), mint_vm_input("%b"), select, impact, end
    ]))?;
    check_output(&selection, vec![zero, two, three], three, two)?;
    check_output(&selection, vec![one, two, three], two, three)?;

    // Omit Impact here so a mismatched field cannot mask acceptance of an
    // invalid selector. Each predicate also runs without any prior constraint.
    preimage.public_transcript_inputs.clear();
    let selector = mint_vm_load(json!([
        mint_vm_input("%bit"), mint_vm_input("%a"), mint_vm_input("%b"), select, end
    ]))?;
    let equal = mint_vm_load(json!([
        mint_vm_input("%a"), mint_vm_input("%b"), {"op":"constrain_eq","a":"%a","b":"%b"}, end
    ]))?;
    let boolean = mint_vm_load(json!([mint_vm_input("%a"), {"op":"constrain_to_boolean","val":"%a"}, end]))?;
    let assertion = mint_vm_load(json!([mint_vm_input("%a"), {"op":"assert","cond":"%a"}, end]))?;
    for bit in [zero, one, two] {
        preimage.public_transcript_outputs = vec![bit, two, three];
        if bit != two {
            preimage.check(selector.as_ir())?;
        } else {
            refused(preimage.check(selector.as_ir()), "Expected boolean, found: 02");
        }
        preimage.public_transcript_outputs = vec![bit];
        if bit != two {
            preimage.check(boolean.as_ir())?;
        } else {
            refused(preimage.check(boolean.as_ir()), "Expected boolean, found: 02");
        }
        if bit == one {
            preimage.check(assertion.as_ir())?;
        } else {
            refused(preimage.check(assertion.as_ir()), if bit == zero { "Failed direct assertion" } else { "Expected boolean, found: 02" });
        }
    }
    preimage.public_transcript_outputs = vec![high, high];
    assert!(preimage.check(equal.as_ir())?.is_empty());
    preimage.public_transcript_outputs = vec![high, zero];
    refused(preimage.check(equal.as_ir()), "Equality constraint failed:");
    println!("Rust scalar controls: 7 opcodes, field wrap, invalid selectors and wrong Impact fields checked");
    Ok(())
}

#[test]
#[ignore = "local upstream ZKIR scalar predicates"]
fn confidential_token_mint_scalar_controls() -> anyhow::Result<()> {
    check_mint_scalar_controls()
}

fn check_mint_conversion_controls() -> anyhow::Result<()> {
    use num_bigint::BigUint;

    // Noctium.Jubjub.scalarOrder and Noctium.Field.modulus. Check both
    // boundaries with canonical decoders, independently of the VM reduction.
    let order: BigUint =
        "6554484396890773809930967563523245729705921265872317281365359162392183254199".parse()?;
    let modulus: BigUint =
        "52435875175126190479447740508185965837690552500527637822603658699938581184513".parse()?;
    let max_native = &modulus - 1u8;
    let max_scalar = &order - 1u8;
    assert!(EmbeddedFr::from_le_bytes(&max_scalar.to_bytes_le()).is_some());
    assert!(EmbeddedFr::from_le_bytes(&order.to_bytes_le()).is_none());
    assert!(Fr::from_le_bytes(&modulus.to_bytes_le()).is_none());
    let [zero, one] = [0u64, 1].map(Fr::from);
    let native = |n: &BigUint| Fr::from_le_bytes(&n.to_bytes_le()).expect("canonical native");
    assert_eq!(native(&max_native), zero - one);
    let last = BigUint::from(43182373549099571680785400801115150920u128);
    assert_eq!(&order * 8u8 + &last, max_native);
    assert!(last < order);

    let ir = mint_vm_load(json!([
        mint_vm_input("%n"),
        {"op":"jubjub_scalar_from_native","native":"%n","output":"%exponent"},
        {"op":"encode","input":"%exponent","outputs":["%encoded"]},
        {"op":"impact","guard":"0x01","inputs":["%encoded"]},
        {"op":"output","vals":[]}
    ]))?;
    let mut preimage = mint_vm_preimage("mint-conversion-controls");
    let mut check_value = |input: Fr, expected: Fr| -> anyhow::Result<()> {
        preimage.public_transcript_outputs = vec![input];
        preimage.public_transcript_inputs = vec![expected];
        assert_eq!(preimage.check(ir.as_ir())?, [None]);
        // Try the unreduced input whenever it differs from the required residue.
        preimage.public_transcript_inputs = vec![if input == expected { input + one } else { input }];
        refused_in(field_decimal(input), preimage.check(ir.as_ir()), "Public transcript input mismatch for input");
        Ok(())
    };
    check_value(zero, zero)?;
    check_value(one, one)?;
    for quotient in 1u8..=8 {
        let boundary = &order * quotient;
        check_value(native(&(&boundary - 1u8)), native(&max_scalar))?;
        check_value(native(&boundary), zero)?;
        check_value(native(&(&boundary + 1u8)), one)?;
    }
    check_value(native(&max_native), native(&last))?;
    println!("Rust conversion controls: 27 native inputs across Jubjub quotients 0 through 8");
    Ok(())
}

#[test]
#[ignore = "local upstream ZKIR native to Jubjub scalar conversion"]
fn confidential_token_mint_conversion_controls() -> anyhow::Result<()> {
    check_mint_conversion_controls()
}

fn check_mint_digest_controls() -> anyhow::Result<()> {
    use num_bigint::BigUint;

    // Build the SHA-256 preimage from the original bytes, independently of
    // the VM's FAB parser. A Bytes32 atom takes high then low on input.
    let bytes = json!({"tag":"atom","value":{"tag":"bytes","length":32}});
    let field = json!({"tag":"atom","value":{"tag":"field"}});
    let load = |alignment: Json, inputs: &[&str], observe: bool| {
        let mut rows: Vec<_> = inputs.iter().map(|name| mint_vm_input(name)).collect();
        rows.push(json!({"op":"persistent_hash","alignment":alignment,"inputs":inputs,"output":"%hash"}));
        rows.push(json!({"op":"bytes_into_natives","bytes":"%hash","outputs":["%lo","%hi"]}));
        if observe {
            rows.push(json!({"op":"impact","guard":"0x01","inputs":["%lo","%hi"]}));
        }
        rows.push(json!({"op":"output","vals":[]}));
        mint_vm_load(Json::Array(rows))
    };
    let mut preimage = mint_vm_preimage("mint-digest-controls");
    let [zero, one] = [0u64, 1].map(Fr::from);
    let mut verify = |ir: &CheckedCircuit, values: Vec<Fr>, raw: &[u8]| -> anyhow::Result<()> {
        let digest = Sha256::digest(raw);
        let lo = Fr::from_le_bytes(&digest[..31]).unwrap();
        let hi = Fr::from(u64::from(digest[31]));
        assert_ne!(lo, hi);
        preimage.public_transcript_outputs = values;
        preimage.public_transcript_inputs = vec![lo, hi];
        assert_eq!(preimage.check(ir.as_ir())?, [None]);
        for wrong in [[hi, lo], [lo + one, hi], [lo, hi + one]] {
            preimage.public_transcript_inputs = wrong.to_vec();
            refused_in(hex::encode(raw), preimage.check(ir.as_ir()), "Public transcript input mismatch for input");
        }
        Ok(())
    };
    let pattern: [u8; 32] = std::array::from_fn(|i| 7 * i as u8 + 5);
    let high = Fr::from(u64::from(pattern[31]));
    let low = Fr::from_le_bytes(&pattern[..31]).unwrap();
    let max_low = Fr::from_le_bytes(&[255; 31]).unwrap();
    let max_high = Fr::from(255u64);
    let modulus: BigUint =
        "52435875175126190479447740508185965837690552500527637822603658699938581184513".parse()?;
    let max_field: [u8; 32] = (modulus - 1u8).to_bytes_le().try_into().unwrap();
    let single = load(json!([bytes]), &["%h", "%l"], true)?;
    verify(&single, vec![zero, zero], &[0; 32])?;
    verify(&single, vec![max_high, max_low], &[255; 32])?;
    verify(&single, vec![high, low], &pattern)?;
    let epoch = load(json!([field]), &["%x"], true)?;
    verify(&epoch, vec![one], &[&[1u8][..], &[0; 31]].concat())?;
    verify(&epoch, vec![zero - one], &max_field)?;
    let point = load(json!([field, field]), &["%x", "%y"], true)?;
    verify(&point, vec![zero - one, zero], &[max_field, [0; 32]].concat())?;
    let pair = load(json!([bytes, bytes]), &["%h", "%l", "%h2", "%l2"], true)?;
    verify(&pair, vec![high, low, max_high, max_low], &[pattern, [255; 32]].concat())?;
    let seed = load(json!([bytes, bytes, bytes, bytes]),
        &["%h", "%l", "%h2", "%l2", "%h3", "%l3", "%h4", "%l4"], true)?;
    verify(&seed, vec![high, low, zero, zero, max_high, max_low, one, zero],
        &[pattern, [0; 32], [255; 32], std::array::from_fn(|i| u8::from(i == 31))].concat())?;
    let mixed = load(json!([field, bytes]), &["%x", "%h", "%l"], true)?;
    verify(&mixed, vec![zero - one, high, low], &[max_field, pattern].concat())?;

    // Drop the Impact comparison to isolate rejection by the FAB decoder.
    let raw = load(json!([bytes]), &["%h", "%l"], false)?;
    preimage.public_transcript_inputs.clear();
    preimage.public_transcript_outputs = vec![max_high, max_low];
    assert!(preimage.check(raw.as_ir())?.is_empty());
    for invalid in [[max_high + one, zero], [zero, max_low + one], [zero - one, zero], [zero, zero - one]] {
        preimage.public_transcript_outputs = invalid.to_vec();
        refused(preimage.check(raw.as_ir()), "Inputs did not match alignment");
    }
    println!("Rust digest controls: SHA-256 field and byte layouts, digest chunks and FAB limits checked");
    Ok(())
}

#[test]
#[ignore = "local upstream ZKIR persistent hash and digest encoding"]
fn confidential_token_mint_digest_controls() -> anyhow::Result<()> {
    check_mint_digest_controls()
}

fn check_mint_point_controls() -> anyhow::Result<()> {
    use num_bigint::BigUint;

    // G and 2G match the Compact group parity fixture. The higher
    // multiples use affine Edwards addition with d = -10240 / 10241, so
    // the expected coordinates do not depend on the VM's group operations.
    let fr = |decimal: &str| {
        Fr::from_le_bytes(&decimal.parse::<BigUint>().unwrap().to_bytes_le()).unwrap()
    };
    let [zero, one, three] = [0u64, 1, 3].map(Fr::from);
    let identity = [zero, one];
    let g = [
        fr("28336281903124990867587793011069573392383982287722241916350956173377953689573"),
        fr("39385640392217313770878525135509063452020585410343666726093009378539878503883"),
    ];
    let g2 = [
        fr("28470720865600895264575250048565445848783776096727055802752773414594395577565"),
        fr("22436823168302830732060329876357833227584559018655015131868680653136578255473"),
    ];
    let g3 = [
        fr("8976934280167817951893283006885971257354735267084857365287645009060806900685"),
        fr("32390198301931076333580527807646215534390721674374179703346145430428257692101"),
    ];
    let g6 = [
        fr("19776671323258295437958098013654610197824075866629837433327130215719837584235"),
        fr("5535585428160846147918766193546489324802840380885544621462259231927486889442"),
    ];
    let g9 = [
        fr("34875195557165416953091062997199587865723417956572166289027772255080145669259"),
        fr("34349553858782601193538818117516589241662365685547285594873772510622512095186"),
    ];
    let from = json!({"op":"from_coordinates","inputs":["%x","%y"],"output":"%p"});
    let ir = mint_vm_load(json!([
        mint_vm_input("%x"), mint_vm_input("%y"), mint_vm_input("%n"), from,
        {"op":"jubjub_scalar_from_native","native":"%n","output":"%s"},
        {"op":"ec_mul_generator","scalar":"%s","output":"%g"},
        {"op":"ec_mul","a":"%p","scalar":"%s","output":"%m"},
        {"op":"add","a":"%g","b":"%m","output":"%sum"},
        {"op":"into_coordinates","point":"%p","outputs":["%px","%py"]},
        {"op":"into_coordinates","point":"%g","outputs":["%gx","%gy"]},
        {"op":"into_coordinates","point":"%m","outputs":["%mx","%my"]},
        {"op":"into_coordinates","point":"%sum","outputs":["%sx","%sy"]},
        {"op":"impact","guard":"0x01","inputs":["%px","%py","%gx","%gy","%mx","%my","%sx","%sy"]},
        {"op":"output","vals":[]}
    ]))?;
    let mut preimage = mint_vm_preimage("mint-point-controls");
    let inverse = [zero - g[0], g[1]];
    for (p, n, generated, multiplied, sum) in [
        (identity, three, g3, identity, g3),
        (g2, zero, identity, identity, identity),
        (g, one, g, g, g2),
        (inverse, one, g, inverse, identity),
        (g2, three, g3, g6, g9),
    ] {
        preimage.public_transcript_outputs = vec![p[0], p[1], n];
        let expected = [p, generated, multiplied, sum].concat();
        preimage.public_transcript_inputs = expected.clone();
        assert_eq!(preimage.check(ir.as_ir())?, [None]);
        for i in 0..expected.len() {
            preimage.public_transcript_inputs[i] = expected[i] + one;
            refused_in(i, preimage.check(ir.as_ir()), "Public transcript input mismatch for input");
            preimage.public_transcript_inputs[i] = expected[i];
        }
    }

    // Match the native constructor fixtures from jubjub_group_parity.rs.
    // Isolate coordinate admission from all arithmetic and Impact checks.
    let admission = mint_vm_load(json!([
        mint_vm_input("%x"), mint_vm_input("%y"), from, {"op":"output","vals":[]}
    ]))?;
    preimage.public_transcript_inputs.clear();
    for valid in [identity, g, inverse, g2] {
        preimage.public_transcript_outputs = valid.to_vec();
        assert!(preimage.check(admission.as_ir())?.is_empty());
    }
    for invalid in [[zero, zero], [zero, zero - one]] {
        preimage.public_transcript_outputs = invalid.to_vec();
        refused_in(format!("{invalid:?}"), preimage.check(admission.as_ir()), "Cannot build a Jubjub point from");
    }
    println!("Rust point controls: Jubjub coordinates, products, addition, identity and torsion checked");
    Ok(())
}

#[test]
#[ignore = "local upstream ZKIR Jubjub points"]
fn confidential_token_mint_point_controls() -> anyhow::Result<()> {
    check_mint_point_controls()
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
    check_mint_scalar_controls()?;
    check_mint_conversion_controls()?;
    check_mint_digest_controls()?;
    check_mint_point_controls()?;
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
        assert_eq!(
            verifier_key
                .verify(&verifier_parameters, &proof, swapped.into_iter())
                .unwrap_err()
                .to_string(),
            "Invalid outer proof",
            "proof accepted swapped binding and communication commitment",
        );
        let mut changed_write = statement.clone();
        changed_write[298] = changed_write[298] + Fr::from(1u64);
        assert_eq!(
            verifier_key
                .verify(&verifier_parameters, &proof, changed_write.into_iter())
                .unwrap_err()
                .to_string(),
            "Invalid outer proof",
        );

        if memo_present && epoch_present {
            let mut stale = inputs.clone();
            stale.insert("epoch".into(), json!("1"));
            let bad = fixture.prepare(&state, &stale)?;
            assert_eq!(
                check(&bad, &circuit).unwrap_err().to_string(),
                "native circuit assertion or preimage check failed",
                "stale epoch passed upstream guard",
            );
            let old = fixture.pending(&state);
            let alternate = Ciphertext {
                c1: old.c1 + EmbeddedGroupAffine::generator(),
                c2: old.c2 + fixture.key,
            };
            let mut changed_read = inputs.clone();
            insert_ciphertext_inputs(&mut changed_read, "previous", alternate);
            let bad = fixture.prepare(&state, &changed_read)?;
            assert_eq!(
                check(&bad, &circuit).unwrap_err().to_string(),
                "native circuit assertion or preimage check failed",
                "changed pending read passed upstream VM",
            );
        }
        if let Some(case_dir) = std::env::var_os("NOCTIUM_MINT_CASE_DIR") {
            let case_dir = std::path::PathBuf::from(case_dir);
            assert!(case_dir.is_dir(), "case directory must already exist");
            let source_sha = std::env::var("NOCTIUM_MINT_SOURCE_SHA256")?;
            assert_eq!(source_sha.len(), 64, "source digest must be SHA-256");
            let case = json!({
                "schema": 1,
                "sourceSha256": source_sha,
                "artifactSha256": "e883e2521fbf62afc304cc820ad823adde4e98e4de59e051b6687374c1980ea5",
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
