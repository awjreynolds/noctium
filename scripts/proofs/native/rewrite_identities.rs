// Included in the temporary aggregate driver by replay-rewrite-identities.py.
fn rewrite_case(
    directory: &std::path::Path,
    operation: &str,
    inputs: &BTreeMap<String, Json>,
) -> Result<noctium_runtime::Execution> {
    let plan: Plan = serde_json::from_slice(&fs::read(
        directory.join(format!("{operation}.impact.json")),
    )?)?;
    prepare(
        &plan,
        inputs,
        &create_state(&plan, &BTreeMap::new())?,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
}

fn rewrite_relation(directory: &std::path::Path, operation: &str) -> Result<IrSource> {
    Ok(IrSource::load(
        fs::read(directory.join(format!("{operation}.zkir")))?.as_slice(),
    )?)
}

#[test]
#[ignore = "requires paired relations in NOCTIUM_REWRITE_DIR"]
fn inspect_payment_modes_reject_at_the_kept_comparison() -> Result<()> {
    let root = PathBuf::from(std::env::var("NOCTIUM_REWRITE_DIR")?);
    let operation = "AggregateSerialization.Codec.inspectPayment";
    let inputs = frame_inputs(&[44, 1, 1, 0, 1, 1, 12, 42, 200, 255]);
    let execution = rewrite_case(&root.join("default"), operation, &inputs)?;
    // The first two private bytes encode the amount 300, the largest accepted value.
    assert_eq!(execution.preimage.private_transcript[0], Fr::from(44u64));

    // "unchecked" replaces the comparisons with true, so their error must disappear there.
    for (mode, checked) in [("default", true), ("reuse", true), ("unchecked", false)] {
        let circuit = rewrite_relation(&root.join(mode), operation)?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        let mut changed = execution.preimage.clone();
        changed.private_transcript[0] = Fr::from(45u64);
        let error = format!("{:?}", changed.check(&circuit).unwrap_err());
        println!("{mode} rejected: {error}");
        assert_eq!(error.contains("Failed direct assertion"), checked, "{mode}: {error}");
    }
    Ok(())
}

#[test]
#[ignore = "requires byte packing relations in NOCTIUM_REWRITE_DIR"]
fn folded_literal_packing_binds_the_literal() -> Result<()> {
    let root = PathBuf::from(std::env::var("NOCTIUM_REWRITE_DIR")?);
    let operation = "HashVectorFold.measureHashVector";
    let payload: Vec<u8> = (0..32).map(|index| (index * 37 + 19) as u8).collect();
    let inputs = BTreeMap::from([("payload".into(), bytes(&payload))]);
    let execution = rewrite_case(&root.join("packing"), operation, &inputs)?;
    let circuit = rewrite_relation(&root.join("packing"), operation)?;
    assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);

    // One changed bit in the folded immediate must reject the same call.
    let changed = rewrite_relation(&root.join("packing-changed"), operation)?;
    let error = format!("{:?}", execution.preimage.check(&changed).unwrap_err());
    println!("changed literal rejected: {error}");
    Ok(())
}
