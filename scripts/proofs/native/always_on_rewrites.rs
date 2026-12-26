// Included in the temporary aggregate driver by replay-always-on-rewrites.py.
#[test]
#[ignore = "requires baseline and shipped relations in NOCTIUM_REWRITE_DIR"]
fn always_on_rewrites_keep_both_verdicts() -> Result<()> {
    let root = PathBuf::from(std::env::var("NOCTIUM_REWRITE_DIR")?);
    let payload: Vec<u8> = (0..32).map(|index| (index * 37 + 19) as u8).collect();
    let cases = [
        // A payment of 300, the largest accepted amount, then 301.
        (
            "AggregateSerialization.Codec.inspectPayment",
            frame_inputs(&[44, 1, 1, 0, 1, 1, 12, 42, 200, 255]),
            Some("Failed direct assertion"),
        ),
        // A private payload, then one with a changed limb and the same commitment.
        (
            "HashVectorFold.measureHashVector",
            BTreeMap::from([("payload".into(), bytes(&payload))]),
            None,
        ),
    ];
    for (operation, inputs, expected) in cases {
        let execution = rewrite_case(&root.join("default"), operation, &inputs)?;
        let mut errors = Vec::new();
        for mode in ["before", "default"] {
            let circuit = rewrite_relation(&root.join(mode), operation)?;
            assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
            let mut changed = execution.preimage.clone();
            changed.private_transcript[0] = changed.private_transcript[0] + Fr::from(1u64);
            let error = format!("{:?}", changed.check(&circuit).unwrap_err());
            let message = error.lines().next().unwrap_or_default().to_owned();
            println!("{mode} rejected: {operation}: {message}");
            errors.push(message);
        }
        assert_eq!(
            errors[0], errors[1],
            "{operation} rejects for another reason"
        );
        if let Some(expected) = expected {
            assert!(errors[0].contains(expected), "{operation}: {}", errors[0]);
        }
    }
    Ok(())
}
