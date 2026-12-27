/// Rows that the VM refuses although the circuit constraint of the row alone allows them. The
/// Lean relation keeps these tests apart in `Tested`, so each one is confirmed here on an
/// accepted call. An accepted row of the same kind shows that the insertion itself is allowed.
fn check_inserted_rows(
    execution: &noctium_runtime::Execution,
    circuit: &IrSource,
    wide: &str,
    bit: &str,
) -> anyhow::Result<()> {
    let less_than = |a: &str, b: &str, bits: u32| {
        json!({"op": "less_than", "a": a, "b": b, "bits": bits,
            "output": "%inserted"})
    };
    let read = |guard: &str| {
        json!({"op": "public_input", "guard": guard, "type": "Scalar<BLS12-381>",
            "output": "%inserted"})
    };
    let cases = [
        (less_than(bit, "0x01", 1), None),
        (less_than(wide, "0x01", 1), Some("Bit bound failed")),
        (less_than("0x01", wide, 1), Some("Bit bound failed")),
        (less_than(bit, "0x02", 1), Some("Bit bound failed")),
        (json!({"op": "assert", "cond": "0x01"}), None),
        (
            json!({"op": "assert", "cond": wide}),
            Some("Expected boolean"),
        ),
        (read("0x00"), None),
        (read(wide), Some("Expected boolean")),
    ];
    let original = serde_json::to_value(circuit)?;
    for (row, refusal) in cases {
        let mut altered = original.clone();
        let rows = altered["instructions"].as_array_mut().expect("rows");
        let end = rows.len() - 1;
        rows.insert(end, row.clone());
        let altered: IrSource = serde_json::from_value(altered)?;
        let found = execution
            .preimage
            .check(&altered)
            .err()
            .map(|error| format!("{error:#}"));
        let expected = match (&found, refusal) {
            (None, None) => true,
            (Some(error), Some(reason)) => error.contains(reason),
            _ => false,
        };
        anyhow::ensure!(expected, "inserted row {row}: {found:?}");
    }
    Ok(())
}
