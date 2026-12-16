// Optional offline check for the same first-use and existing-counter executions
// exported by burn_from.rs. Keep keys, statements and proofs in memory.
fn prove_burn_history(
    circuit: &IrSource,
    first: &noctium_runtime::Execution,
    second: &noctium_runtime::Execution,
    srs: &std::path::Path,
) -> anyhow::Result<()> {
    use futures::executor::block_on;
    use noctium_runtime::proof::TrustedParameters;
    use rand::rngs::OsRng;
    use transient_crypto::{
        proofs::{ParamsVerifier, Zkir},
        repr::FieldRepr,
    };

    const K16: &str = "09c877216d6589b370263e18af40a030a901b41a7a7c37ef58c9901db41f05c6";
    assert_eq!(circuit.k(), 16);
    let bytes = std::fs::read(srs)?;
    let parameters = TrustedParameters::from_bytes(&bytes, 16, K16)?;
    let verifier_parameters = ParamsVerifier::read(bytes.as_slice())?;
    let (prover, verifier) = block_on(circuit.keygen(&parameters))?;
    let mut previous = None;
    for (execution, supply, skipped) in [(first, 10u64, 0), (second, 7u64, 9)] {
        let schedule = &execution.activity_schedule;
        assert_eq!(schedule.len(), 93);
        assert_eq!(schedule.iter().flatten().count(), skipped);
        let (commitment, _) = execution.preimage.communications_commitment.unwrap();
        let mut statement = vec![execution.preimage.binding_input, commitment];
        let mut active = execution.program.iter();
        let mut padding = Vec::new();
        for group in schedule {
            match group {
                None => active
                    .next()
                    .expect("missing active operation")
                    .field_repr(&mut statement),
                Some(width) => {
                    assert!(*width > 0);
                    padding.push(statement.len());
                    statement.extend(std::iter::repeat_n(Fr::from(0u64), *width));
                }
            }
        }
        assert!(active.next().is_none());
        assert_eq!(statement.len(), 432);
        let written = statement.len() - 2;
        assert_eq!(statement[written], Fr::from(supply));
        let (proof, proved, activity) =
            block_on(circuit.prove(OsRng, &parameters, prover.clone(), &execution.preimage))?;
        assert_eq!(proved, statement);
        assert_eq!(&activity, schedule);
        verifier.verify(&verifier_parameters, &proof, statement.iter().copied())?;
        if let Some((old_proof, old_statement)) = previous.take() {
            assert!(verifier
                .verify(&verifier_parameters, &old_proof, statement.iter().copied())
                .is_err());
            assert!(verifier
                .verify(&verifier_parameters, &proof, old_statement)
                .is_err());
        }
        for index in [0, 1, written].into_iter().chain(padding) {
            let mut changed = statement.clone();
            changed[index] = changed[index] + Fr::from(1u64);
            assert!(
                verifier
                    .verify(&verifier_parameters, &proof, changed.into_iter())
                    .is_err(),
                "accepted altered burnFrom public field {index}"
            );
        }
        previous = Some((proof, statement.into_iter()));
        println!("burnFrom K16 verified: supply {supply}, {skipped} skipped groups");
    }
    Ok(())
}
