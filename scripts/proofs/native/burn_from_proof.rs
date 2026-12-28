// Optional offline check for the same first-use and existing-counter executions
// exported by burn_from.rs. Keep keys, statements and proofs in memory.
fn prove_burn_history(
    circuit: &CheckedCircuit,
    initial: &ChargedState<Db>,
    first: &noctium_runtime::Execution,
    second: &noctium_runtime::Execution,
    srs: &std::path::Path,
) -> anyhow::Result<()> {
    use futures::executor::block_on;
    use ledger::structure::{ProofVersioned, INITIAL_PARAMETERS};
    use noctium_runtime::assembly::{assemble_checked_calls, CheckedNativeCall, NativeIntent};
    use noctium_runtime::proof::TrustedParameters;
    use onchain_runtime::state::{ContractOperation, ContractState};
    use onchain_runtime::{context::QueryContext, state::EntryPointBuf};
    use rand::{rngs::OsRng, Rng};
    use serialize::tagged_serialize;
    use std::sync::OnceLock;
    use transient_crypto::{
        proofs::{
            KeyLocation, ParamsVerifier, Proof, ProofPreimage, ProverKey, ProvingKeyMaterial,
            ProvingProvider, Resolver, Zkir,
        },
        repr::FieldRepr,
    };

    // One in-memory circuit per intent. Capture the actual statement returned
    // by the prover before comparing with the ledger's attached call below.
    #[derive(Clone, Copy)]
    struct BurnProvider<'a> {
        circuit: &'a CheckedCircuit,
        params: &'a TrustedParameters,
        prover: &'a ProverKey<noctium_runtime::zkir::IrSource>,
        location: &'a KeyLocation,
        keys: &'a ProvingKeyMaterial,
        openings: [Fr; 2],
        proved: &'a [OnceLock<(Vec<Fr>, Vec<Option<usize>>)>; 2],
    }
    impl Resolver for BurnProvider<'_> {
        async fn resolve_key(
            &self,
            key: KeyLocation,
        ) -> std::io::Result<Option<ProvingKeyMaterial>> {
            Ok((key == *self.location).then(|| self.keys.clone()))
        }
    }
    impl ProvingProvider for BurnProvider<'_> {
        async fn check(&self, preimage: &ProofPreimage) -> anyhow::Result<Vec<Option<usize>>> {
            Ok(preimage.check(self.circuit.as_ir())?)
        }
        async fn prove(
            self,
            preimage: &ProofPreimage,
            binding: Option<Fr>,
        ) -> anyhow::Result<Proof> {
            let mut bound = preimage.clone();
            bound.binding_input = binding.expect("missing ledger binding");
            let (proof, fields, activity) = self
                .circuit
                .prove(OsRng, self.params, self.prover.clone(), &bound)
                .await?;
            assert_eq!(fields[0], bound.binding_input);
            assert_eq!(&bound.key_location, self.location);
            let (_, opening) = bound.communications_commitment.unwrap();
            let index = self
                .openings
                .iter()
                .position(|o| *o == opening)
                .expect("unknown opening");
            assert!(self.proved[index].set((fields, activity)).is_ok());
            Ok(proof)
        }
        fn split(&mut self) -> Self {
            *self
        }
        fn resolver(&self) -> &impl Resolver {
            self
        }
    }

    const K16: &str = "09c877216d6589b370263e18af40a030a901b41a7a7c37ef58c9901db41f05c6";
    assert_eq!(circuit.k(), 16);
    let bytes = std::fs::read(srs)?;
    let parameters = TrustedParameters::from_bytes(&bytes, 16, K16)?;
    let verifier_parameters = ParamsVerifier::read(bytes.as_slice())?;
    let (prover, verifier) = block_on(circuit.keygen(&parameters))?;
    let mut keys = ProvingKeyMaterial {
        prover_key: vec![],
        verifier_key: vec![],
        ir_source: vec![],
    };
    tagged_serialize(&prover, &mut keys.prover_key)?;
    tagged_serialize(&verifier, &mut keys.verifier_key)?;
    tagged_serialize(circuit.as_ir(), &mut keys.ir_source)?;
    let entry = EntryPointBuf(b"burnFrom".to_vec());
    let mut contract = ContractState::<Db>::default();
    contract.data = initial.clone();
    contract.operations = contract
        .operations
        .insert(entry.clone(), ContractOperation::new(Some(verifier), None));
    let location =
        KeyLocation(format!("{}:burnFrom", hex::encode(first.after.address.0 .0)).into());
    let openings: [Fr; 2] = OsRng.r#gen();
    assert_ne!(openings[0], openings[1]);
    let mut calls = [
        (&contract.data, first, openings[0]),
        (&first.after.state, second, openings[1]),
    ]
    .map(|(before, execution, opening)| CheckedNativeCall {
        execution,
        circuit,
        initial_context: QueryContext::new(before.clone(), execution.after.address),
        entry_point: entry.clone(),
        communication_commitment_rand: opening,
    });
    let intent = assemble_checked_calls(&calls, &INITIAL_PARAMETERS, 1_800_000_000, &mut OsRng)?;
    calls.reverse();
    let stale = assemble_checked_calls(&calls, &INITIAL_PARAMETERS, 1_800_000_000, &mut OsRng)
        .err()
        .expect("accepted reversed burn history");
    assert_eq!(
        stale.to_string(),
        "native call starts from stale contract state"
    );
    let proved = [OnceLock::new(), OnceLock::new()];
    let provider = BurnProvider {
        circuit,
        params: &parameters,
        prover: &prover,
        proved: &proved,
        keys: &keys,
        location: &location,
        openings,
    };
    let (_, attached) = block_on(intent.prove(
        1,
        provider,
        &INITIAL_PARAMETERS.cost_model.runtime_cost_model,
    ))?;
    assert_eq!(attached.binding_commitment, intent.binding_commitment);
    assert_eq!(attached.calls().count(), 2);
    assert_eq!(intent.calls().count(), 2);
    let other = NativeIntent::empty(&mut OsRng, intent.ttl);
    let mut previous = None;
    for (index, (prepared, call)) in intent.calls().zip(attached.calls()).enumerate() {
        let (execution, supply, skipped) = [(first, 10u64, 0), (second, 7u64, 9)][index];
        let opening = openings[index];
        let schedule = &execution.activity_schedule;
        assert_eq!(schedule.len(), 93);
        assert_eq!(schedule.iter().flatten().count(), skipped);
        let operation = contract
            .operations
            .get(&call.entry_point)
            .expect("missing registered burnFrom");
        let verifier = operation.v4_vk().expect("missing V4 key");
        assert_eq!(call.address, execution.after.address);
        assert_eq!(call.entry_point.0, b"burnFrom");
        let ProofVersioned::V4(proof) = &call.proof else {
            anyhow::bail!("missing v4 proof")
        };
        let public = call.public_inputs(attached.binding_commitment.into())?;
        let different = call.public_inputs(other.binding_commitment.into())?;
        assert_ne!(public[0], different[0]);
        assert_eq!(public[1..], different[1..]);
        assert_ne!(public[0], Fr::from(0u64));
        let ledger::structure::ProofPreimageVersioned::V2(preimage) = &prepared.proof else {
            anyhow::bail!("missing prepared preimage")
        };
        let commitment = prepared.communication_commitment;
        assert_eq!(
            preimage.communications_commitment,
            Some((commitment, opening))
        );
        assert_eq!(commitment, call.communication_commitment);
        let mut statement = vec![public[0], commitment];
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
        let (fields, activity) = proved[index].get().expect("missing prover statement");
        assert_eq!(fields, &statement);
        assert_eq!(public, statement);
        assert_eq!(activity, schedule);
        verifier.verify(&verifier_parameters, proof, statement.iter().copied())?;
        let mut unbound = statement.clone();
        unbound[0] = Fr::from(0u64);
        assert_eq!(
            verifier
                .verify(&verifier_parameters, proof, unbound.into_iter())
                .unwrap_err()
                .to_string(),
            "Invalid outer proof",
        );
        assert_eq!(
            verifier
                .verify(&verifier_parameters, proof, different.into_iter())
                .unwrap_err()
                .to_string(),
            "Invalid outer proof",
        );
        if let Some((old_proof, old_statement)) = previous.take() {
            assert_eq!(
                verifier
                    .verify(&verifier_parameters, &old_proof, statement.iter().copied())
                    .unwrap_err()
                    .to_string(),
                "Invalid outer proof",
            );
            assert_eq!(
                verifier
                    .verify(&verifier_parameters, proof, old_statement)
                    .unwrap_err()
                    .to_string(),
                "Invalid outer proof",
            );
        }
        for index in [0, 1, written].into_iter().chain(padding) {
            let mut changed = statement.clone();
            changed[index] = changed[index] + Fr::from(1u64);
            assert_eq!(
                verifier
                    .verify(&verifier_parameters, proof, changed.into_iter())
                    .unwrap_err()
                    .to_string(),
                "Invalid outer proof",
                "accepted altered burnFrom public field {index}",
            );
        }
        previous = Some((proof.clone(), statement.into_iter()));
        println!("burnFrom K16 verified: supply {supply}, {skipped} skipped groups");
    }
    println!("burnFrom: two attached proofs verified under one intent");
    Ok(())
}
