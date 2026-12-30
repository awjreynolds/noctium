use super::Failure;
use anyhow::{Context, Result, ensure};
use noctium_runtime::{CheckedCircuit, zkir::Instruction};
use transient_crypto::proofs::{ProofPreimage, Zkir};

pub(super) fn refuses(
    circuit: &CheckedCircuit,
    preimage: &ProofPreimage,
    any_constraint: bool,
) -> Result<bool> {
    enough_values(circuit, preimage)?;
    match preimage.check(circuit.as_ir()) {
        Ok(_) => Ok(false),
        Err(error) if constraint_failed(&error, any_constraint) => Ok(true),
        Err(error) => Err(error).context(Failure::DirectCheck),
    }
}

fn enough_values(
    circuit: &CheckedCircuit,
    preimage: &transient_crypto::proofs::ProofPreimage,
) -> Result<()> {
    let (mut public, mut private) = (0, 0);
    for instruction in circuit.instructions.iter() {
        match instruction {
            Instruction::PublicInput {
                guard: None, val_t, ..
            } => public += val_t.encoded_len(),
            Instruction::PrivateInput {
                guard: None, val_t, ..
            } => private += val_t.encoded_len(),
            _ => (),
        }
    }
    ensure!(
        public <= preimage.public_transcript_outputs.len(),
        "the circuit reads more ledger values than the call has"
    );
    ensure!(
        private <= preimage.private_transcript.len(),
        "the circuit reads more private values than the call has"
    );
    Ok(())
}

fn constraint_failed(error: &anyhow::Error, any_constraint: bool) -> bool {
    error.chain().map(ToString::to_string).any(|text| {
        text == "Failed direct assertion"
            || any_constraint
                && [
                    "Bit bound failed",
                    "Equality constraint failed",
                    "cannot invert zero",
                    "Expected boolean, found",
                ]
                .iter()
                .any(|constraint| text.starts_with(constraint))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::Value as Json;

    fn small_circuit(rows: &[Json]) -> CheckedCircuit {
        let relation = serde_json::json!({
            "version": noctium_runtime::profile::zkir_version(),
            "inputs": [], "outputs": [], "do_communications_commitment": false,
            "instructions": rows
        });
        noctium_runtime::load_circuit(relation.to_string().as_bytes()).unwrap()
    }

    fn small_preimage(private: u64) -> transient_crypto::proofs::ProofPreimage {
        transient_crypto::proofs::ProofPreimage {
            inputs: vec![],
            private_transcript: vec![private.into()],
            public_transcript_inputs: vec![],
            public_transcript_outputs: vec![],
            binding_input: 0.into(),
            communications_commitment: None,
            key_location: transient_crypto::proofs::KeyLocation(std::borrow::Cow::Borrowed(
                "small",
            )),
            inner_proofs: vec![],
        }
    }

    #[test]
    fn a_circuit_that_reads_more_values_than_the_call_has_is_refused() {
        let circuit = |guard: Json| {
            small_circuit(&[
                serde_json::json!({"op":"private_input","type":"Scalar<BLS12-381>","guard":null,"output":"%flag"}),
                serde_json::json!({"op":"public_input","type":"Scalar<BLS12-381>","guard":guard,"output":"%read"}),
                serde_json::json!({"op":"output","vals":[]}),
            ])
        };
        let preimage = small_preimage(0);
        assert!(enough_values(&circuit("%flag".into()), &preimage).is_ok());
        let refusal = enough_values(&circuit(Json::Null), &preimage).unwrap_err();
        assert_eq!(
            refusal.to_string(),
            "the circuit reads more ledger values than the call has"
        );
    }

    #[test]
    fn only_a_failed_constraint_counts_as_the_refusal_of_a_refused_call() {
        let input = serde_json::json!({"op":"private_input","type":"Scalar<BLS12-381>","guard":null,"output":"%x"});
        let end = serde_json::json!({"op":"output","vals":[]});
        let failing = |row: Json, value: u64| {
            small_preimage(value)
                .check(small_circuit(&[input.clone(), row, end.clone()]).as_ir())
                .unwrap_err()
        };
        for (row, value) in [
            (
                serde_json::json!({"op":"constrain_bits","val":"%x","bits":8}),
                256,
            ),
            (
                serde_json::json!({"op":"constrain_eq","a":"%x","b":"0x01"}),
                2,
            ),
            (
                serde_json::json!({"op":"constrain_to_boolean","val":"%x"}),
                2,
            ),
            (serde_json::json!({"op":"inv","a":"%x","output":"%y"}), 0),
        ] {
            let error = failing(row, value);
            assert!(constraint_failed(&error, true), "{error}");
            assert!(!constraint_failed(&error, false), "{error}");
        }
        let assertion = failing(serde_json::json!({"op":"assert","cond":"%x"}), 0);
        assert!(constraint_failed(&assertion, true) && constraint_failed(&assertion, false));
        let statement = failing(
            serde_json::json!({"op":"impact","guard":"0x01","inputs":["%x"]}),
            3,
        );
        assert!(!constraint_failed(&statement, true), "{statement}");
    }
}
