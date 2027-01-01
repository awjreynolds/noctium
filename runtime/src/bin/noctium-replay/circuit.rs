use super::Failure;
use anyhow::{Context, Result, bail, ensure};
use noctium_runtime::{CheckedCircuit, zkir::Instruction};

pub(super) fn refuses(
    circuit: &CheckedCircuit,
    values: (usize, usize),
    judged: impl FnOnce() -> Result<()>,
    any_constraint: bool,
) -> Result<bool> {
    enough_values(circuit, values)?;
    match judged() {
        Ok(()) => Ok(false),
        Err(error) if constraint_failed(&error, any_constraint) => Ok(true),
        Err(error) => match other_constraint(&error) {
            Some(constraint) => bail!(
                "{} The circuit stopped at \"{constraint}\", not at an assertion.",
                Failure::DirectCheck
            ),
            None => Err(error).context(Failure::DirectCheck),
        },
    }
}

/// Refuses a circuit that reads more values than a call has.
pub(super) fn enough_values(
    circuit: &CheckedCircuit,
    (ledger_values, private_values): (usize, usize),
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
        public <= ledger_values,
        "the circuit reads more ledger values than the call has"
    );
    ensure!(
        private <= private_values,
        "the circuit reads more private values than the call has"
    );
    Ok(())
}

const OTHER_CONSTRAINTS: [&str; 4] = [
    "Bit bound failed",
    "Equality constraint failed",
    "cannot invert zero",
    "Expected boolean, found",
];

/// Returns the fixed start of Midnight's text, without the values behind it.
fn other_constraint(error: &anyhow::Error) -> Option<&'static str> {
    OTHER_CONSTRAINTS.into_iter().find(|constraint| {
        let mut texts = error.chain().map(ToString::to_string);
        texts.any(|text| text.starts_with(constraint))
    })
}

fn constraint_failed(error: &anyhow::Error, any_constraint: bool) -> bool {
    let mut texts = error.chain().map(ToString::to_string);
    texts.any(|text| text == "Failed direct assertion")
        || any_constraint && other_constraint(error).is_some()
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
        assert!(enough_values(&circuit("%flag".into()), (0, 1)).is_ok());
        let refusal = enough_values(&circuit(Json::Null), (0, 1)).unwrap_err();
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
            let text = error.to_string();
            let start = other_constraint(&error).unwrap();
            assert!(text.starts_with(start) && !start.contains(char::is_numeric));
            let verdict = refuses(
                &small_circuit(std::slice::from_ref(&end)),
                (0, 0),
                || Err(error),
                false,
            )
            .unwrap_err();
            assert_eq!(
                verdict.to_string(),
                format!(
                    "{} The circuit stopped at \"{start}\", not at an assertion.",
                    Failure::DirectCheck
                )
            );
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
