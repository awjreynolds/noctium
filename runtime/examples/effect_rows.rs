use noctium_runtime::load_circuit;
use rand::{Rng, SeedableRng, rngs::StdRng};
use serde_json::json;
use std::borrow::Cow;
use transient_crypto::{
    curve::Fr,
    proofs::{KeyLocation, ProofPreimage},
};

fn main() {
    let mut rng = StdRng::seed_from_u64(197);
    for i in 0..2048 {
        let bits = match i % 8 {
            0 => 248,
            1 => 255,
            2 => 256,
            _ => rng.gen_range(1..=64),
        };
        let value = rng.r#gen::<u64>();
        let mut rows = vec![
            json!({"op":"private_input","type":"Scalar<BLS12-381>","guard":null,"output":"%x"}),
        ];
        let wire = match i % 11 {
            0 => "%undefined",
            1 => {
                rows.push(json!({"op":"jubjub_scalar_from_native","native":"%x","output":"%s"}));
                "%s"
            }
            _ => "%x",
        };
        rows.push(json!({"op":"constrain_bits","val":wire,"bits":bits}));
        let source = serde_json::to_string(&rows).unwrap();
        rows.push(json!({"op":"output","vals":[]}));
        let relation = json!({
            "version":noctium_runtime::profile::zkir_version(),
            "inputs":[],"outputs":[],"do_communications_commitment":false,
            "instructions":rows
        });
        let circuit = load_circuit(relation.to_string().as_bytes()).unwrap();
        let result = ProofPreimage {
            inputs: vec![],
            private_transcript: vec![Fr::from(value)],
            public_transcript_inputs: vec![],
            public_transcript_outputs: vec![],
            binding_input: Fr::from(42),
            communications_commitment: None,
            key_location: KeyLocation(Cow::Borrowed("effect-rows")),
            inner_proofs: vec![],
        }
        .check(circuit.as_ir());
        println!("{value}\t{source}\t{}", result.is_ok());
    }
}
