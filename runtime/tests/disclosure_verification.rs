#[path = "common/refusal.rs"]
mod refusal;
use futures::executor::block_on;
use noctium_runtime::{CheckedCircuit, load_circuit, proof::TrustedParameters};
use rand::rngs::OsRng;
use refusal::{refused, refused_in};
use std::{borrow::Cow, env, fs, path::PathBuf};
use transient_crypto::{
    curve::Fr,
    proofs::{KeyLocation, ParamsVerifier, Proof, ProofPreimage, Zkir},
};

const K9_SHA256: &str = "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";
const BINDING: u64 = 7;

fn release(secret: u64, expected: u64, released: u64) -> ProofPreimage {
    ProofPreimage {
        inputs: vec![],
        private_transcript: vec![Fr::from(secret)],
        public_transcript_inputs: vec![Fr::from(expected), Fr::from(released)],
        public_transcript_outputs: vec![Fr::from(expected)],
        binding_input: Fr::from(BINDING),
        communications_commitment: None,
        key_location: KeyLocation(Cow::Borrowed("authorizedRelease")),
        inner_proofs: vec![],
    }
}

fn authorized_release() -> CheckedCircuit {
    let directory = PathBuf::from(
        env::var_os("NOCTIUM_DISCLOSURE_DIR")
            .expect("set NOCTIUM_DISCLOSURE_DIR to the output of examples/Disclosure.lean"),
    );
    load_circuit(fs::File::open(directory.join("authorizedRelease.zkir")).unwrap()).unwrap()
}

#[test]
#[ignore = "requires fresh examples/Disclosure.lean output in NOCTIUM_DISCLOSURE_DIR"]
fn authorized_release_refuses_a_value_other_than_the_secret() {
    let circuit = authorized_release();
    release(42, 42, 42).check(circuit.as_ir()).unwrap();
    for (secret, expected, released, reason) in [
        (43, 42, 42, "Failed direct assertion"),
        (42, 42, 43, "Public transcript input mismatch"),
        (256, 256, 256, "Bit bound failed"),
    ] {
        refused_in(
            format!("secret {secret}, expected {expected}, released {released}"),
            release(secret, expected, released).check(circuit.as_ir()),
            reason,
        );
    }
}

#[test]
#[ignore = "requires fresh examples/Disclosure.lean output and the K9 parameters"]
fn authorized_release_proof_binds_every_public_field() {
    let circuit = authorized_release();
    let bytes = fs::read(
        env::var_os("NOCTIUM_DISCLOSURE_PROOF_PARAMETERS")
            .expect("set NOCTIUM_DISCLOSURE_PROOF_PARAMETERS to the K9 parameter file"),
    )
    .unwrap();
    let parameters = TrustedParameters::from_bytes(&bytes, circuit.k(), K9_SHA256).unwrap();
    let verifier_parameters = ParamsVerifier::read(bytes.as_slice()).unwrap();
    let (prover, verifier) = block_on(circuit.keygen(&parameters)).unwrap();
    let (proof, statement, _) =
        block_on(circuit.prove(OsRng, &parameters, prover, &release(42, 42, 42))).unwrap();
    assert_eq!(statement, [BINDING, 42, 42].map(Fr::from));
    verifier
        .verify(&verifier_parameters, &proof, statement.iter().copied())
        .unwrap();
    for (index, field) in ["binding input", "public parameter", "released output"]
        .into_iter()
        .enumerate()
    {
        let mut changed = statement.clone();
        changed[index] = Fr::from(43u64);
        refused_in(
            field,
            verifier.verify(&verifier_parameters, &proof, changed.into_iter()),
            "Invalid outer proof",
        );
    }
    let mut damaged = Proof::from_bytes(proof.bytes.clone());
    *damaged.bytes.last_mut().unwrap() ^= 1;
    refused(
        verifier.verify(&verifier_parameters, &damaged, statement.into_iter()),
        "Invalid outer proof",
    );
}
