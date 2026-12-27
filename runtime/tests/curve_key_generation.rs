use noctium_runtime::zkir::IrSource;
use serde_json::{Value as Json, json};
use std::panic::{AssertUnwindSafe, catch_unwind};
use transient_crypto::proofs::Zkir;

const FIXED: &str = "https://github.com/midnightntwrk/midnight-zk/issues/757 looks fixed, remove \
    Noctium/Backend/KeyGeneration.lean and this test";

fn layout(curve: &str, instructions: &[Json]) -> Result<u8, String> {
    let scalar = json!({"name": "%scalar", "type": format!("Scalar<{curve}>")});
    let mut all = vec![
        json!({"op": "ec_mul_generator", "scalar": "%scalar", "output": "%product"}),
        json!({"op": "into_coordinates", "point": "%product", "outputs": ["%x", "%y"]}),
    ];
    all.extend_from_slice(instructions);
    all.push(json!({"op": "output", "vals": []}));
    let relation = json!({
        "version": {"major": 4, "minor": 0}, "inputs": [scalar], "outputs": [],
        "do_communications_commitment": false, "instructions": all,
    });
    let relation = IrSource::load(relation.to_string().as_bytes()).expect("the relation loads");
    catch_unwind(AssertUnwindSafe(|| relation.k())).map_err(|payload| {
        let message = payload.downcast_ref::<String>();
        message.expect("a panic message").clone()
    })
}

#[test]
fn zkir_still_refuses_the_circuits_that_the_compiler_refuses() {
    let inverse = json!({"op": "inv", "a": "%x", "output": "%result"});
    let rebuild = json!({"op": "from_coordinates", "inputs": ["%x", "%y"], "output": "%result"});
    for (curve, instruction, reason) in [
        ("Secp256k1", &inverse, "error_if_known_and"),
        ("Secp256r1", &inverse, "error_if_known_and"),
        ("Curve25519", &inverse, "error_if_known_and"),
        ("Secp256k1", &rebuild, "invalid coordinates"),
        ("Secp256r1", &rebuild, "invalid coordinates"),
    ] {
        match layout(curve, std::slice::from_ref(instruction)) {
            Ok(k) => panic!("{curve} {instruction}: ZKIR now lays this out with k {k}: {FIXED}"),
            Err(message) => assert!(
                message.contains(reason),
                "{curve} {instruction}: expected {reason:?}, but found: {message}"
            ),
        }
    }
}

#[test]
fn zkir_lays_out_the_same_product_without_that_step() {
    for curve in ["Secp256k1", "Secp256r1", "Curve25519"] {
        layout(curve, &[]).unwrap_or_else(|message| panic!("{curve}: {message}"));
    }
}
