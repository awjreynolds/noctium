#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use anyhow::{Context as _, Result, ensure};
use noctium_runtime::{
    Expr, Plan, check,
    control::{InvocationTarget, Session},
    create_state, field_decimal,
    host::{self, Capability, Context, Limits},
    load_circuit, prepare,
};
use num_bigint::BigUint;
use refusal::refused_in;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::{
    curve::{EmbeddedFr, EmbeddedGroupAffine, Fr},
    hash::transient_hash,
};

type Inputs = BTreeMap<String, Json>;

fn witness_inputs(
    control: Json,
    entrypoint: &str,
    inputs: Inputs,
    expected: bool,
) -> Result<Inputs> {
    let binding = control["binding"].as_str().context("missing binding")?;
    let pin = hex::encode(Sha256::digest(binding.as_bytes()));
    let binding: Json = serde_json::from_str(binding)?;
    let mut session = Session::from_json_with_invocation_target(
        control,
        inputs,
        Context {
            protocol_version: 1,
            namespace: "noctium".into(),
            base_revision: "r0".into(),
            attempt_id: "e".repeat(64),
            capabilities: vec![Capability {
                id: "commit".into(),
                namespace: "noctium".into(),
                key_prefix: "noctium/".into(),
                operations: vec![host::CAS.into()],
            }],
            operations: vec![],
            providers: vec![],
            commit_capability: "commit".into(),
            limits: Limits::default(),
        },
        Some(&pin),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: entrypoint.into(),
        }),
    )?;
    let completed = session.advance()?;
    if completed["status"] != "completed" {
        ensure!(completed["status"] == "failed");
        ensure!(completed["error"]["code"] == "execution_rejected");
        anyhow::bail!("execution_rejected");
    }
    assert_eq!(completed["result"], expected);
    let completion = session.private_completion(&binding["nativeRelation"])?;
    Ok(serde_json::from_value(completion["inputs"].clone())?)
}

fn run_case(
    entry: &str,
    original: &Inputs,
    changed: &Inputs,
    invalid: &[(&str, Json)],
) -> Result<()> {
    let directory = PathBuf::from(std::env::var_os("NOCTIUM_SIGNATURE_BOUNDS_DIR").unwrap());
    let stem = format!("SignatureBounds.{entry}");
    let file = |suffix: &str| directory.join(format!("{stem}.{suffix}"));
    let plan: Plan = serde_json::from_slice(&fs::read(file("impact.json"))?)?;
    let circuit = load_circuit(fs::File::open(file("zkir"))?)?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let invoke = |plan: &Plan, inputs: &Inputs| {
        prepare(
            plan,
            inputs,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )
    };
    let control = if entry.starts_with("witness") {
        Some(serde_json::from_slice::<Json>(&fs::read(file(
            "witness.control.json",
        ))?)?)
    } else {
        None
    };
    for (expected, inputs) in [(false, changed), (true, original)] {
        let native = if let Some(control) = &control {
            witness_inputs(control.clone(), entry, inputs.clone(), expected)?
        } else {
            inputs.clone()
        };
        let execution = invoke(&plan, &native)?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(execution.returns_json()["signatureValid"], expected);
        if expected {
            let mut forged_plan = plan.clone();
            forged_plan.returns[0].expression = Expr::Bool { value: false };
            let forged = invoke(&forged_plan, &native)?;
            assert_eq!(forged.returns_json()["signatureValid"], false);
            refused_in(
                format_args!("{entry} admitted a substituted result"),
                forged.preimage.check(circuit.as_ir()),
                "Communications commitment mismatch",
            );
        }
    }
    for (name, value) in invalid {
        let mut inputs = original.clone();
        inputs.insert((*name).into(), value.clone());
        let expected = match *name {
            "message" => "byte input length mismatch",
            "r" => "Invalid Curve25519Point encoding",
            "s" => "foreign bytes are not canonical",
            "announcement" => "invalid JubjubPoint object",
            "response" => "invalid JubjubScalar object",
            "key" => "helper assertion failed",
            _ => anyhow::bail!("unexpected malformed input {name}"),
        };
        if let Some(control) = &control {
            let reason = if *name == "key" {
                "execution_rejected"
            } else {
                expected
            };
            exact::refused(witness_inputs(control.clone(), entry, inputs, true), reason);
        } else if *name == "key" {
            exact::refused(invoke(&plan, &inputs), expected);
        } else {
            exact::refused(
                invoke(&plan, &inputs),
                &format!("invalid input '{name}': {expected}"),
            );
        }
    }
    Ok(())
}

fn foreign(ty: &str, bytes: Vec<u8>) -> Json {
    json!({"kind":"foreign","type":ty,"bytes":bytes})
}

#[test]
#[ignore = "requires fresh SignatureBounds outputs in NOCTIUM_SIGNATURE_BOUNDS_DIR"]
fn ed25519_full_messages_across_the_old_preimage_limit() -> Result<()> {
    let oracle: Json = serde_json::from_str(include_str!(
        "../../tests/fixtures/ed25519-maximum-message.json"
    ))?;
    let decode = |name: &str| hex::decode(oracle[name].as_str().unwrap());
    // Synthetic upper-bound vector with R = A = the compressed Ed25519 base
    // point. The matching canonical S is (1 + H(R || A || M)) mod q.
    let max_message: Vec<u8> = (0..1024).map(|i| (19 + 73 * i) as u8).collect();
    let mut base = vec![0x66; 32];
    base[0] = 0x58;
    let digest = sha2::Sha512::new()
        .chain_update(&base)
        .chain_update(&base)
        .chain_update(&max_message)
        .finalize();
    let q = (BigUint::from(1u8) << 252usize) + 27742317777372353535851937790883648493u128;
    let mut response = ((BigUint::from_bytes_le(&digest) + 1u8) % q).to_bytes_le();
    response.resize(32, 0);
    for (length, mut message, key, r, s) in [
        (
            960,
            decode("message")?,
            decode("key")?,
            decode("r")?,
            decode("s")?,
        ),
        (
            961,
            decode("compact961Message")?,
            decode("key")?,
            decode("compact961R")?,
            decode("compact961S")?,
        ),
        (1024, max_message, base.clone(), base, response),
    ] {
        assert_eq!(message.len(), length);
        let original = Inputs::from([
            ("message".into(), json!({"kind":"bytes","values":message})),
            ("r".into(), foreign("Curve25519Point", r)),
            ("s".into(), foreign("Curve25519Scalar", s)),
            ("key".into(), foreign("Curve25519Point", key)),
        ]);
        message[length - 1] ^= 1;
        let mut changed = original.clone();
        changed.insert("message".into(), json!({"kind":"bytes","values":message}));
        let mut identity = vec![0; 32];
        identity[0] = 1;
        let invalid = [
            (
                "message",
                json!({"kind":"bytes","values":&message[..length - 1]}),
            ),
            ("key", foreign("Curve25519Point", identity)),
            ("r", foreign("Curve25519Point", vec![0xff; 32])),
            ("s", foreign("Curve25519Scalar", vec![0xff; 32])),
        ];
        for entry in [format!("ed{length}"), format!("witnessEd{length}")] {
            run_case(&entry, &original, &changed, &invalid).with_context(|| entry)?;
        }
    }
    Ok(())
}

fn point(value: EmbeddedGroupAffine) -> Json {
    json!({"kind":"jubjubPoint","x":field_decimal(value.x().unwrap()),"y":field_decimal(value.y().unwrap())})
}

#[test]
#[ignore = "requires fresh SignatureBounds outputs in NOCTIUM_SIGNATURE_BOUNDS_DIR"]
fn schnorr_single_challenge_across_the_old_preimage_limit() -> Result<()> {
    let key = EmbeddedGroupAffine::generator() * EmbeddedFr::from(3u64);
    let announcement = EmbeddedGroupAffine::generator() * EmbeddedFr::from(5u64);
    for count in [1020u64, 1021, 1024] {
        let mut preimage = vec![
            announcement.x().unwrap(),
            announcement.y().unwrap(),
            key.x().unwrap(),
            key.y().unwrap(),
        ];
        preimage.extend((1..=count).map(Fr::from));
        let challenge = transient_hash(&preimage);
        let reduced = EmbeddedFr::from_le_bytes_wide(&challenge.as_le_bytes()).unwrap();
        let response =
            Fr::try_from(EmbeddedFr::from(5u64) + reduced * EmbeddedFr::from(3u64)).unwrap();
        let original = Inputs::from([
            ("announcement".into(), point(announcement)),
            (
                "response".into(),
                json!({"kind":"jubjubScalar", "value":field_decimal(response)}),
            ),
            ("key".into(), point(key)),
            ("lastField".into(), json!(count.to_string())),
        ]);
        let mut changed = original.clone();
        changed.insert("lastField".into(), json!((count + 1).to_string()));
        let invalid = [
            ("key", point(EmbeddedGroupAffine::identity())),
            ("announcement", json!({"kind":"jubjubPoint","x":"1"})),
            ("response", json!({"kind":"bool","value":true})),
        ];
        for entry in [format!("schnorr{count}"), format!("witnessSchnorr{count}")] {
            run_case(&entry, &original, &changed, &invalid).with_context(|| entry)?;
        }
    }
    Ok(())
}
