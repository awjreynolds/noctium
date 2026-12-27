use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{Plan, check, create_state, field_decimal, prepare, zkir::IrSource};
use serde_json::json;
use std::{collections::BTreeMap, env, fs::File, path::PathBuf};
use transient_crypto::{curve::Fr, hash::transient_hash};

#[test]
#[ignore = "requires fresh EligibilityEscrow.release artifacts in NOCTIUM_ELIGIBILITY_ESCROW_DIR"]
fn eligibility_gates_one_conserved_public_credit() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        env::var_os("NOCTIUM_ELIGIBILITY_ESCROW_DIR").expect("NOCTIUM_ELIGIBILITY_ESCROW_DIR"),
    );
    let plan: Plan = serde_json::from_reader(File::open(
        directory.join("EligibilityEscrow.release.impact.json"),
    )?)?;
    let circuit = IrSource::load(File::open(
        directory.join("EligibilityEscrow.release.zkir"),
    )?)?;
    assert!(noctium_runtime::profile::validate_plan(
        plan.target.as_deref(),
        plan.target_profile.as_ref(),
    ));
    assert_eq!(plan.entrypoint, "release");

    // Compute the commitment independently of the generated plan.
    let tag = field_decimal(transient_hash(&[17u64, 9, 7].map(Fr::from)));
    let request = |beneficiary: u64, credential: u64| {
        BTreeMap::from([
            ("beneficiary".into(), json!(beneficiary.to_string())),
            ("tag".into(), json!(tag)),
            ("credential".into(), json!(credential.to_string())),
        ])
    };
    let state = |registered: &str, locked: u64, credited: u64, payee: u64| {
        create_state(
            &plan,
            &BTreeMap::from([
                ("eligibilityTag".into(), json!(registered)),
                ("locked".into(), json!(locked.to_string())),
                ("credited".into(), json!(credited.to_string())),
                ("payee".into(), json!(payee.to_string())),
            ]),
        )
    };
    let call = |args: &_, ledger: &_| {
        prepare(
            &plan,
            args,
            ledger,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    let authorized = request(7, 9);
    let funded = noctium_runtime::constructor::deployment_state(
        &plan,
        &BTreeMap::from([
            ("eligibilityTag".into(), json!(tag)),
            ("locked".into(), json!("42")),
        ]),
    )?;
    assert_eq!(funded, state(&tag, 42, 0, 0)?);
    let mut execution = call(&authorized, &funded)?;
    assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
    assert!(execution.returns().is_empty());
    let paid = state(&tag, 0, 42, 7)?;
    assert_eq!(execution.after.state.get_ref(), paid.get_ref());
    assert_eq!(execution.preimage.private_transcript, [Fr::from(9u64)]);

    for (label, args, ledger) in [
        ("wrong credential", request(7, 8), &funded),
        ("redirected credit", request(8, 9), &funded),
        (
            "wrong registration",
            authorized.clone(),
            &state("0", 42, 0, 0)?,
        ),
        (
            "existing credit",
            authorized.clone(),
            &state(&tag, 42, 1, 7)?,
        ),
        ("empty escrow", authorized.clone(), &state(&tag, 0, 0, 0)?),
        ("replay", authorized, &execution.after.state),
    ] {
        let rejected = call(&args, ledger)?;
        let error = check(&rejected, &circuit).expect_err(label);
        assert_eq!(
            error.to_string(),
            "native circuit assertion or preimage check failed",
            "{label}"
        );
    }

    // The original request and witness stay fixed. Editing the public credit
    // alone must invalidate the same native preimage.
    let payloads = &mut execution.preimage.public_transcript_inputs;
    // Slot 2 is the penultimate write. Each write has two five-field
    // pushes (slot and stored value) followed by a one-field insert.
    let credit = payloads.len() - 22;
    assert_eq!(payloads[credit + 4], Fr::from(2u64));
    assert_eq!(payloads[credit + 5], Fr::from(0x11u64));
    assert_eq!(payloads[credit + 9], Fr::from(42u64));
    assert_eq!(payloads[credit + 10], Fr::from(0x91u64));
    payloads[credit + 9] = Fr::from(41u64);
    let error = check(&execution, &circuit).expect_err("substituted public credit");
    assert_eq!(
        error.to_string(),
        "native circuit assertion or preimage check failed"
    );
    Ok(())
}
