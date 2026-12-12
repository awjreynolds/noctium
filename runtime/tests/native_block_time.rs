//! Native block-time operations need current compiler artifacts and the ledger context.
#[cfg(feature = "zkir-321")]
#[test]
#[ignore = "requires fresh NativeBlockTime artifacts in NOCTIUM_BLOCK_TIME_DIR"]
fn strict_and_inclusive_block_time_reads_bind_the_native_result() {
    use base_crypto::time::Timestamp;
    use coin_structure::contract::ContractAddress;
    use noctium_runtime::{
        Plan, PreparationCursor, check, create_state, prepare, prepare_with_context, zkir::IrSource,
    };
    use onchain_runtime::context::QueryContext;
    use serde_json::{Value as Json, json};
    use std::{collections::BTreeMap, fs, path::PathBuf};
    use transient_crypto::curve::Fr;

    let artifacts =
        PathBuf::from(std::env::var_os("NOCTIUM_BLOCK_TIME_DIR").expect("NOCTIUM_BLOCK_TIME_DIR"));
    let plan: Plan = serde_json::from_slice(
        &fs::read(artifacts.join("NativeBlockTime.checkTime.impact.json")).unwrap(),
    )
    .unwrap();
    let circuit_bytes = fs::read(artifacts.join("NativeBlockTime.checkTime.zkir")).unwrap();
    let circuit = IrSource::load(circuit_bytes.as_slice()).unwrap();
    let state = create_state(&plan, &BTreeMap::new()).unwrap();
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = ContractAddress::default();
    let context = |time| {
        let mut context = QueryContext::new(state.clone(), address);
        context.call_context.tblock = Timestamp::from_secs(time);
        context.call_context.tblock_err = 3;
        context
    };
    let inputs = |cutoff: u64, enabled: bool| {
        BTreeMap::<String, Json>::from([
            ("cutoff".into(), json!(cutoff.to_string())),
            ("enabled".into(), json!(enabled)),
        ])
    };

    let compact_max_safe = 9_007_199_254_740_991;
    for (time, cutoff, before, after) in [
        (9, 10, true, false),
        (10, 10, false, false),
        (11, 10, false, true),
        (0, 0, false, false),
        (0, u64::MAX, true, false),
        (compact_max_safe, compact_max_safe, false, false),
        (compact_max_safe, compact_max_safe + 1, true, false),
        (compact_max_safe, compact_max_safe - 1, false, true),
        (u64::MAX, 0, false, true),
        (u64::MAX, u64::MAX, false, false),
    ] {
        let execution =
            prepare_with_context(&plan, &inputs(cutoff, true), context(time), params).unwrap();
        assert_eq!(
            check(&execution, &circuit).unwrap(),
            execution.activity_schedule
        );
        assert_eq!(execution.after.state, state);
        let returns = execution.returns_json();
        assert_eq!(returns["beforeDeadline"], json!(before));
        assert_eq!(returns["afterDeadline"], json!(after));
        assert_eq!(returns["atOrAfterDeadline"], json!(!before));
        assert_eq!(returns["atOrBeforeDeadline"], json!(!after));
    }

    let execution = prepare_with_context(&plan, &inputs(10, true), context(9), params).unwrap();
    let same_side = prepare_with_context(&plan, &inputs(10, true), context(8), params).unwrap();
    assert_eq!(
        execution.preimage.public_transcript_outputs,
        same_side.preimage.public_transcript_outputs
    );
    assert!(
        context(8)
            .query(
                &execution.program,
                None,
                &params.cost_model.runtime_cost_model,
            )
            .is_ok()
    );
    assert!(
        context(10)
            .query(
                &execution.program,
                None,
                &params.cost_model.runtime_cost_model,
            )
            .is_err()
    );

    let late = prepare_with_context(&plan, &inputs(10, true), context(11), params).unwrap();
    assert!(context(10)
        .query(&late.program, None, &params.cost_model.runtime_cost_model)
        .is_err());

    // Replay the earlier two-return deployment at its recorded clock, then
    // replay its prepared comparisons against the finalized call's clock.
    let receipt: Json = serde_json::from_str(include_str!(
        "../../docs/development/native-block-time-localnet-receipt.json"
    )).unwrap();
    let records = receipt["records"].as_array().unwrap();
    assert_eq!(records.len(), 3);
    let historical = std::env::var_os("NOCTIUM_RETAINED_BLOCK_TIME_DIR").map(|dir| {
        use sha2::{Digest, Sha256};
        let path = PathBuf::from(dir);
        let ir = fs::read(path.join("NativeBlockTime.checkTime.zkir")).unwrap();
        assert_eq!(receipt["circuitSha256"], hex::encode(Sha256::digest(&ir)));
        let plan: Plan = serde_json::from_slice(
            &fs::read(path.join("NativeBlockTime.checkTime.impact.json")).unwrap(),
        ).unwrap();
        (plan, IrSource::load(ir.as_slice()).unwrap())
    });
    for record in records {
        let oracle = &record["sourceOracle"];
        let seconds = |value: &Json| value.as_str().unwrap().parse::<u64>().unwrap();
        let source = context(seconds(&oracle["finalizedContextTimestamp"]));
        let enabled = record["enabled"].as_bool().unwrap();
        let args = inputs(seconds(&record["cutoff"]), enabled);
        let prepared = prepare_with_context(&plan, &args, source.clone(), params).unwrap();
        check(&prepared, &circuit).unwrap();
        for name in ["beforeDeadline", "afterDeadline"] {
            assert_eq!(prepared.returns_json()[name], oracle[name]);
        }
        if let Some((old_plan, old_ir)) = &historical {
            let old = prepare_with_context(old_plan, &args, source, params).unwrap();
            check(&old, old_ir).unwrap();
            assert_eq!(old.after.state, prepared.after.state);
            for (name, actual) in old.returns_json() {
                assert_eq!(actual, prepared.returns_json()[&name]);
            }
        }
        let replay = context(seconds(&record["call"]["timestamp"]))
            .query(&prepared.program, None, &params.cost_model.runtime_cost_model).unwrap();
        assert_eq!(replay.context.state, state);
        assert_eq!(record["nativeStateUnchanged"], true);
    }

    let mut corrupted = prepare_with_context(&plan, &inputs(10, true), context(9), params).unwrap();
    let block_time_output = corrupted
        .preimage
        .public_transcript_outputs
        .last_mut()
        .expect("block-time kernel output");
    *block_time_output = *block_time_output + Fr::from(1u64);
    assert!(corrupted.preimage.check(&circuit).is_err());

    let error = prepare(&plan, &inputs(10, true), &state, params, address)
        .err()
        .expect("active time comparison requires an explicit context");
    assert!(
        error
            .to_string()
            .contains("requires explicit block context")
    );
    let mut cursor =
        PreparationCursor::new(&plan, &inputs(10, true), &state, params, address).unwrap();
    let cursor_error = (0..plan.operations.len())
        .find_map(|_| cursor.step().err())
        .expect("cursor time comparison requires an explicit context");
    assert!(
        cursor_error
            .to_string()
            .contains("requires explicit block context")
    );

    let inactive = prepare(&plan, &inputs(10, false), &state, params, address).unwrap();
    assert_eq!(
        check(&inactive, &circuit).unwrap(),
        inactive.activity_schedule
    );
    assert_eq!(inactive.after.state, state);
    assert_eq!(inactive.returns_json()["beforeDeadline"], json!(false));
    assert_eq!(inactive.returns_json()["afterDeadline"], json!(false));
    assert_eq!(inactive.returns_json()["atOrAfterDeadline"], json!(false));
    assert_eq!(inactive.returns_json()["atOrBeforeDeadline"], json!(false));
}
