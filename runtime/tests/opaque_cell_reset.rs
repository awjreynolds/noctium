#[path = "common/refusal.rs"]
mod refusal;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Expr, Plan, check, create_state, evaluate, load_circuit, prepare};
use refusal::refused;
use serde_json::json;
use std::{collections::BTreeMap, fs::File, path::PathBuf};
use transient_crypto::curve::Fr;

#[test]
#[ignore = "requires fresh OpaqueCellReset artifacts in NOCTIUM_OPAQUE_RESET_DIR"]
fn guarded_opaque_reset_clears_canonical_cells_and_binds_returns() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_OPAQUE_RESET_DIR").expect("NOCTIUM_OPAQUE_RESET_DIR"),
    );
    let plan: Plan = serde_json::from_reader(File::open(
        directory.join("OpaqueCellReset.clear.impact.json"),
    )?)?;
    let relation = load_circuit(File::open(directory.join("OpaqueCellReset.clear.zkir"))?)?;
    let text = json!({"kind":"opaqueString","value":"é\0λ"});
    let bytes = json!({"kind":"opaqueBytes","values":[0,1,255]});
    let empty_text = json!({"kind":"opaqueString","value":""});
    let empty_bytes = json!({"kind":"opaqueBytes","values":[]});
    let state = |text, bytes| {
        create_state(
            &plan,
            &BTreeMap::from([("text".into(), text), ("bytes".into(), bytes)]),
        )
    };
    let seeded = state(text.clone(), bytes.clone())?;
    let empty = state(empty_text.clone(), empty_bytes.clone())?;

    for (enabled, expected, text, bytes) in [
        (false, &seeded, text, bytes),
        (true, &empty, empty_text, empty_bytes),
    ] {
        let mut execution = prepare(
            &plan,
            &BTreeMap::from([("enabled".into(), json!(enabled))]),
            &seeded,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        check(&execution, &relation)?;
        assert_eq!(execution.after.state.get_ref(), expected.get_ref());
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([("textAfter".into(), text), ("bytesAfter".into(), bytes)])
        );
        let [guard, text_output, bytes_output] =
            execution.preimage.public_transcript_outputs.as_mut_slice()
        else {
            anyhow::bail!("expected guard followed by two opaque transcript outputs");
        };
        assert_eq!(*guard, Fr::from(u64::from(enabled)));
        if enabled {
            assert_eq!([*text_output, *bytes_output], [Fr::from(0u64); 2]);
        }
        *text_output = *text_output + Fr::from(1u64);
        refused(
            execution.preimage.check(relation.as_ir()),
            "Public transcript input mismatch",
        );
    }

    let invalid: Expr = serde_json::from_value(json!({"tag":"opaqueEmpty","type":"Native"}))?;
    refused(
        evaluate(&invalid, &noctium_runtime::Environment::new()),
        "opaqueEmpty requires OpaqueBytes or OpaqueString",
    );
    Ok(())
}
