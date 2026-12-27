#[path = "common/refusal.rs"]
mod refusal;
use anyhow::{Context as _, Result};
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Expr, Plan, check,
    control::{InvocationTarget, Session},
    create_state,
    host::{self, Capability, Context, Limits},
    prepare,
    zkir::IrSource,
};
use onchain_runtime::state::StateValue;
use refusal::refused_in;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs::File, path::PathBuf};
use transient_crypto::{curve::Fr, fab::AlignedValueExt};

#[test]
#[ignore = "requires fresh OpaqueEquality artifacts and pinned Compact output"]
fn opaque_equality_matches_compact_and_binds_the_result() -> Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_OPAQUE_EQUALITY_DIR")?);
    let compact: Json = serde_json::from_reader(File::open(std::env::var(
        "NOCTIUM_OPAQUE_EQUALITY_COMPACT",
    )?)?)?;
    assert!(
        compact["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(compact["runtime"], "0.23.0");
    let address = ContractAddress::default();
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let mut unicode_cases = 0;
    for (entry, family) in [("recordString", "strings"), ("recordBytes", "bytes")] {
        let stem = format!("OpaqueEquality.{entry}");
        let plan: Plan =
            serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
        let relation = IrSource::load(File::open(directory.join(format!("{stem}.zkir")))?)?;
        let state = create_state(&plan, &BTreeMap::from([("last".into(), json!(false))]))?;
        let cases: Vec<Json> = if family == "strings" {
            vec![
                json!({"a":"","b":"","same":true}),
                json!({"a":"exact","b":"exact","same":true}),
                json!({"a":"a\0b","b":"a\0b","same":true}),
                json!({"a":"a","b":"a\0b","same":false}),
                json!({"a":"prefix\u{1}","b":"prefix\u{2}","same":false}),
                json!({"a":"left","b":"right","same":false}),
                json!({"a":"é","b":"e\u{301}","same":false,"aHex":"c3a9","bHex":"65cc81"}),
                json!({"a":"é","b":"é","same":true,"aHex":"c3a9","bHex":"c3a9"}),
                json!({"a":"e\u{301}","b":"e\u{301}","same":true,"aHex":"65cc81","bHex":"65cc81"}),
            ]
        } else {
            vec![
                json!({"a":[],"b":[],"same":true}),
                json!({"a":[0,1,255],"b":[0,1,255],"same":true}),
                json!({"a":[65,0,66],"b":[65,0,66],"same":true}),
                json!({"a":[65],"b":[65,0,66],"same":false}),
                json!({"a":[112,114,101,102,105,120,1],"b":[112,114,101,102,105,120,2],"same":false}),
                json!({"a":[65],"b":[66],"same":false}),
            ]
        };
        assert_eq!(
            compact[family],
            json!(cases),
            "pinned Compact equality cases changed"
        );
        for case in &cases {
            let expected = case["same"].as_bool().context("missing expected result")?;
            if let Some(a_hex) = case["aHex"].as_str() {
                let b_hex = case["bHex"].as_str().context("missing UTF-8 byte pin")?;
                let a = case["a"].as_str().context("missing UTF-8 source")?;
                let b = case["b"].as_str().context("missing UTF-8 source")?;
                assert_eq!(hex::encode(a.as_bytes()), a_hex);
                assert_eq!(hex::encode(b.as_bytes()), b_hex);
                match (a_hex, b_hex) {
                    ("c3a9", "65cc81") => assert!(!expected),
                    ("c3a9", "c3a9") | ("65cc81", "65cc81") => assert!(expected),
                    _ => anyhow::bail!("unexpected UTF-8 spelling pair"),
                }
                unicode_cases += 1;
            }
            let inputs = BTreeMap::from(["a", "b"].map(|name| {
                let value = if family == "strings" {
                    json!({"kind":"opaqueString","value":case[name]})
                } else {
                    json!({"kind":"opaqueBytes","values":case[name]})
                };
                (name.to_owned(), value)
            }));
            let execution = prepare(&plan, &inputs, &state, parameters, address)?;
            check(&execution, &relation)?;
            assert_eq!(execution.returns_json()["same"], expected);
            let StateValue::Array(slots) = execution.after.state.get_ref() else {
                anyhow::bail!("missing ledger state");
            };
            let slot = slots.get(0).context("missing Bool Cell")?;
            let StateValue::Cell(cell) = &*slot else {
                anyhow::bail!("expected a Bool Cell");
            };
            let mut fields = Vec::new();
            cell.value_only_field_repr(&mut fields);
            assert_eq!(fields, [Fr::from(u64::from(expected))]);

            if entry == "recordBytes" {
                let control: Json = serde_json::from_reader(File::open(
                    directory.join(format!("{stem}.witness.control.json")),
                )?)?;
                let binding = control["binding"]
                    .as_str()
                    .context("missing witness binding")?;
                let pin = hex::encode(Sha256::digest(binding.as_bytes()));
                let binding: Json = serde_json::from_str(binding)?;
                let mut session = Session::from_json_with_invocation_target(
                    control,
                    inputs.clone(),
                    Context {
                        protocol_version: 1,
                        namespace: "noctium".into(),
                        base_revision: "r0".into(),
                        attempt_id: "d".repeat(64),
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
                        contract_address: hex::encode(address.0.0),
                        entrypoint: entry.into(),
                    }),
                )?;
                assert_eq!(session.advance()?["status"], "completed");
                let completion = session.private_completion(&binding["nativeRelation"])?;
                let witness_inputs = serde_json::from_value(completion["inputs"].clone())?;
                let from_witness = prepare(&plan, &witness_inputs, &state, parameters, address)?;
                check(&from_witness, &relation)?;
                assert_eq!(from_witness.returns_json()["same"], expected);
            }

            let mut altered = plan.clone();
            altered.returns[0].expression = Expr::Bool { value: !expected };
            let changed = prepare(&altered, &inputs, &state, parameters, address)?;
            assert_ne!(
                execution.preimage.communications_commitment,
                changed.preimage.communications_commitment,
            );
            refused_in(
                format_args!("{entry} accepted a flipped public equality result for {case}"),
                changed.preimage.check(&relation),
                "Communications commitment mismatch",
            );
        }
    }
    assert_eq!(
        unicode_cases, 3,
        "expected distinct and equal spelling cases"
    );
    Ok(())
}
