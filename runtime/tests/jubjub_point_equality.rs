#![cfg(feature = "zkir-321")]

use noctium_runtime::{Plan, check, create_state, field_decimal, prepare, zkir::IrSource};
use serde_json::json;
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::curve::EmbeddedGroupAffine;

#[test]
#[ignore = "requires fresh JubjubPointEquality artifacts in NOCTIUM_JUBJUB_EQUALITY_DIR"]
fn jubjub_equality_distinguishes_inverse_and_default() -> anyhow::Result<()> {
    let root = PathBuf::from(env::var("NOCTIUM_JUBJUB_EQUALITY_DIR")?);
    let plan: Plan = serde_json::from_reader(fs::File::open(
        root.join("JubjubPointEquality.compare.impact.json"),
    )?)?;
    let relation = IrSource::load(fs::File::open(
        root.join("JubjubPointEquality.compare.zkir"),
    )?)?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let point = |p: EmbeddedGroupAffine| {
        json!({
            "kind":"jubjubPoint","x":field_decimal(p.x().unwrap()),"y":field_decimal(p.y().unwrap())
        })
    };
    let g = EmbeddedGroupAffine::generator();
    let identity = EmbeddedGroupAffine::identity();
    for (a, b, equal, at_identity) in [
        (g, g, true, false),
        (g, -g, false, false),
        (g, g + g, false, false),
        (identity, g, false, true),
        (identity, identity, true, true),
    ] {
        let execution = prepare(
            &plan,
            &BTreeMap::from([
                ("leftPoint".into(), point(a)),
                ("rightPoint".into(), point(b)),
            ]),
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )?;
        check(&execution, &relation)?;
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([
                ("equal".into(), json!(equal)),
                ("atIdentity".into(), json!(at_identity)),
                (
                    "identity".into(),
                    json!({"kind":"jubjubPoint","x":"0","y":"1"})
                )
            ])
        );
    }
    Ok(())
}
