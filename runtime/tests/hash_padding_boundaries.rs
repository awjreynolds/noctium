#[path = "common/refusal.rs"]
mod refusal;
use noctium_runtime::load_circuit;
use noctium_runtime::{Expr, Plan, check, create_state, prepare};
use refusal::refused;
use serde_json::{Value, json};
use sha2::{Digest, Sha512};
use sha3::Keccak256;
use std::collections::BTreeMap;
use std::{fs, path::PathBuf};

#[test]
#[ignore = "requires fresh HashPaddingBoundaries artifacts and pinned Compact oracle"]
fn boundary_hashes_match_compact_and_standard_digests() -> anyhow::Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_HASH_PADDING_DIR")?);
    let oracle: Value =
        serde_json::from_slice(&fs::read(std::env::var("NOCTIUM_HASH_PADDING_COMPACT")?)?)?;
    assert!(
        oracle["compactVersion"]
            .as_str()
            .is_some_and(|pin| pin.starts_with("0.38.0 (d542da7d7"))
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["wrongWidthRejected"], true);
    let rows = oracle["results"].as_array().expect("Compact results");
    let widths = [
        ("sha111", 111),
        ("sha112", 112),
        ("keccak135", 135),
        ("keccak136", 136),
    ];
    assert_eq!(rows.len(), widths.len() * 2);
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let bytes = |values: &[u8]| json!({"kind":"bytes","values":values});
    let input = |payload: &[u8]| BTreeMap::from([("payload".into(), bytes(payload))]);

    for (pair, (entry, width)) in widths.into_iter().enumerate() {
        let stem = format!("HashPaddingBoundaries.{entry}");
        let plan: Plan =
            serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
        let circuit = load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
        let state = create_state(&plan, &BTreeMap::new())?;
        let mut original_digest = None;
        for changed in [false, true] {
            let row = &rows[pair * 2 + usize::from(changed)];
            let mut payload: Vec<u8> = (0..width).map(|index| index as u8).collect();
            if changed {
                payload[width - 1] ^= 128;
            }
            assert_eq!(row["entry"], entry);
            assert_eq!(row["changed"], changed);
            assert_eq!(row["input"], json!(payload));
            let digest = hex::decode(row["digest"].as_str().expect("Compact digest"))?;
            let standard = if entry.starts_with("sha") {
                Sha512::digest(&payload).to_vec()
            } else {
                Keccak256::digest(&payload).to_vec()
            };
            assert_eq!(digest, standard, "{entry}, changed={changed}");
            let inputs = input(&payload);
            let execution = prepare(&plan, &inputs, &state, params, address)?;
            check(&execution, &circuit)?;
            assert_eq!(
                execution.returns_json(),
                BTreeMap::from([("digest".into(), bytes(&digest))])
            );
            assert_eq!(execution.after.state, state);
            if changed {
                let previous = original_digest.take().expect("original digest");
                assert_ne!(digest, previous);
                refused(
                    prepare(
                        &plan,
                        &input(&payload[..width - 1]),
                        &state,
                        params,
                        address,
                    ),
                    "invalid input 'payload': byte input length mismatch",
                );

                let mut forged = plan.clone();
                let output = forged
                    .returns
                    .iter_mut()
                    .find(|output| output.name == "digest")
                    .unwrap();
                output.expression = Expr::BytesLiteral {
                    length: digest.len(),
                    values: previous,
                };
                let altered = prepare(&forged, &inputs, &state, params, address)?;
                assert_ne!(
                    altered.returns_json()["digest"],
                    execution.returns_json()["digest"]
                );
                refused(
                    altered.preimage.check(circuit.as_ir()),
                    "Communications commitment mismatch",
                );
            } else {
                original_digest = Some(digest);
            }
        }
    }
    Ok(())
}
