#[path = "common/refusal.rs"]
mod refusal;
use noctium_runtime::{MODULUS, witness::Registry};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{env, fs, path::PathBuf};

#[test]
#[ignore = "requires MerklePathRootNoLeafHash and FixedByteMerklePath witness control artifacts"]
fn merkle_provider_checks_the_path_identity_and_native_sibling_field() -> anyhow::Result<()> {
    let entry = |sibling: &str, goes_left: bool| {
        json!({"kind":"struct", "id":"MerkleTreePathEntry", "fields":[
            {"name":"sibling","value":{"kind":"struct","id":"MerkleTreeDigest","fields":[
                {"name":"field","value":{"kind":"native","value":sibling}}
            ]}},
            {"name":"goes_left","value":{"kind":"bool","value":goes_left}}
        ]})
    };
    for (directory, stem, path_id, leaf) in [
        (
            "NOCTIUM_MERKLE_PATH_TYPES_DIR",
            "MerklePathRootNoLeafHashSource.digest",
            "MerklePathRootNoLeafHash.Path",
            json!({"kind":"native","value":"5"}),
        ),
        (
            "NOCTIUM_FIXED_BYTE_MERKLE_PATH_DIR",
            "FixedByteMerklePath.root",
            "FixedByteMerklePath.Path",
            json!({"kind":"bytes","values":[1, 128, 0, 255]}),
        ),
    ] {
        let path = PathBuf::from(env::var(directory)?).join(format!("{stem}.witness.control.json"));
        let control: Json = serde_json::from_slice(&fs::read(path)?)?;
        let token = control["witnesses"][0]["resultType"].as_str().unwrap();
        let mut registry = Registry::default();
        for declaration in control["types"].as_array().unwrap() {
            let id = declaration["id"].as_str().unwrap();
            registry.register_json(
                &format!("Aggregate:{id}"),
                &serde_json::to_vec(&declaration["schema"])?,
            )?;
        }
        let value = json!({"kind":"struct", "id":path_id, "fields":[
            {"name":"leaf","value":leaf},
            {"name":"path","value":{"kind":"vector","items":[entry("17",true),entry("29",false)]}}
        ]});
        registry.validate(token, &value)?;

        let mut wrong_path = value.clone();
        wrong_path["id"] = json!("Other.Path");
        refused(
            registry.validate(token, &wrong_path),
            "aggregate nominal type mismatch",
        );

        for (field, reason) in [
            (MODULUS, "aggregate scalar outside declared range"),
            ("017", "expected canonical aggregate scalar decimal"),
        ] {
            let mut malformed = value.clone();
            malformed["fields"][1]["value"]["items"][0] = entry(field, true);
            refused(registry.validate(token, &malformed), reason);
        }
    }
    Ok(())
}
