#[path = "point.rs"]
pub(super) mod point;
use anyhow::{Result, ensure};
use noctium_runtime::{MAX_TRANSIENT_HASH_FIELDS, canonical_field, field_decimal};
use transient_crypto::{curve::Fr, hash::transient_hash};

const REVISION: &str = "e95ea686c5c586be7607af360b24f8e296cf6114";

fn check_library() -> Result<()> {
    let lock = include_str!("../../../Cargo.lock");
    let mut packages = lock.split("[[package]]");
    ensure!(
        packages
            .clone()
            .any(|row| row.starts_with("\nname = \"noctium-runtime\"\n")
                && row
                    .lines()
                    .any(|line| line == " \"midnight-transient-crypto 4.0.0\",")),
        "unexpected transient hash dependency"
    );
    ensure!(
        packages.any(|row| row.starts_with(&format!(
            "\nname = \"midnight-transient-crypto\"\nversion = \"4.0.0\"\nsource = \"git+https://github.com/midnightntwrk/midnight-ledger?tag=ledger-10.1.0.0-rc.2#{REVISION}\"\n"
        ))),
        "unexpected transient hash revision"
    );
    ensure!(
        field_decimal(transient_hash(&[Fr::from(7u64)]))
            == "38736647962766302285471997525105643408071412124637099941878267108985079060536",
        "unexpected transient hash implementation"
    );
    Ok(())
}

pub(super) fn run(curve: bool) -> Result<()> {
    check_library()?;
    if curve {
        return point::run(REVISION).map_err(|_| anyhow::anyhow!("invalid native curve request"));
    }
    let values: Vec<String> = serde_json::from_reader(std::io::stdin().lock())?;
    ensure!(
        values.len() <= MAX_TRANSIENT_HASH_FIELDS,
        "too many test hash inputs"
    );
    let fields = values
        .iter()
        .map(|value| canonical_field(value))
        .collect::<Result<Vec<_>>>()?;
    print!("{REVISION} {}", field_decimal(transient_hash(&fields)));
    Ok(())
}
