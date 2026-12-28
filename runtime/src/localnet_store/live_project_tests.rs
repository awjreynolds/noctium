use super::*;
use crate::bundles::Fixture;
use futures::executor::block_on;
use std::fs;

fn stored() -> (Fixture, PathBuf, String) {
    let fixture = Fixture::new();
    fixture.assemble("built");
    let bundles = ContractBundleSet::new(vec![fixture.verified("built")]).unwrap();
    let session = fixture.path("session");
    let sources = [("call".to_owned(), fixture.path("built"))];
    for _ in 0..2 {
        retained_bundles::save(&session, &bundles, &sources).unwrap();
    }
    let identity = bundles.identity().to_owned();
    (fixture, session, identity)
}

fn files(folder: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    for entry in fs::read_dir(folder).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            found.extend(files(&path));
        } else {
            found.push(path);
        }
    }
    found
}

#[test]
fn a_saved_bundle_loads_only_while_every_file_is_unchanged() {
    let (fixture, session, identity) = stored();
    let damaged = "The saved contract bundle is missing or changed. Restore the session directory.";
    let load = || retained_bundles::load(&session, &identity).map(|set| set.identity().to_owned());
    assert_eq!(load().unwrap(), identity);
    fs::remove_dir_all(fixture.path("built")).unwrap();
    assert_eq!(load().unwrap(), identity);
    let folder = session.join("bundles").join(&identity);
    let saved = files(&folder);
    assert!(saved.len() > 6);
    for file in &saved {
        let bytes = fs::read(file).unwrap();
        for changed in [bytes[1..].to_vec(), [&bytes[..], b" "].concat()] {
            fs::write(file, changed).unwrap();
            assert_eq!(load(), Err(damaged), "{}", file.display());
        }
        fs::remove_file(file).unwrap();
        assert_eq!(load(), Err(damaged), "{}", file.display());
        fs::write(file, bytes).unwrap();
    }
    fs::write(folder.join("call/extra"), []).unwrap();
    assert_eq!(load(), Err(damaged));
    fs::remove_file(folder.join("call/extra")).unwrap();
    assert_eq!(load().unwrap(), identity);
    let other = "f".repeat(64);
    assert_eq!(
        retained_bundles::load(&session, &other).err(),
        Some(damaged)
    );
    fs::rename(&folder, session.join("bundles").join(&other)).unwrap();
    assert_eq!(
        retained_bundles::load(&session, &other).err(),
        Some(damaged)
    );
}

#[test]
fn a_missing_or_changed_proving_file_is_named_before_any_use() {
    let fixture = Fixture::new();
    let folder = fixture.path("parameters");
    let load = || block_on(Proving::load(&folder, &[9])).err().unwrap();
    let names = ledger::dust::DUST_EXPECTED_FILES
        .iter()
        .map(|(name, _, _)| folder.join(name))
        .collect::<Vec<_>>();
    for name in &names {
        fs::create_dir_all(name.parent().unwrap()).unwrap();
        fs::write(name, b"dust").unwrap();
    }
    for name in &names {
        fs::remove_file(name).unwrap();
        assert_eq!(load(), format!("Missing proving file {}.", name.display()));
        fs::write(name, b"dust").unwrap();
    }
    assert_eq!(
        load(),
        format!("A proving file in {} is changed.", folder.display())
    );
    let cache = ProofCache::new(folder.clone(), "http://127.0.0.1:1/".parse().unwrap()).unwrap();
    assert_eq!(
        cache.missing_parameters(&[9, 12]),
        Some(folder.join("bls_midnight_2p9"))
    );
    fs::write(folder.join("bls_midnight_2p9"), []).unwrap();
    assert_eq!(
        cache.missing_parameters(&[9, 12]),
        Some(folder.join("bls_midnight_2p12"))
    );
    assert_eq!(cache.missing_parameters(&[9]), None);
}

#[test]
fn refused_inputs_name_the_field_and_never_its_value() {
    let expected = BTreeMap::from([
        ("amount".to_owned(), "UIntRange<256>".to_owned()),
        ("flag".to_owned(), "Bool".to_owned()),
    ]);
    let check = |value: Json| {
        let given: Fields = serde_json::from_value(value).unwrap();
        check_inputs(&given, &expected)
    };
    assert_eq!(check(json!({"amount": "255", "flag": true})), Ok(()));
    for (given, message) in [
        (json!({"flag": true}), "Missing input amount."),
        (json!({"amount": "1"}), "Missing input flag."),
        (
            json!({"amount": "1", "flag": true, "other": "77"}),
            "Unknown input other.",
        ),
        (
            json!({"amount": "256", "flag": true}),
            "Input amount is not a UIntRange<256> value.",
        ),
        (
            json!({"amount": "1", "flag": "77"}),
            "Input flag is not a Bool value.",
        ),
    ] {
        assert_eq!(check(given), Err(message.to_owned()));
    }
    assert!(parse_inputs("").unwrap().is_empty());
    for text in [r#"{"amount":"77","amount":"78"}"#, "[77]", "{77"] {
        crate::refusal::refused_in(
            text,
            parse_inputs(text).map(|_| ()),
            "Inputs must be one JSON object with unique names.",
        );
    }
}

#[test]
fn commands_are_refused_before_a_connection() {
    let fixture = Fixture::new();
    let run = |arguments: &[&str]| {
        let request = json!({
            "project": fixture.path(""), "session": fixture.path("session"),
            "arguments": arguments, "bundles": [], "inputs": "", "parameters": "/absent",
        });
        block_on(super::run(serde_json::from_value(request).unwrap(), |_| {
            panic!("asked for approval")
        }))
        .unwrap_err()
    };
    assert!(run(&["call"]).starts_with("Expected node start|stop|status"));
    fs::write(
        fixture.path("noctium.networks.json"),
        r#"{"networks":{"public":{}}}"#,
    )
    .unwrap();
    assert_eq!(run(&["read"]), "Only local is enabled.");
}

#[test]
fn private_cells_get_the_names_of_the_test_interface() {
    assert_eq!(private_name("noctium/Wallet/nonce"), "Wallet_nonce");
    assert_eq!(private_name("noctium/Token.Wallet/nonce"), "Wallet_nonce");
}

#[test]
fn a_write_waits_until_the_finalized_block_is_current() {
    let head = |height, seconds| Head { height, seconds };
    let stopped = head(10, 1_000);
    for (first, latest, now, current) in [
        (stopped, stopped, 1_059, true),
        (stopped, stopped, 1_060, false),
        (stopped, head(11, 5_000), 5_059, true),
        (stopped, head(11, 5_000), 9_000, false),
        (head(11, 5_000), head(12, 5_006), 9_000, true),
        (head(11, 5_000), head(11, 5_000), 9_000, false),
        (stopped, head(11, 1_060), 9_000, false),
    ] {
        assert_eq!(is_current(first, latest, now), current, "{now}");
    }
}
