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
fn damaged_incoming_bundle_does_not_poison_a_retry() {
    let fixture = Fixture::new();
    fixture.assemble("built");
    let bundles = ContractBundleSet::new(vec![fixture.verified("built")]).unwrap();
    let session = fixture.path("session");
    let sources = [("call".to_owned(), fixture.path("built"))];
    let save = || retained_bundles::save(&session, &bundles, &sources);
    for file in files(&fixture.path("built")) {
        let bytes = fs::read(&file).unwrap();
        fs::write(&file, [&bytes[..], b" "].concat()).unwrap();
        assert_eq!(
            save(),
            Err("Cannot save the contract bundle. Nothing sent.")
        );
        fs::write(&file, bytes).unwrap();
        assert_eq!(fs::read_dir(session.join("bundles")).unwrap().count(), 0);
    }
    save().unwrap();
    assert_eq!(
        retained_bundles::load(&session, bundles.identity())
            .unwrap()
            .identity(),
        bundles.identity()
    );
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

struct Supervisor(Result<NodeIdentity, String>);

impl ProjectHost for Supervisor {
    fn node(&self) -> Result<NodeIdentity, String> {
        self.0.clone()
    }
    fn approve(&self, _: &Json) -> bool {
        panic!("asked for approval")
    }
}

fn identity() -> Json {
    json!({
        "endpoint": "http://127.0.0.1:9944", "node": "1".repeat(64),
        "nodeImage": node_image().unwrap(), "relay": "2".repeat(64),
        "relayImage": RELAY_IMAGE, "volume": "noctium-local-chain",
    })
}

fn attempt(
    project: &Path,
    arguments: &[&str],
    node: Result<NodeIdentity, String>,
) -> (String, usize) {
    let request = json!({
        "project": project, "session": project.join("session"), "arguments": arguments,
        "bundles": [], "inputs": "", "parameters": "/absent",
    });
    let request = serde_json::from_value(request).unwrap();
    let connections = std::cell::Cell::new(0);
    let refused = block_on(run_on(request, Supervisor(node), |_| {
        connections.set(connections.get() + 1);
        Err("connected".into())
    }));
    (refused.unwrap_err(), connections.get())
}

#[test]
fn commands_are_refused_before_a_connection() {
    let fixture = Fixture::new();
    let project = fixture.path("");
    let managed = || Ok(serde_json::from_value(identity()).unwrap());
    let (usage, connections) = attempt(&project, &["call"], managed());
    assert!(usage.starts_with("Expected node start|stop|status"));
    assert_eq!(connections, 0);
    assert_eq!(
        attempt(&project, &["read"], managed()),
        ("connected".into(), 1)
    );
    fs::write(
        fixture.path("noctium.networks.json"),
        r#"{"networks":{"public":{}}}"#,
    )
    .unwrap();
    for command in ["read", "call"] {
        let arguments = &[command, "mint"][..if command == "read" { 1 } else { 2 }];
        let refused = attempt(&project, arguments, managed());
        assert_eq!(refused, ("Only local is enabled.".into(), 0));
    }
}

#[test]
fn a_write_needs_the_exact_managed_node_before_it_connects() {
    let fixture = Fixture::new();
    let project = fixture.path("");
    let call = |node| attempt(&project, &["call", "mint"], node);
    let absent = "The managed local node is not complete: network.".to_owned();
    assert_eq!(
        call(Err(absent.clone())),
        (format!("Nothing signed or sent. {absent}"), 0)
    );
    assert_eq!(
        attempt(&project, &["read"], Err(absent)),
        ("connected".into(), 1)
    );
    let known = identity();
    assert_eq!(
        call(serde_json::from_value(known.clone()).map_err(|e| e.to_string())).1,
        1
    );
    for field in known.as_object().unwrap().keys() {
        for value in ["", "other", "http://127.0.0.1:9945", &"g".repeat(64)] {
            let mut other = known.clone();
            other[field] = value.into();
            let node = serde_json::from_value(other).unwrap();
            let refused = "Nothing signed or sent. The managed local node has another identity.";
            assert_eq!(call(Ok(node)), (refused.into(), 0), "{field}");
        }
        let mut other = known.clone();
        other.as_object_mut().unwrap().remove(field);
        crate::refusal::refused_in(
            field,
            serde_json::from_value::<NodeIdentity>(other),
            &format!("missing field `{field}`"),
        );
    }
    let mut same = known;
    same["relay"] = same["node"].clone();
    assert_eq!(call(Ok(serde_json::from_value(same).unwrap())).1, 0);
}

struct Swapped(bool, std::cell::RefCell<Vec<Json>>);

impl ProjectHost for Swapped {
    fn node(&self) -> Result<NodeIdentity, String> {
        let next = self.1.borrow_mut().pop().ok_or("absent")?;
        serde_json::from_value(next).map_err(|error| error.to_string())
    }
    fn approve(&self, _: &Json) -> bool {
        self.0
    }
}

#[test]
fn an_approval_counts_only_for_the_same_node() {
    let managed: NodeIdentity = serde_json::from_value(identity()).unwrap();
    let mut replaced = identity();
    replaced["node"] = "3".repeat(64).into();
    let approved = |answer, nodes: Vec<Json>, managed: Option<&NodeIdentity>| {
        approved_for(&Swapped(answer, nodes.into()), managed, &json!({}))
    };
    assert!(approved(true, vec![identity()], Some(&managed)));
    assert!(!approved(false, vec![identity()], Some(&managed)));
    assert!(!approved(true, vec![replaced], Some(&managed)));
    assert!(!approved(true, vec![], Some(&managed)));
    assert!(!approved(true, vec![], None));
}

#[test]
fn a_contract_names_the_source_inside_its_bundle() {
    let fixture = Fixture::new();
    let built = |folder: &str| {
        let bundles = ContractBundleSet::new(vec![fixture.verified(folder)]).unwrap();
        Contract::new(bundles).unwrap().source()
    };
    let mut recipe = fixture.recipe();
    for file in &mut recipe.files {
        if file.role == Role::Source {
            file.name = "Contract.lean".into();
        }
    }
    crate::bundles::assemble(recipe, &fixture.path("ours")).unwrap();
    let source = fs::read(fixture.path("Contract.lean")).unwrap();
    assert_eq!(built("ours"), Ok(hash(&source)));
    fixture.assemble("other");
    let refused = "The built contract holds no Contract.lean.";
    assert_eq!(built("other"), Err(refused.into()));
}

#[test]
fn conditional_private_write_uses_only_the_declared_wallet_grant() {
    let fixture = Fixture::new();
    fixture.assemble("built");
    let mut contract =
        Contract::new(ContractBundleSet::new(vec![fixture.verified("built")]).unwrap()).unwrap();
    let attempt = "a".repeat(64);
    let stage = json!({"tag":"stage","capability":"WalletB","key":"noctium/WalletB/saved",
        "type":"Native","value":{"tag":"constant","value":"1"}});
    for taken in [true, false] {
        let control = json!({
            "schemaVersion":2,"kind":"host-control","mode":"host","binding":null,"types":[],
            "name":"store","entry":"s0","limits":{"maxSteps":131072},
            "inputs":[{"name":"active","type":"Bool","visibility":"public"}],
            "witnesses":[{"name":"readA","operation":host::READ,"capability":"WalletA",
                "privateKey":"noctium/WalletA/value","parameters":[],"resultType":"Native"}],
            "functions":[{"id":"s0","name":"store","resultType":"Native",
                "parameters":[{"name":"active","type":"Bool"}],"body":[
                {"tag":"if","condition":{"tag":"reference","name":"active"},
                    "yes":if taken {vec![&stage]} else {vec![]},
                    "no":if taken {vec![]} else {vec![&stage]}},
                {"tag":"evaluate","value":{"tag":"witnessCall","name":"readA","site":"readA.1","arguments":[]}},
                {"tag":"return","value":{"tag":"constant","value":"7"}}]}]
        });
        contract.operations.get_mut("call").unwrap().control = Some(control.clone());
        let expected = contract
            .private_cells()
            .unwrap()
            .into_iter()
            .map(|(key, ty)| (private_name(&key), ty))
            .collect();
        let inputs = parse_inputs(r#"{"WalletA_value":"0","WalletB_saved":"2"}"#).unwrap();
        check_inputs(&inputs, &expected).unwrap();
        for active in [false, true] {
            let context = Context::for_control_plan(&control, "test", "r0", &attempt).unwrap();
            let grant = |name: &str| context.capabilities.iter().find(|c| c.id == name).unwrap();
            assert_eq!(grant("WalletB").operations, [host::STAGE]);
            assert_eq!(grant("WalletB").key_prefix, "noctium/WalletB/saved");
            assert_eq!(grant("WalletA").operations, [host::READ]);
            assert_eq!(grant(COMMIT).operations, [host::CAS]);
            let mut session = crate::control::Session::from_json(
                control.clone(),
                BTreeMap::from([("active".into(), json!(active))]),
                context,
            )
            .unwrap();
            let status = session.advance().unwrap();
            let request = &status["request"];
            assert_eq!(request["operation"], host::READ);
            let writes = if active == taken {
                json!({"noctium/WalletB/saved":{"type":"Native","value":"1"}})
            } else {
                json!({})
            };
            assert_eq!(
                session.private_request().unwrap()["invocationWrites"],
                writes
            );
            session
                .resume_typed(
                    serde_json::from_value(json!({
                        "protocolVersion":2,"requestId":request["requestId"],"attemptId":attempt,
                        "operation":host::READ,"capability":"WalletA","schema":request["schema"],
                        "outcome":"value","value":"3"
                    }))
                    .unwrap(),
                )
                .unwrap();
            assert_eq!(session.advance().unwrap()["status"], "completed");
        }
    }
}

#[test]
fn private_cells_get_the_names_of_the_test_interface() {
    assert_eq!(private_name("noctium/Wallet/nonce"), "Wallet_nonce");
    assert_eq!(private_name("noctium/Token.Wallet/nonce"), "Wallet_nonce");
}

#[test]
fn a_write_waits_through_old_blocks_until_a_fresh_one() {
    let waits = |blocks: &[(u64, u64)], limit: usize| {
        let mut heads = blocks.iter().copied();
        let mut waited = 0;
        let result = wait_until_current(
            || heads.next().ok_or("no more blocks".into()),
            || {
                waited += 1;
                waited <= limit
            },
        );
        (result.is_ok(), waited)
    };
    let backlog = [
        (5_000, 9_000),
        (5_006, 9_001),
        (6_000, 9_002),
        (8_990, 9_003),
    ];
    assert_eq!(waits(&backlog, 9), (true, 3));
    assert_eq!(waits(&backlog, 2), (false, 3));
    assert_eq!(waits(&[(8_941, 9_000)], 9), (true, 0));
    assert_eq!(waits(&[(8_940, 9_000), (9_000, 9_000)], 9), (true, 1));
    assert_eq!(waits(&[(9_060, 9_000), (9_001, 9_001)], 9), (true, 1));
}

#[test]
fn approval_names_the_bound_address_separately_from_the_transaction() {
    let authority = project_session::Authority {
        threshold: 1,
        committee: Vec::new(),
        counter: 0,
    };
    let quote = |changes: Option<&Changes>| {
        public_quote(
            Quote {
                address: &"a".repeat(64),
                source: &"c".repeat(64),
                account: "dev-genesis",
                authority: &authority,
                transaction: &"b".repeat(64),
                dust: 1,
                cap: 2,
            },
            changes,
        )
    };
    let upgrade = quote(Some(&Changes {
        verifiers: json!([1]),
        callers: vec!["mint input amount: UInt 32 became UInt 16".into()],
    }));
    assert_eq!(upgrade["changes"], json!([1]));
    assert_eq!(
        upgrade["callers"],
        json!(["mint input amount: UInt 32 became UInt 16"])
    );
    let quote = quote(None);
    assert_eq!(quote["callers"], Json::Null);
    assert_eq!(quote["address"], "a".repeat(64));
    assert_eq!(quote["source"], "c".repeat(64));
    assert_eq!(quote["transaction"], "b".repeat(64));
}

#[test]
fn project_upgrade_refuses_added_removed_or_private_fields() {
    let make = |names: &[(&str, usize)]| {
        let fixture = Fixture::new();
        fixture.assemble_with_conditions(names);
        Contract::new(
            ContractBundleSet::new(names.iter().map(|(n, _)| fixture.verified(n)).collect())
                .unwrap(),
        )
        .unwrap()
    };
    let one = make(&[("a", 1)]);
    let two = make(&[("a", 1), ("b", 1)]);
    assert!(compatible(&one, &two).unwrap_err().contains("b added"));
    assert!(compatible(&two, &one).unwrap_err().contains("b removed"));
    let mut changed = make(&[("a", 2)]);
    assert_eq!(compatible(&one, &changed), Ok(Vec::new()));
    let hosted = |maximum: &str| {
        let mut contract = make(&[("a", 1)]);
        contract.operations.get_mut("a").unwrap().control = Some(json!({
            "witnesses": [], "functions": [],
            "inputs": [{"name":"request","type":"Aggregate:t0","visibility":"private"}],
            "types": [{"id":"t0","schema":{"layout":{"maximum":maximum}}}]
        }));
        contract
    };
    assert_eq!(
        compatible(&hosted("65535"), &hosted("255")),
        Ok(vec!["a input request has another form".into()])
    );
    assert_eq!(compatible(&hosted("255"), &hosted("255")), Ok(Vec::new()));
    changed.operations.get_mut("a").unwrap().control = Some(
        json!({"witnesses":[],"functions":[{"body":[{"tag":"stage","capability":"Test",
            "key":"noctium/Test/x","type":"UInt"}]}]}),
    );
    assert_eq!(
        compatible(&one, &changed),
        Err(
            "Private names or types changed. Restore the private declarations or use deploy --new."
                .into()
        )
    );
}
