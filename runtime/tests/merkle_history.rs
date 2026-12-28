#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan, check, create_state, field_decimal, load_circuit, prepare,
};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use refusal::refused;
use serde_json::{Value, json};
use serialize::tagged_serialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::PathBuf,
};
use transient_crypto::{curve::Fr, fab::AlignedValueExt};

fn fixture(entry: &str) -> (Plan, CheckedCircuit) {
    let dir = PathBuf::from(std::env::var_os("NOCTIUM_NATIVE_TEST_ARTIFACTS").unwrap());
    let stem = format!("NativeHistoricMerkle.{entry}");
    (
        serde_json::from_slice(&fs::read(dir.join(format!("{stem}.impact.json"))).unwrap())
            .unwrap(),
        load_circuit(fs::File::open(dir.join(format!("{stem}.zkir"))).unwrap()).unwrap(),
    )
}

fn run(
    (plan, circuit): &(Plan, CheckedCircuit),
    inputs: BTreeMap<String, Value>,
    state: &ChargedState<Db>,
) -> Execution {
    let result = prepare(
        plan,
        &inputs,
        state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
    .unwrap_or_else(|error| panic!("{}: {error}", plan.entrypoint));
    check(&result, circuit).unwrap_or_else(|error| panic!("{}: {error}", plan.entrypoint));
    result
}

fn snapshot(state: &ChargedState<Db>) -> (String, String, BTreeSet<String>) {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected state slots")
    };
    let StateValue::Array(node) = slots.get(0).unwrap() else {
        panic!("expected historic tree state")
    };
    let StateValue::BoundedMerkleTree(tree) = node.get(0).unwrap() else {
        panic!("expected native Merkle tree")
    };
    let StateValue::Cell(cursor) = node.get(1).unwrap() else {
        panic!("expected append cursor")
    };
    let StateValue::Map(history) = node.get(2).unwrap() else {
        panic!("expected historic root map")
    };
    let mut count = Vec::new();
    cursor.value_only_field_repr(&mut count);
    assert_eq!(count.len(), 1);
    let roots = history
        .iter()
        .map(|entry| {
            let (key, value) = &*entry;
            assert!(matches!(**value, StateValue::Null));
            let mut fields = Vec::new();
            key.value_only_field_repr(&mut fields);
            assert_eq!(fields.len(), 1);
            field_decimal(fields[0])
        })
        .collect();
    (
        field_decimal(tree.root().unwrap().0),
        field_decimal(count[0]),
        roots,
    )
}

fn state_bytes(state: &ChargedState<Db>) -> Vec<u8> {
    let contract = ContractState::<Db> {
        data: state.clone(),
        ..Default::default()
    };
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).unwrap();
    bytes
}

const FIRST_ROOT: &str =
    "17029979906787068148615464077443109129720490673751283300379954364685288014954";
const READMITTED_ROOT_A: &str =
    "13215055885618065327917326154910964816533955789433976703683535184621717060139";
const READMITTED_ROOT_B: &str =
    "32523408379149808358889668876048890612289254413277665160154548678954358565515";

#[test]
#[ignore = "requires fresh Lean output set via NOCTIUM_NATIVE_TEST_ARTIFACTS"]
fn historic_merkle_readds_an_evicted_root_after_indexed_overwrite() {
    let write_index = fixture("writeFieldIndex");
    let clear_history = fixture("clearHistory");
    let checker = fixture("checkRootOnly");
    let initial = create_state(
        &write_index.0,
        &BTreeMap::from([("claims".into(), json!([]))]),
    )
    .unwrap();
    let genesis = ("0".into(), "0".into(), BTreeSet::from(["0".into()]));
    assert_eq!(snapshot(&initial), genesis);
    let before = state_bytes(&initial);
    exact::refused(
        prepare(
            &write_index.0,
            &BTreeMap::from([("position".into(), json!("4")), ("leaf".into(), json!("7"))]),
            &initial,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        ),
        "MerkleTree insertion index exceeds its capacity",
    );
    assert_eq!(state_bytes(&initial), before);
    assert_eq!(snapshot(&initial), genesis);

    let write = |value: &str, state: &ChargedState<Db>| {
        run(
            &write_index,
            BTreeMap::from([
                ("position".into(), json!("0")),
                ("leaf".into(), json!(value)),
            ]),
            state,
        )
        .after
        .state
    };
    let root_a = write("7", &initial);
    assert_eq!(
        snapshot(&root_a),
        (
            READMITTED_ROOT_A.into(),
            "1".into(),
            BTreeSet::from(["0".into(), READMITTED_ROOT_A.into()])
        )
    );
    let root_b = write("9", &root_a);
    assert_eq!(
        snapshot(&root_b),
        (
            READMITTED_ROOT_B.into(),
            "1".into(),
            BTreeSet::from([
                "0".into(),
                READMITTED_ROOT_A.into(),
                READMITTED_ROOT_B.into()
            ])
        )
    );
    let cleared = run(&clear_history, BTreeMap::new(), &root_b).after.state;
    assert_eq!(
        snapshot(&cleared),
        (
            READMITTED_ROOT_B.into(),
            "1".into(),
            BTreeSet::from([READMITTED_ROOT_B.into()])
        )
    );

    let membership = |state: &ChargedState<Db>, root: &str, expected: bool| {
        let before = state_bytes(state);
        let call = run(
            &checker,
            BTreeMap::from([("expectedRoot".into(), json!(root))]),
            state,
        );
        assert_eq!(call.returns_json()["knownRoot"], expected);
        assert_eq!(
            call.preimage.public_transcript_outputs,
            [Fr::from(u64::from(expected))]
        );
        assert_eq!(state_bytes(&call.after.state), before);
        call
    };
    membership(&cleared, READMITTED_ROOT_B, true);
    let mut evicted = membership(&cleared, READMITTED_ROOT_A, false);
    membership(&cleared, "0", false);
    evicted.preimage.public_transcript_outputs[0] = Fr::from(1u64);
    refused(
        evicted.preimage.check(checker.1.as_ir()),
        "Public transcript input mismatch",
    );

    let readmitted = write("7", &cleared);
    let retained = (
        READMITTED_ROOT_A.into(),
        "1".into(),
        BTreeSet::from([READMITTED_ROOT_A.into(), READMITTED_ROOT_B.into()]),
    );
    assert_eq!(snapshot(&readmitted), retained);
    membership(&readmitted, READMITTED_ROOT_A, true);
    membership(&readmitted, READMITTED_ROOT_B, true);
    membership(&readmitted, "0", false);

    let repeated = write("7", &readmitted);
    assert_eq!(snapshot(&repeated), retained);
    membership(&repeated, READMITTED_ROOT_A, true);
    membership(&repeated, READMITTED_ROOT_B, true);
    membership(&repeated, "0", false);
}

#[test]
#[ignore = "requires fresh Lean output set via NOCTIUM_NATIVE_TEST_ARTIFACTS"]
fn historic_merkle_writes_and_resets_match_pinned_compact() {
    let append_hash = fixture("appendHash");
    let append_field = fixture("appendField");
    let index_hash = fixture("writeHashIndex");
    let index_field = fixture("writeFieldIndex");
    let checker = fixture("checkDigest");
    let standalone = fixture("checkRootOnly");
    let append_and_check = fixture("appendAndCheck");
    let clear_history = fixture("clearHistory");
    let guarded_clear = fixture("guardedClearHistory");
    let reset = fixture("resetTree");
    let initial =
        create_state(&checker.0, &BTreeMap::from([("claims".into(), json!([]))])).unwrap();
    let check_digest = |digest: &str, state: &ChargedState<Db>| {
        let input = BTreeMap::from([("expectedRoot".into(), json!(digest))]);
        let call = run(&checker, input, state);
        assert_eq!(&call.after.state, state);
        call
    };
    let mut first = check_digest("0", &initial);
    assert_eq!(first.returns_json()["knownRoot"], true);
    assert_eq!(first.preimage.public_transcript_outputs[0], Fr::from(1u64));
    first.preimage.public_transcript_outputs[0] = Fr::from(0u64);
    refused(
        first.preimage.check(checker.1.as_ir()),
        "Public transcript input mismatch",
    );
    assert_eq!(
        check_digest("1", &initial).returns_json()["knownRoot"],
        false
    );

    let hash = |byte| json!({"kind":"bytes","values":vec![byte;32]});
    for (digest, expected) in [(FIRST_ROOT, true), ("0", true), ("1", false)] {
        let call = run(
            &append_and_check,
            BTreeMap::from([
                ("expectedRoot".into(), json!(digest)),
                ("leafHash".into(), hash(1)),
            ]),
            &initial,
        );
        assert_eq!(call.returns_json()["knownRoot"], expected);
    }

    let writes = [
        (
            &append_hash,
            BTreeMap::from([("leafHash".into(), hash(1))]),
            "1",
            FIRST_ROOT,
        ),
        (
            &append_field,
            BTreeMap::from([("leaf".into(), json!("256"))]),
            "2",
            "6931440650487741251506177490939322727222034237805487103764299892108796170176",
        ),
        (
            &index_hash,
            BTreeMap::from([
                ("position".into(), json!("3")),
                ("leafHash".into(), hash(2)),
            ]),
            "4",
            "38100625729571630659924408805965211666395418313173951873944772350958507857729",
        ),
        (
            &index_field,
            BTreeMap::from([("position".into(), json!("0")), ("leaf".into(), json!("0"))]),
            "4",
            "46499618928865373917898407405712784146599776628838439995200923554029685295528",
        ),
    ];
    let mut state = initial.clone();
    let mut history = BTreeSet::from(["0".to_owned()]);
    for (operation, inputs, cursor, root) in writes {
        state = run(operation, inputs, &state).after.state;
        history.insert(root.to_owned());
        assert_eq!(
            snapshot(&state),
            (root.into(), cursor.into(), history.clone())
        );
        for digest in &history {
            let read = check_digest(digest, &state);
            assert_eq!(read.returns_json()["knownRoot"], true);
            assert_eq!(read.returns_json()["fullStatus"], cursor == "4");
        }
    }
    exact::refused(
        prepare(
            &index_hash.0,
            &BTreeMap::from([
                ("position".into(), json!("4")),
                ("leafHash".into(), hash(1)),
            ]),
            &state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        ),
        "MerkleTree insertion index exceeds its capacity",
    );

    let (tip, cursor, _) = snapshot(&state);
    let cleared = run(&clear_history, BTreeMap::new(), &state).after.state;
    assert_eq!(
        snapshot(&cleared),
        (tip.clone(), cursor, BTreeSet::from([tip.clone()]))
    );
    for (root, before, expected) in [
        (tip.as_str(), &state, true),
        (FIRST_ROOT, &state, true),
        (FIRST_ROOT, &cleared, false),
    ] {
        let bytes_before = state_bytes(before);
        let mut call = run(
            &standalone,
            BTreeMap::from([("expectedRoot".into(), json!(root))]),
            before,
        );
        assert_eq!(
            call.returns_json(),
            BTreeMap::from([("knownRoot".into(), json!(expected))])
        );
        assert_eq!(state_bytes(&call.after.state), bytes_before);
        assert_eq!(
            call.preimage.public_transcript_outputs,
            [Fr::from(u64::from(expected))]
        );
        call.preimage.public_transcript_outputs[0] = Fr::from(u64::from(!expected));
        refused(
            call.preimage.check(standalone.1.as_ir()),
            "Public transcript input mismatch",
        );
    }
    for digest in history {
        assert_eq!(
            check_digest(&digest, &cleared).returns_json()["knownRoot"],
            digest == tip
        );
    }
    for (active, prior, expected) in [(false, &state, true), (true, &cleared, false)] {
        let call = run(
            &guarded_clear,
            BTreeMap::from([
                ("active".into(), json!(active)),
                ("expectedRoot".into(), json!("0")),
            ]),
            &state,
        );
        assert_eq!(call.returns_json()["knownRoot"], expected);
        assert_eq!(&call.after.state, prior);
    }
    let reset_state = run(&reset, BTreeMap::new(), &cleared).after.state;
    assert_eq!(reset_state, initial);
    assert_eq!(
        snapshot(&reset_state),
        ("0".into(), "0".into(), BTreeSet::from(["0".into()]))
    );
}
