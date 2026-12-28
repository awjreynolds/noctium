#[path = "common/refusal.rs"]
mod refusal;

use anyhow::{Context, Result, ensure};
use base_crypto::{
    cost_model::CostDuration,
    fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom},
    hash::HashOutput,
};
use coin_structure::{
    coin::{Info, Nonce, PublicAddress, PublicKey, ShieldedTokenType},
    contract::ContractAddress,
    transfer::{Recipient, SenderEvidence},
};
use ledger::structure::{INITIAL_PARAMETERS, LedgerParameters};
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan, ShieldedAction, Value, WalletCoins,
    assembly::CheckedNativeCall,
    check,
    constructor::deployment_state,
    create_state, field_decimal,
    foreign::{ForeignFamily, ForeignRole, ForeignType, ForeignValue},
    load_circuit, prepare_with_context, shielded_offers,
};
use onchain_runtime::{
    context::{Effects, QueryContext},
    state::{ChargedState, ContractState, EntryPointBuf, StateValue},
};
use rand::{SeedableRng, rngs::StdRng};
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use serialize::{Serializable, tagged_serialize};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::{
    curve::{EmbeddedGroupAffine, Fr},
    encryption,
};
use zswap::ledger::State;

const OWNER: ContractAddress = ContractAddress(HashOutput([4; 32]));
const NATIVE: [u8; 32] = [0; 32];
const CIRCUIT: &str = "native circuit assertion or preimage check failed";
const MEMBERSHIP: &str = "native map membership query rejected";
const OVERSPENT: &str = "unsigned subtraction underflow";
const TOO_LARGE: &str = "unsigned value outside declared type";
const NO_PARENT: &str = "missing map path key";
const TRANSCRIPT: &str = "native state transcript rejected (spent nullifier or state mismatch)";
const MODULUS: &str =
    "52435875175126190479447740508185965837690552500527637822603658699938581184513";
const NONCE: &[u8] = b"midnight:kernel:nonce_evolve";
const POT: usize = 1;
const COINS: usize = 2;
const QUEUE: usize = 3;
const BAG: usize = 4;

type Inputs = Vec<(&'static str, Json)>;

fn open(entry: &str, suffix: &str) -> Result<fs::File> {
    let directory = PathBuf::from(env::var("NOCTIUM_COINS_DIR")?);
    let entry = if entry.contains('.') {
        entry.to_owned()
    } else {
        format!("Coins.{entry}")
    };
    let path = directory.join(format!("{entry}.{suffix}"));
    fs::File::open(&path).with_context(|| path.display().to_string())
}

fn plan(entry: &str) -> Result<Json> {
    Ok(serde_json::from_reader(open(entry, "impact.json")?)?)
}

fn circuit(entry: &str) -> Result<CheckedCircuit> {
    load_circuit(open(entry, "zkir")?)
}

fn bytes(value: [u8; 32]) -> Json {
    json!({"kind":"bytes","values":value})
}

fn coin(nonce: u8, color: [u8; 32], value: u128) -> Info {
    Info {
        nonce: Nonce(HashOutput([nonce; 32])),
        type_: ShieldedTokenType(HashOutput(color)),
        value,
    }
}

fn offered(coin: &Info, key: u8) -> Inputs {
    vec![
        ("offered_nonce", bytes(coin.nonce.0.0)),
        ("offered_color", bytes(coin.type_.0.0)),
        ("offered_value", json!(coin.value.to_string())),
        ("key", bytes([key; 32])),
    ]
}

fn empty() -> Result<ChargedState<Db>> {
    let zero = bytes([0; 32]);
    let config = [
        ("balance", json!("0")),
        ("pot", json!({"nonce":zero, "color":zero, "value":"0"})),
        ("coins", json!([])),
        ("queue", json!([])),
        ("bag", json!([])),
    ];
    let plan: Plan = serde_json::from_value(plan("deposit")?)?;
    create_state(
        &plan,
        &config.map(|(name, value)| (name.into(), value)).into(),
    )
}

fn execute(plan: Json, inputs: &Inputs, state: &ChargedState<Db>) -> Result<Execution> {
    execute_from(plan, inputs, state, None, &INITIAL_PARAMETERS)
}

fn execute_from(
    plan: Json,
    inputs: &Inputs,
    state: &ChargedState<Db>,
    caller: Option<ContractAddress>,
    parameters: &LedgerParameters,
) -> Result<Execution> {
    let plan: Plan = serde_json::from_value(plan)?;
    let inputs: BTreeMap<String, Json> = inputs
        .iter()
        .map(|(name, value)| ((*name).into(), value.clone()))
        .collect();
    let mut context = QueryContext::new(state.clone(), OWNER);
    context.call_context.caller = caller.map(PublicAddress::Contract);
    prepare_with_context(&plan, &inputs, context, parameters)
}

fn run(entry: &str, inputs: &Inputs, state: &ChargedState<Db>) -> Result<Execution> {
    let execution = execute(plan(entry)?, inputs, state)?;
    check(&execution, &circuit(entry)?).context("circuit")?;
    Ok(execution)
}

fn run_in_two_parts(entry: &str, inputs: &Inputs, state: &ChargedState<Db>) -> Result<Execution> {
    let limited = |picoseconds| {
        let mut parameters = INITIAL_PARAMETERS;
        parameters.limits.time_to_dismiss_per_byte = CostDuration::ZERO;
        parameters.limits.min_time_to_dismiss = CostDuration::from_picoseconds(picoseconds);
        execute_from(plan(entry)?, inputs, state, None, &parameters)
    };
    let (mut divided, mut whole) = (0, 100_000_000_000);
    ensure!(limited(whole)?.fallible.is_none(), "{entry} is too large");
    while whole - divided > 1 {
        let middle = divided + (whole - divided) / 2;
        if limited(middle)?.fallible.is_none() {
            whole = middle;
        } else {
            divided = middle;
        }
    }
    let execution = limited(divided)?;
    ensure!(
        execution.guaranteed.is_some(),
        "no time limit divides {entry}"
    );
    check(&execution, &circuit(entry)?).context("circuit")?;
    Ok(execution)
}

fn circuit_refuses(entry: &str, inputs: &Inputs, state: &ChargedState<Db>) -> Result<()> {
    let execution = execute(plan(entry)?, inputs, state)?;
    refused(check(&execution, &circuit(entry)?), CIRCUIT);
    Ok(())
}

fn slot(state: &ChargedState<Db>, index: usize) -> StateValue<Db> {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected state slots")
    };
    (*slots.get(index).expect("state slot")).clone()
}

fn slots(state: &ChargedState<Db>) -> Vec<StateValue<Db>> {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected state slots")
    };
    slots.iter().map(|slot| (*slot).clone()).collect()
}

fn cell(value: AlignedValue) -> StateValue<Db> {
    StateValue::from(value)
}

fn key(byte: u8) -> AlignedValue {
    AlignedValue::from(HashOutput([byte; 32]))
}

fn list(pushed: &[Info]) -> StateValue<Db> {
    let empty = vec![StateValue::Null, StateValue::Null, cell(0u64.into())];
    let mut list = StateValue::Array(empty.into());
    for (index, coin) in pushed.iter().enumerate() {
        let length = AlignedValue::from(index as u64 + 1);
        list = StateValue::Array(vec![cell(AlignedValue::from(*coin)), list, cell(length)].into());
    }
    list
}

fn nested(value: StateValue<Db>) -> StateValue<Db> {
    StateValue::Map([(key(8), value)].into_iter().collect())
}

fn stored(state: &ChargedState<Db>, key: u8) -> Option<AlignedValue> {
    let field = slot(state, COINS);
    let StateValue::Map(coins) = &field else {
        panic!("expected a Map")
    };
    let value = coins.get(&AlignedValue::from(HashOutput([key; 32])))?;
    let StateValue::Cell(value) = &*value else {
        panic!("expected a Cell")
    };
    Some((**value).clone())
}

fn deposited(coins: &[(Info, u8)]) -> Result<ChargedState<Db>> {
    let mut state = empty()?;
    for (coin, key) in coins {
        state = run("deposit", &offered(coin, *key), &state)?.after.state;
    }
    Ok(state)
}

fn own() -> Recipient {
    Recipient::Contract(OWNER)
}

fn output(coin: Info, recipient: Recipient) -> ShieldedAction {
    ShieldedAction::Output { coin, recipient }
}

fn sent_and_change(coin: &Info, amount: u128) -> (Info, Info) {
    (
        coin.evolve_from(NONCE, amount, coin.type_),
        coin.evolve_from(
            b"midnight:kernel:nonce_evolve/2",
            coin.value - amount,
            coin.type_,
        ),
    )
}

fn assert_claims(execution: &Execution, received: &[Info]) {
    let effects = &execution.after.effects;
    let mut spent = 0;
    let mut paid = 0;
    for action in execution.shielded_actions() {
        match action {
            ShieldedAction::Input { coin } => {
                spent += 1;
                let nullifier = coin.nullifier(&SenderEvidence::Contract(OWNER));
                assert!(effects.claimed_nullifiers.member(&nullifier));
            }
            ShieldedAction::Output { coin, recipient } => {
                let commitment = coin.commitment(recipient);
                if effects.claimed_shielded_spends.member(&commitment) {
                    paid += 1;
                } else {
                    assert!(effects.claimed_shielded_receives.member(&commitment));
                }
            }
        }
    }
    assert_eq!(effects.claimed_nullifiers.size(), spent);
    assert_eq!(effects.claimed_shielded_spends.size(), paid);
    assert_eq!(effects.claimed_shielded_receives.size(), received.len());
    for coin in received {
        let commitment = coin.commitment(&own());
        assert!(effects.claimed_shielded_receives.member(&commitment));
    }
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn a_deposit_takes_only_its_color() -> Result<()> {
    let state = empty()?;
    let native = coin(2, NATIVE, 5);
    let execution = run("deposit", &offered(&native, 7), &state)?;
    assert_eq!(execution.shielded_actions(), [output(native, own())]);
    assert_claims(&execution, &[native]);
    assert_eq!(
        stored(&execution.after.state, 7),
        Some(AlignedValue::from(native))
    );

    let foreign = offered(&coin(2, [1; 32], 5), 7);
    circuit_refuses("deposit", &foreign, &state)?;
    run("store", &foreign, &state)?;
    Ok(())
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn a_used_key_keeps_its_coin() -> Result<()> {
    let first = coin(2, NATIVE, 5);
    let state = deposited(&[(first, 7)])?;
    let second = offered(&coin(3, NATIVE, 6), 7);
    circuit_refuses("deposit", &second, &state)?;
    run("deposit", &offered(&coin(3, NATIVE, 6), 8), &state)?;
    assert_eq!(stored(&state, 7), Some(AlignedValue::from(first)));
    Ok(())
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn every_collection_takes_every_amount() -> Result<()> {
    for amount in [0, 1, 1 << 64, 1 << 104, u128::MAX] {
        let coin = coin(2, [1; 32], amount);
        let value = AlignedValue::from(coin);
        let state = run("store", &offered(&coin, 7), &empty()?)?.after.state;
        let pot = slot(&state, POT);
        let StateValue::Cell(pot) = &pot else {
            panic!("expected a Cell")
        };
        assert_eq!(**pot, value, "Cell {amount}");
        let bag = slot(&state, BAG);
        let StateValue::Map(bag) = &bag else {
            panic!("expected a Set")
        };
        assert!(bag.contains_key(&value), "Set {amount}");
        let queue = slot(&state, QUEUE);
        let StateValue::Array(queue) = &queue else {
            panic!("expected a List")
        };
        let StateValue::Cell(head) = queue.get(0).expect("head") else {
            panic!("expected a List element")
        };
        assert_eq!(**head, value, "List {amount}");

        let drained = run("drain", &vec![("key", bytes([9; 32]))], &state)?;
        assert_eq!(stored(&drained.after.state, 9), Some(value));
        let again = run(
            "drain",
            &vec![("key", bytes([8; 32]))],
            &drained.after.state,
        )?;
        assert_eq!(stored(&again.after.state, 8), None, "the List is empty");
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn nested_lists_and_sets_keep_their_coins() -> Result<()> {
    let zero = bytes([0; 32]);
    let config = [
        ("pot", json!({"nonce":zero, "color":zero, "value":"0"})),
        ("queues", json!([])),
        ("rows", json!([])),
        ("bags", json!([])),
    ];
    let plan: Plan = serde_json::from_value(plan("Nested.openNested")?)?;
    let state = create_state(
        &plan,
        &config.map(|(name, value)| (name.into(), value)).into(),
    )?;
    let place = vec![("owner", bytes([8; 32])), ("place", bytes([7; 32]))];
    let state = run("Nested.openNested", &place, &state)?.after.state;
    let coins = [(2, 1 << 104), (3, u128::MAX)].map(|(nonce, value)| coin(nonce, NATIVE, value));
    let holding = |pot: Option<&Info>, queue: &[Info], row: &[Info], bag: &[Info]| {
        let pot = pot.map_or_else(|| slot(&state, 0), |coin| cell(AlignedValue::from(*coin)));
        let row = StateValue::Map([(key(7), list(row))].into_iter().collect());
        let bag = bag
            .iter()
            .map(|coin| (AlignedValue::from(*coin), StateValue::Null));
        let bag = StateValue::Map(bag.collect());
        [pot, nested(list(queue)), nested(row), nested(bag)]
    };
    assert_eq!(slots(&state), holding(None, &[], &[], &[]));
    let mut full = state.clone();
    for (index, coin) in coins.iter().enumerate() {
        let mut inputs = offered(coin, 7);
        inputs.push(("owner", bytes([8; 32])));
        full = run("Nested.intoNested", &inputs, &full)?.after.state;
        let kept = &coins[..=index];
        assert_eq!(slots(&full), holding(None, kept, kept, kept));
    }
    for entry in ["Nested.fromQueue", "Nested.fromRow"] {
        let mut state = full.clone();
        for (index, coin) in coins.iter().enumerate().rev() {
            state = run(entry, &place, &state)?.after.state;
            let kept = &coins[..index];
            let expected = match entry {
                "Nested.fromQueue" => holding(Some(coin), kept, &coins, kept),
                _ => holding(Some(coin), &coins, kept, &coins),
            };
            assert_eq!(slots(&state), expected, "{entry}");
        }
        refused(run(entry, &place, &state), "head of empty List");
    }
    Ok(())
}

fn one_atom(atom: AlignmentAtom, bytes: &[u8]) -> AlignedValue {
    AlignedValue::new(
        FabValue(vec![ValueAtom(bytes.to_vec()).normalize()]),
        Alignment::singleton(atom),
    )
    .expect("one aligned value")
}

fn foreign(ty: ForeignType, bytes: &[u8], atoms: &[AlignmentAtom]) -> (Json, AlignedValue) {
    let value = ForeignValue::from_bytes(ty, bytes).expect("value");
    let fields = value.encode().expect("fields");
    assert_eq!(fields.len(), atoms.len());
    let fields: Vec<_> = fields
        .into_iter()
        .zip(atoms)
        .map(|(field, atom)| one_atom(*atom, &field.as_le_bytes()))
        .collect();
    (
        Value::Foreign(value).public_json(),
        AlignedValue::concat(fields.iter()),
    )
}

fn each_kind_of_key() -> Result<Vec<(&'static str, Json, AlignedValue)>> {
    let mut scalar = [0; 32];
    scalar[0] = 7;
    let point = "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798";
    let width = |length| AlignmentAtom::Bytes { length };
    let (scalar, scalar_key) = foreign(
        ForeignType::new(ForeignFamily::Curve25519, ForeignRole::Scalar),
        &scalar,
        &[width(26), width(7)],
    );
    let (point, point_key) = foreign(
        ForeignType::new(ForeignFamily::Secp256k1, ForeignRole::Point),
        &hex::decode(point)?,
        &[24, 8, 24, 8]
            .map(width)
            .into_iter()
            .chain([AlignmentAtom::Field])
            .collect::<Vec<_>>(),
    );
    let list = |values: &[u8]| json!({"kind":"bytes", "values":values});
    let sized = |bytes: &[u8]| {
        let length = u32::try_from(bytes.len()).expect("length");
        one_atom(AlignmentAtom::Bytes { length }, bytes)
    };
    let place = EmbeddedGroupAffine::generator();
    let coordinate = |value: Option<Fr>| field_decimal(value.expect("coordinate"));
    let place_json =
        json!({"kind":"jubjubPoint", "x":coordinate(place.x()), "y":coordinate(place.y())});
    let field = AlignedValue::from(Fr::from(12u64));
    let short = sized(&[1, 2]);
    let record = AlignedValue::concat([
        &field,
        &AlignedValue::from(true),
        &AlignedValue::from(7u8),
        &short,
        &AlignedValue::from(place),
    ]);
    Ok(vec![
        ("field", json!("12"), field),
        ("flag", json!(true), AlignedValue::from(true)),
        ("small", json!("7"), AlignedValue::from(7u8)),
        ("short", list(&[1, 2]), short),
        ("long", list(&[9; 40]), sized(&[9; 40])),
        ("place", place_json, record),
        ("scalar", scalar, scalar_key),
        ("point", point, point_key),
    ])
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn a_map_keeps_a_coin_under_each_kind_of_key() -> Result<()> {
    let kinds = each_kind_of_key()?;
    let maps = [
        "byField", "byFlag", "bySmall", "byShort", "byLong", "byRecord", "byScalar", "byPoint",
    ];
    let free = create_state(
        &serde_json::from_value(plan("KeyKinds.intoKinds")?)?,
        &maps.map(|name| (name.into(), json!([]))).into(),
    )?;
    let keys: Inputs = kinds
        .iter()
        .map(|(name, value, _)| (*name, value.clone()))
        .collect();
    let coin = coin(2, NATIVE, 5);
    let mut inputs = keys.clone();
    let description = offered(&coin, 0);
    inputs.extend(description.into_iter().filter(|(name, _)| *name != "key"));
    let kept = run("KeyKinds.intoKinds", &inputs, &free)?.after.state;
    let expected: Vec<_> = kinds
        .iter()
        .map(|(_, _, key)| {
            let entry = (key.clone(), cell(AlignedValue::from(coin)));
            StateValue::Map([entry].into_iter().collect())
        })
        .collect();
    assert_eq!(slots(&kept), expected);
    for (index, used) in expected.into_iter().enumerate() {
        let mut one_used = slots(&free);
        one_used[index] = used;
        let one_used = ChargedState::new(StateValue::Array(one_used.into()));
        circuit_refuses("KeyKinds.intoKinds", &inputs, &one_used).context(maps[index])?;
    }

    let paid = run("KeyKinds.fromKinds", &keys, &kept)?;
    assert_eq!(slots(&paid.after.state), slots(&free));
    let recipient = Recipient::User(PublicKey(coin.nonce.0));
    let (sent, _) = sent_and_change(&coin, coin.value);
    assert_eq!(
        paid.shielded_actions(),
        [ShieldedAction::Input { coin }, output(sent, recipient)]
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn binary_keys_use_the_exact_compact_atom() -> Result<()> {
    let plan = serde_json::from_value(plan("BinaryKey.intoBinary")?)?;
    let state = deployment_state(&plan, &Default::default())?;
    let source = coin(2, NATIVE, 5);
    let call = |key: &[u8]| {
        let mut inputs = offered(&source, 0);
        inputs.retain(|(name, _)| *name != "key");
        inputs.push(("binary", json!({"kind":"opaqueBytes","values":key})));
        run("BinaryKey.intoBinary", &inputs, &state)
    };
    for key in [&[][..], &[97], &[97, 1], &[195, 169]] {
        let saved = call(key)?;
        let expected = one_atom(AlignmentAtom::Compress, key);
        let StateValue::Map(map) = &slot(&saved.after.state, 0) else {
            anyhow::bail!("expected a Map")
        };
        assert!(map.contains_key(&expected), "{key:?}");
        assert_eq!(map.size(), 1);
        assert_claims(&saved, &[source]);
    }
    refused(call(&[97, 0]), "binary key has trailing zero bytes");
    Ok(())
}

fn owned(number: u8, flag: bool, coin: &Info) -> Inputs {
    let mut inputs = offered(coin, 0);
    inputs.retain(|(name, _)| *name != "key");
    inputs.push(("number", json!(number.to_string())));
    inputs.push(("flag", json!(flag)));
    inputs
}

fn members(coins: &[Info]) -> StateValue<Db> {
    let entry = |coin: &Info| (AlignedValue::from(*coin), StateValue::Null);
    StateValue::Map(coins.iter().map(entry).collect())
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn containers_of_other_owners_do_not_change() -> Result<()> {
    let coins = [coin(2, NATIVE, 5), coin(3, NATIVE, 7)];
    let config = ["queues", "bags"].map(|name| (name.into(), json!([])));
    let plan = serde_json::from_value(plan("Owned.openOwned")?)?;
    let mut state = create_state(&plan, &config.into())?;
    for (number, flag) in [(1, false), (2, true)] {
        let inputs = owned(number, flag, &coins[0]);
        state = run("Owned.openOwned", &inputs, &state)?.after.state;
    }
    let holding = |first: &[Info], second: &[Info]| {
        let queues = [(1u64, first), (2, second)]
            .map(|(number, coins)| (AlignedValue::from(Fr::from(number)), list(coins)));
        let bags = [(false, first), (true, second)]
            .map(|(flag, coins)| (AlignedValue::from(flag), members(coins)));
        [
            StateValue::Map(queues.into_iter().collect()),
            StateValue::Map(bags.into_iter().collect()),
        ]
    };
    assert_eq!(slots(&state), holding(&[], &[]));
    let first = run("Owned.intoOwned", &owned(1, false, &coins[0]), &state)?;
    let state = first.after.state;
    assert_eq!(slots(&state), holding(&coins[..1], &[]));
    let second = run("Owned.intoOwned", &owned(2, true, &coins[1]), &state)?;
    assert_eq!(
        slots(&second.after.state),
        holding(&coins[..1], &coins[1..])
    );
    let absent = owned(3, true, &coins[1]);
    refused(run("Owned.intoOwned", &absent, &state), NO_PARENT);
    Ok(())
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn a_coin_inserted_twice_is_one_member() -> Result<()> {
    let coins = [coin(2, NATIVE, 5), coin(3, NATIVE, 7)];
    let mut state = empty()?;
    for (index, coin) in coins.iter().enumerate() {
        let execution = run("bagTwice", &offered(coin, 0), &state)?;
        assert_claims(&execution, &[*coin]);
        state = execution.after.state;
        assert_eq!(slot(&state, BAG), members(&coins[..=index]));
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn a_malformed_amount_and_a_missing_parent_are_refused() -> Result<()> {
    let largest = coin(2, NATIVE, u128::MAX);
    let mut inputs = offered(&largest, 7);
    run("deposit", &inputs, &empty()?)?;
    for (name, value) in &mut inputs {
        if *name == "offered_value" {
            *value = json!("340282366920938463463374607431768211456");
        }
    }
    refused(run("deposit", &inputs, &empty()?), TOO_LARGE);

    let plan = serde_json::from_value(plan("Vaults.openVault")?)?;
    let closed = create_state(&plan, &[("vaults".into(), json!([]))].into())?;
    let mut fill = offered(&largest, 7);
    fill.push(("owner", bytes([8; 32])));
    let open = run(
        "Vaults.openVault",
        &vec![("owner", bytes([8; 32]))],
        &closed,
    )?;
    run("Vaults.fill", &fill, &open.after.state)?;
    refused(run("Vaults.fill", &fill, &closed), MEMBERSHIP);
    Ok(())
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn a_key_outside_its_type_is_refused() -> Result<()> {
    let maps = [
        "byField", "byFlag", "bySmall", "byShort", "byLong", "byRecord", "byScalar", "byPoint",
    ];
    let free = create_state(
        &serde_json::from_value(plan("KeyKinds.intoKinds")?)?,
        &maps.map(|name| (name.into(), json!([]))).into(),
    )?;
    let kinds = each_kind_of_key()?;
    let with = |changed: Option<(&str, Json)>| {
        let mut inputs = offered(&coin(2, NATIVE, 5), 0);
        inputs.retain(|(name, _)| *name != "key");
        for (name, value, _) in &kinds {
            let value = match &changed {
                Some((key, other)) if key == name => other.clone(),
                _ => value.clone(),
            };
            inputs.push((*name, value));
        }
        inputs
    };
    run("KeyKinds.intoKinds", &with(None), &free)?;
    let long = |length| json!({"kind":"bytes", "values":vec![1; length]});
    for (name, value, reason) in [
        ("field", json!(MODULUS), "Native input out of range"),
        ("flag", json!("2"), "Bool input requires boolean"),
        ("small", json!("256"), TOO_LARGE),
        ("short", long(3), "byte input length mismatch"),
        ("long", long(41), "byte input length mismatch"),
    ] {
        refused_in(
            name,
            run("KeyKinds.intoKinds", &with(Some((name, value))), &free),
            reason,
        );
    }
    Ok(())
}

fn pay(amount: u128, recipient: &Recipient) -> Inputs {
    let (contract, target) = match recipient {
        Recipient::Contract(address) => (true, address.0),
        Recipient::User(key) => (false, key.0),
    };
    vec![
        ("key", bytes([7; 32])),
        ("changeKey", bytes([8; 32])),
        ("amount", json!(amount.to_string())),
        ("isContract", json!(contract)),
        ("recipient", bytes(target.0)),
    ]
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn a_payment_returns_its_change() -> Result<()> {
    let source = coin(2, NATIVE, 5);
    let state = deposited(&[(source, 7)])?;
    let others = [
        Recipient::User(PublicKey(HashOutput([4; 32]))),
        Recipient::Contract(ContractAddress(HashOutput([9; 32]))),
    ];
    for recipient in others {
        for amount in [0, 2, 5] {
            let execution = run("pay", &pay(amount, &recipient), &state)?;
            let (sent, change) = sent_and_change(&source, amount);
            let mut actions = vec![
                ShieldedAction::Input { coin: source },
                output(sent, recipient.clone()),
            ];
            let mut received = vec![];
            if amount < 5 {
                actions.push(output(change, own()));
                received.push(change);
            }
            assert_eq!(execution.shielded_actions(), actions);
            assert_claims(&execution, &received);
            assert_eq!(stored(&execution.after.state, 7), None);
            assert_eq!(
                stored(&execution.after.state, 8),
                (amount < 5).then(|| AlignedValue::from(change))
            );
            let returned = execution.returns_json();
            assert_eq!(
                returned["change"]["fields"][0]["value"]["value"],
                amount < 5
            );
            assert_eq!(
                returned["sent"]["fields"][2]["value"]["value"],
                amount.to_string()
            );
        }
        refused(run("pay", &pay(6, &recipient), &state), OVERSPENT);
    }
    circuit_refuses("pay", &pay(2, &own()), &state)
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn a_payment_to_itself_is_stored_or_given_up() -> Result<()> {
    let source = coin(2, NATIVE, 5);
    let state = deposited(&[(source, 7)])?;
    let (sent, change) = sent_and_change(&source, 2);
    let other = Recipient::Contract(ContractAddress(HashOutput([9; 32])));
    for (entry, recipient) in [
        ("payAnyone", own()),
        ("payAnyone", other.clone()),
        ("payAndForget", own()),
        ("payAndForget", other),
    ] {
        let mut inputs = pay(2, &recipient);
        if entry == "payAnyone" {
            inputs.push(("partKey", bytes([9; 32])));
        }
        let execution = run(entry, &inputs, &state).context(entry)?;
        let is_own = recipient == own();
        let received = if is_own {
            vec![sent, change]
        } else {
            vec![change]
        };
        assert_eq!(
            execution.shielded_actions(),
            [
                ShieldedAction::Input { coin: source },
                output(sent, recipient),
                output(change, own())
            ]
        );
        assert_claims(&execution, &received);
        let kept = (is_own && entry == "payAnyone").then(|| AlignedValue::from(sent));
        assert_eq!(stored(&execution.after.state, 9), kept, "{entry}");
        let returned = &execution.returns_json()["sent"];
        assert_eq!(plain(returned)["value"], "2", "{entry}");
    }
    Ok(())
}

fn plain_coin(coin: &Info) -> Json {
    json!({
        "nonce":hex::encode(coin.nonce.0.0),
        "color":hex::encode(coin.type_.0.0),
        "value":coin.value.to_string()
    })
}

fn pay_received(coin: &Info, amount: u128, recipient: &Recipient) -> Inputs {
    let mut inputs = pay(amount, recipient);
    inputs.extend(offered(coin, 0));
    inputs.retain(|(name, _)| *name != "key");
    inputs.push(("partKey", bytes([9; 32])));
    inputs
}

fn every_recipient() -> [Recipient; 3] {
    let other = ContractAddress(HashOutput([9; 32]));
    let same_bytes = PublicKey(OWNER.0);
    [
        own(),
        Recipient::Contract(other),
        Recipient::User(same_bytes),
    ]
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn a_received_coin_is_paid_to_every_recipient() -> Result<()> {
    let source = coin(2, NATIVE, 5);
    let state = empty()?;
    for recipient in every_recipient() {
        let is_own = recipient == own();
        for amount in [0, 2, 5] {
            let inputs = pay_received(&source, amount, &recipient);
            let execution = run("payReceived", &inputs, &state)?;
            let (sent, change) = sent_and_change(&source, amount);
            let change = (amount < 5).then_some(change);
            let mut actions = vec![
                output(source, own()),
                ShieldedAction::Input { coin: source },
                output(sent, recipient.clone()),
            ];
            actions.extend(change.map(|coin| output(coin, own())));
            assert_eq!(execution.shielded_actions(), actions);
            let kept = is_own.then_some(sent);
            let received: Vec<_> = [source].into_iter().chain(kept).chain(change).collect();
            assert_claims(&execution, &received);
            let after = &execution.after.state;
            assert_eq!(stored(after, 9), kept.map(AlignedValue::from));
            assert_eq!(stored(after, 8), change.map(AlignedValue::from));
            let returned = execution.returns_json();
            assert_eq!(plain(&returned["sent"]), plain_coin(&sent));
            let returned = plain(&returned["change"]);
            assert_eq!(returned["is_some"], change.is_some());
            if let Some(change) = change {
                assert_eq!(returned["value"], plain_coin(&change));
            }
        }
        let overspend = pay_received(&source, 6, &recipient);
        refused(run("payReceived", &overspend, &state), OVERSPENT);
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn an_overspend_of_a_stored_coin_is_refused() -> Result<()> {
    let state = deposited(&[(coin(2, NATIVE, 5), 7)])?;
    for recipient in every_recipient() {
        let inputs = |amount| {
            let mut inputs = pay(amount, &recipient);
            inputs.push(("partKey", bytes([9; 32])));
            inputs
        };
        run("payAnyone", &inputs(5), &state)?;
        refused(run("payAnyone", &inputs(6), &state), OVERSPENT);
    }
    Ok(())
}

fn refuses_the_statement_of(entry: &str, call: &Execution, other: &Execution) -> Result<()> {
    let circuit = circuit(entry)?;
    call.preimage.check(circuit.as_ir())?;
    let mut altered = call.preimage.clone();
    altered.public_transcript_inputs = other.preimage.public_transcript_inputs.clone();
    ensure!(altered.public_transcript_inputs != call.preimage.public_transcript_inputs);
    refused(
        altered.check(circuit.as_ir()),
        "Public transcript input mismatch",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn an_altered_payment_is_refused() -> Result<()> {
    let [source, other] = [2, 3].map(|nonce| coin(nonce, NATIVE, 5));
    let user = |byte| Recipient::User(PublicKey(HashOutput([byte; 32])));
    let same_bytes = Recipient::Contract(ContractAddress(HashOutput([5; 32])));
    let payments = [
        (&source, 2, user(5)),
        (&source, 2, user(6)),
        (&source, 2, same_bytes),
        (&source, 3, user(5)),
        (&other, 2, user(5)),
    ];
    for entry in ["pay", "payReceived"] {
        let calls = payments
            .iter()
            .map(|(coin, amount, recipient)| match entry {
                "pay" => run(entry, &pay(*amount, recipient), &deposited(&[(**coin, 7)])?),
                _ => run(entry, &pay_received(coin, *amount, recipient), &empty()?),
            })
            .collect::<Result<Vec<_>>>()?;
        for changed in &calls[1..] {
            refuses_the_statement_of(entry, &calls[0], changed)?;
        }
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn a_payment_that_leaves_out_a_claim_is_refused() -> Result<()> {
    let source = coin(2, NATIVE, 5);
    let state = deposited(&[(source, 7)])?;
    let recipient = Recipient::User(PublicKey(HashOutput([5; 32])));
    let circuit = circuit("pay")?;
    let mut execution = run("pay", &pay(2, &recipient), &state)?;
    let assemble = |execution: &Execution| {
        CheckedNativeCall {
            execution,
            circuit: &circuit,
            initial_context: QueryContext::new(state.clone(), OWNER),
            entry_point: EntryPointBuf(execution.preimage.key_location.0.as_bytes().to_vec()),
            communication_commitment_rand: Fr::from(42u64),
        }
        .composition_offer(&INITIAL_PARAMETERS)
    };
    let complete = execution.after.effects.claimed_shielded_spends.clone();
    let (sent, change) = sent_and_change(&source, 2);
    let claims = [sent.commitment(&recipient), change.commitment(&own())];
    assert_eq!(complete.size(), 2);
    for claim in claims {
        assert!(complete.member(&claim));
        assemble(&execution)?;
        execution.after.effects.claimed_shielded_spends = complete.remove(&claim);
        refused(
            assemble(&execution),
            "native execution differs from the supplied initial context",
        );
        execution.after.effects.claimed_shielded_spends = complete.clone();
    }
    Ok(())
}

const LEVELS: [&str; 14] = [
    "first",
    "second",
    "third",
    "fourth",
    "fifth",
    "sixth",
    "seventh",
    "eighth",
    "ninth",
    "tenth",
    "eleventh",
    "twelfth",
    "thirteenth",
    "key",
];

type Path = [u8; 14];

fn deepest(coin: &Info, path: &Path) -> Inputs {
    let mut inputs = offered(coin, 0);
    inputs.retain(|(name, _)| *name != "key");
    let keys = path.iter().map(|key| json!(key.to_string()));
    inputs.extend(LEVELS.into_iter().zip(keys));
    inputs
}

fn with_key(path: &Path, level: usize, key: u8) -> Path {
    let mut path = *path;
    path[level] = key;
    path
}

fn tree(level: usize, containers: &[(Path, StateValue<Db>)]) -> StateValue<Db> {
    if level == 13 {
        let [(_, container)] = containers else {
            panic!("two containers at one path")
        };
        return container.clone();
    }
    let mut below: BTreeMap<u8, Vec<_>> = BTreeMap::new();
    for (path, container) in containers {
        let entry = (*path, container.clone());
        below.entry(path[level]).or_default().push(entry);
    }
    let children = below
        .into_iter()
        .map(|(key, containers)| (AlignedValue::from(key), tree(level + 1, &containers)));
    StateValue::Map(children.collect())
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn a_coin_below_thirteen_parents_changes_only_its_path() -> Result<()> {
    let [resident, coin] = [2, 3].map(|nonce| coin(nonce, NATIVE, 5));
    let path: Path = std::array::from_fn(|level| level as u8 + 1);
    let siblings = (0..13).map(|level| with_key(&path, level, 200));
    let paths: Vec<_> = [path].into_iter().chain(siblings).collect();
    let map = |coins: &[Info]| {
        let entry = |(coin, key): (&Info, u8)| (key.into(), cell(AlignedValue::from(*coin)));
        StateValue::Map(coins.iter().zip([15, path[13]]).map(entry).collect())
    };
    type Collection<'a> = (&'a str, &'a str, &'a dyn Fn(&[Info]) -> StateValue<Db>);
    let collections: [Collection<'_>; 3] = [
        ("DeepestCoins.intoMap", MEMBERSHIP, &map),
        ("DeepestCoins.intoList", NO_PARENT, &list),
        ("DeepestCoins.intoSet", TRANSCRIPT, &members),
    ];
    let holding = |changed: Option<(&str, usize)>| {
        collections.map(|(entry, _, container)| {
            let containers: Vec<_> = paths
                .iter()
                .enumerate()
                .map(|(index, path)| {
                    let is_changed = changed == Some((entry, index));
                    let added = is_changed.then_some(coin);
                    let coins: Vec<_> = [resident].into_iter().chain(added).collect();
                    (*path, container(&coins))
                })
                .collect();
            tree(0, &containers)
        })
    };
    let state = ChargedState::new(StateValue::Array(holding(None).to_vec().into()));
    for (entry, no_parent, _) in collections {
        let kept = run(entry, &deepest(&coin, &path), &state)?;
        assert_eq!(slots(&kept.after.state), holding(Some((entry, 0))));
        assert_claims(&kept, &[coin]);
        for (level, sibling) in paths[1..].iter().enumerate() {
            let moved = run(entry, &deepest(&coin, sibling), &state)?;
            let expected = holding(Some((entry, level + 1)));
            assert_eq!(slots(&moved.after.state), expected, "{entry} {level}");
            refuses_the_statement_of(entry, &kept, &moved)?;
            let absent = deepest(&coin, &with_key(&path, level, 201));
            refused_in(
                format!("{entry} {}", LEVELS[level]),
                run(entry, &absent, &state),
                no_parent,
            );
        }
    }
    let entry = "DeepestCoins.intoMap";
    let kept = run(entry, &deepest(&coin, &path), &state)?;
    let other = run(entry, &deepest(&coin, &with_key(&path, 13, 16)), &state)?;
    refuses_the_statement_of(entry, &kept, &other)?;
    circuit_refuses(entry, &deepest(&coin, &with_key(&path, 13, 15)), &state)
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn a_split_keeps_both_parts() -> Result<()> {
    let source = coin(2, NATIVE, 5);
    let state = deposited(&[(source, 7)])?;
    for amount in [0, 2, 5] {
        let inputs = vec![
            ("key", bytes([7; 32])),
            ("partKey", bytes([8; 32])),
            ("changeKey", bytes([9; 32])),
            ("amount", json!(amount.to_string())),
        ];
        let execution = run("split", &inputs, &state)?;
        let (part, change) = sent_and_change(&source, amount);
        let change = (amount < 5).then_some(change);
        let received: Vec<_> = [part].into_iter().chain(change).collect();
        assert_claims(&execution, &received);
        let after = &execution.after.state;
        assert_eq!(stored(after, 7), None);
        assert_eq!(stored(after, 8), Some(AlignedValue::from(part)));
        assert_eq!(stored(after, 9), change.map(AlignedValue::from));
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn a_typed_recipient_keeps_its_kind() -> Result<()> {
    for amount in [0, 5, (1u128 << 96) + 23, u128::MAX] {
        let source = coin(2, NATIVE, amount);
        let (sent, _) = sent_and_change(&source, amount);
        let burned = Recipient::User(PublicKey(HashOutput([0; 32])));
        let caller = ContractAddress(HashOutput([9; 32]));
        for (entry, recipient) in [("burn", burned), ("passOn", Recipient::Contract(caller))] {
            let inputs = offered(&source, 0);
            let execution = execute_from(
                plan(entry)?,
                &inputs,
                &empty()?,
                Some(caller),
                &INITIAL_PARAMETERS,
            )?;
            check(&execution, &circuit(entry)?)?;
            assert_eq!(
                execution.shielded_actions(),
                [
                    output(source, own()),
                    ShieldedAction::Input { coin: source },
                    output(sent, recipient)
                ]
            );
            assert_claims(&execution, &[source]);
        }
    }
    Ok(())
}

fn merge(first: u8, second: u8) -> Inputs {
    vec![
        ("first", bytes([first; 32])),
        ("second", bytes([second; 32])),
        ("result", bytes([9; 32])),
    ]
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn a_merge_takes_two_coins_of_one_color() -> Result<()> {
    let one = coin(2, NATIVE, 5);
    let merged = one.evolve_from(NONCE, 12, one.type_);
    let mut state = empty()?;
    for nonce in [1, 2, 3] {
        let other = coin(nonce, NATIVE, 7);
        state = deposited(&[(one, 7), (other, 8)])?;
        let execution = run("merge", &merge(7, 8), &state)?;
        assert_eq!(
            execution.shielded_actions(),
            [
                ShieldedAction::Input { coin: one },
                ShieldedAction::Input { coin: other },
                output(merged, own())
            ]
        );
        assert_claims(&execution, &[merged]);
        assert_eq!(
            stored(&execution.after.state, 9),
            Some(AlignedValue::from(merged))
        );
    }
    refused(run("merge", &merge(7, 7), &state), MEMBERSHIP);
    let twice = deposited(&[(one, 7), (one, 8)])?;
    refused(run("merge", &merge(7, 8), &twice), MEMBERSHIP);

    let foreign = coin(3, [1; 32], 6);
    let stored = run("store", &offered(&foreign, 0), &state)?.after.state;
    let drained = run("drain", &vec![("key", bytes([6; 32]))], &stored)?;
    circuit_refuses("merge", &merge(7, 6), &drained.after.state)?;
    Ok(())
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn a_refused_merge_keeps_both_coins() -> Result<()> {
    let state = deposited(&[(coin(2, NATIVE, 5), 7), (coin(3, NATIVE, 7), 8)])?;
    let first = run("merge", &merge(7, 8), &state)?;
    refused(run("merge", &merge(7, 7), &state), MEMBERSHIP);
    let retried = run("merge", &merge(7, 8), &state)?;
    assert_eq!(retried.after.state, first.after.state);
    assert_eq!(retried.shielded_actions(), first.shielded_actions());

    let reversed = run("merge", &merge(8, 7), &state)?;
    refuses_the_statement_of("merge", &first, &reversed)
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn a_received_coin_merges_with_a_stored_coin() -> Result<()> {
    let [one, other] = [coin(2, NATIVE, 5), coin(3, NATIVE, 7)];
    let state = deposited(&[(one, 7)])?;
    let merged = one.evolve_from(NONCE, 12, one.type_);
    let accepts = || -> Result<()> {
        let execution = run("mergeReceived", &offered(&other, 7), &state)?;
        assert_eq!(
            execution.shielded_actions(),
            [
                output(other, own()),
                ShieldedAction::Input { coin: one },
                ShieldedAction::Input { coin: other },
                output(merged, own())
            ]
        );
        assert_claims(&execution, &[other, merged]);
        let kept = stored(&execution.after.state, 7);
        assert_eq!(kept, Some(AlignedValue::from(merged)));
        let returned = &execution.returns_json()["merged"];
        assert_eq!(plain(returned), plain_coin(&merged));
        Ok(())
    };
    accepts()?;

    let relation = circuit("mergeReceived")?;
    for (value, fits) in [(u128::MAX - 5, true), (u128::MAX - 4, false)] {
        let inputs = offered(&coin(3, NATIVE, value), 7);
        let call = run("mergeReceived", &inputs, &state);
        let sum = with_sum("mergeReceived", value.wrapping_add(5))?;
        let altered = check(&execute(sum, &inputs, &state)?, &relation);
        if fits {
            call?;
            altered?;
        } else {
            refused(call, TOO_LARGE);
            refused(altered, CIRCUIT);
        }
    }
    accepts()?;

    let foreign = offered(&coin(3, [1; 32], 7), 7);
    circuit_refuses("mergeReceived", &foreign, &state)?;
    accepts()
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn the_first_coin_needs_no_merge() -> Result<()> {
    let [one, other] = [coin(2, NATIVE, 5), coin(3, NATIVE, 6)];
    let first = run("collect", &offered(&one, 0), &empty()?)?;
    assert_eq!(first.shielded_actions(), [output(one, own())]);
    let second = run("collect", &offered(&other, 0), &first.after.state)?;
    let merged = one.evolve_from(NONCE, 11, one.type_);
    assert_eq!(
        second.shielded_actions(),
        [
            output(other, own()),
            ShieldedAction::Input { coin: one },
            ShieldedAction::Input { coin: other },
            output(merged, own())
        ]
    );
    assert_claims(&second, &[other, merged]);
    Ok(())
}

fn with_sum(entry: &str, sum: u128) -> Result<Json> {
    let mut plan = plan(entry)?;
    let constant = json!({
        "tag":"cast",
        "type":"UIntRange<340282366920938463463374607431768211456>",
        "value":{"tag":"constant", "value":sum.to_string()}
    });
    let cast = plan["operations"]
        .as_array()
        .context("operations")?
        .iter()
        .find(|operation| operation["op"] == "outputShielded")
        .context("output")?["amount"]
        .clone();
    fn replace(value: &mut Json, old: &Json, new: &Json) -> usize {
        if value == old {
            *value = new.clone();
            return 1;
        }
        match value {
            Json::Array(values) => values.iter_mut().map(|v| replace(v, old, new)).sum(),
            Json::Object(values) => values.values_mut().map(|v| replace(v, old, new)).sum(),
            _ => 0,
        }
    }
    ensure!(
        replace(&mut plan, &cast, &constant) > 1,
        "the sum is not in the plan"
    );
    Ok(plan)
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn a_merged_amount_stays_in_range() -> Result<()> {
    let relation = circuit("merge")?;
    let half = 1u128 << 127;
    for (a, b, fits) in [
        (0, 0, true),
        (1 << 64, 1 << 104, true),
        (half, half - 1, true),
        (u128::MAX, 0, true),
        (u128::MAX, 1, false),
        (half, half, false),
        (u128::MAX, u128::MAX, false),
    ] {
        let pair = [(coin(2, NATIVE, a), 0), (coin(3, NATIVE, b), 0)];
        let mut state = empty()?;
        for ((coin, _), key) in pair.into_iter().zip([7, 8]) {
            state = run("store", &offered(&coin, 0), &state)?.after.state;
            state = run("drain", &vec![("key", bytes([key; 32]))], &state)?
                .after
                .state;
        }
        let merged = run("merge", &merge(7, 8), &state);
        let altered = execute(with_sum("merge", a.wrapping_add(b))?, &merge(7, 8), &state)?;
        let checked = check(&altered, &relation);
        if fits {
            merged?;
            checked?;
        } else {
            refused(merged, TOO_LARGE);
            refused(checked, CIRCUIT);
        }
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn one_call_receives_and_pays() -> Result<()> {
    let source = coin(2, NATIVE, 5);
    let other = ContractAddress(HashOutput([9; 32]));
    let entries = ["forward", "throughCell", "throughMap", "throughList"];
    for (entry, amount) in entries
        .into_iter()
        .flat_map(|entry| [(entry, 0), (entry, 2), (entry, 5)])
    {
        let mut inputs = offered(&source, 0);
        inputs.retain(|(name, _)| *name != "key");
        inputs.push(("amount", json!(amount.to_string())));
        inputs.push(("recipient", bytes(other.0.0)));
        let execution = run(entry, &inputs, &empty()?).context(entry)?;
        let (sent, change) = sent_and_change(&source, amount);
        let mut actions = vec![
            output(source, own()),
            ShieldedAction::Input { coin: source },
            output(sent, Recipient::Contract(other)),
        ];
        let mut received = vec![source];
        if amount < 5 {
            actions.push(output(change, own()));
            received.push(change);
        }
        assert_eq!(execution.shielded_actions(), actions);
        assert_claims(&execution, &received);
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn a_call_moves_coins_on_both_sides_of_its_checkpoint() -> Result<()> {
    let [kept, source] = [coin(2, NATIVE, 3), coin(3, NATIVE, 5)];
    let user = PublicKey(HashOutput([9; 32]));
    let mut inputs = offered(&source, 0);
    inputs.retain(|(name, _)| *name != "key");
    inputs.extend([
        ("first_nonce", bytes(kept.nonce.0.0)),
        ("first_color", bytes(kept.type_.0.0)),
        ("first_value", json!(kept.value.to_string())),
        ("amount", json!("2")),
        ("recipient", bytes(user.0.0)),
    ]);
    let execution = run_in_two_parts("inTwoParts", &inputs, &empty()?)?;
    let (sent, change) = sent_and_change(&source, 2);
    let coins = execution.coins();
    let before = coins.guaranteed.context("guaranteed part")?;
    let after = coins.fallible.context("fallible part")?;
    let receives = |effects: &Effects<Db>| {
        let has = |coin: &Info| {
            effects
                .claimed_shielded_receives
                .member(&coin.commitment(&own()))
        };
        [kept, source, change].map(|coin| has(&coin))
    };
    assert_eq!(receives(before), [true, false, false]);
    assert_eq!(receives(after), [false, true, true]);
    let nullifier = source.nullifier(&SenderEvidence::Contract(OWNER));
    assert!(after.claimed_nullifiers.member(&nullifier));
    let paid = sent.commitment(&Recipient::User(user));
    assert!(after.claimed_shielded_spends.member(&paid));

    let mut rng = StdRng::seed_from_u64(7);
    let wallet = WalletCoins {
        encryption_keys: BTreeMap::from([(
            user,
            encryption::SecretKey::new(&mut rng).public_key(),
        )]),
        ..WalletCoins::default()
    };
    let offers = shielded_offers(&[coins], &State::new(), wallet, &mut rng)?;
    let guaranteed = offers.guaranteed.context("guaranteed offer")?;
    let fallible = offers.fallible.context("fallible offer")?;
    assert_eq!(
        (guaranteed.outputs.len(), guaranteed.transient.len()),
        (1, 0)
    );
    assert_eq!((fallible.outputs.len(), fallible.transient.len()), (2, 1));
    Ok(())
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn a_stored_coin_is_read_back_after_the_checkpoint() -> Result<()> {
    let source = coin(3, NATIVE, 5);
    let execution = run_in_two_parts("readBack", &offered(&source, 9), &empty()?)?;
    let coins = execution.coins();
    let before = coins.guaranteed.context("guaranteed part")?;
    let after = coins.fallible.context("fallible part")?;
    let received = source.commitment(&own());
    assert!(before.claimed_shielded_receives.member(&received));
    assert!(!after.claimed_shielded_receives.member(&received));
    assert_eq!(
        stored(&execution.after.state, 9),
        Some(AlignedValue::from(source))
    );

    let mut rng = StdRng::seed_from_u64(7);
    let offers = shielded_offers(&[coins], &State::new(), WalletCoins::default(), &mut rng)?;
    assert_eq!(
        offers.guaranteed.context("guaranteed offer")?.outputs.len(),
        1
    );
    assert!(offers.fallible.is_none());
    circuit_refuses("readBack", &offered(&source, 9), &execution.after.state)
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn a_mint_gives_a_coin_of_this_contract() -> Result<()> {
    let domain = HashOutput([5; 32]);
    let color = OWNER.custom_shielded_token_type(domain).0.0;
    for (entry, recipient) in [
        ("mint", own()),
        (
            "mintTo",
            Recipient::Contract(ContractAddress(HashOutput([9; 32]))),
        ),
        ("mintTo", Recipient::User(PublicKey(HashOutput([4; 32])))),
    ] {
        let mut inputs = pay(12, &recipient);
        inputs.retain(|(name, _)| !["key", "changeKey"].contains(name));
        inputs.push(("domain", bytes(domain.0)));
        inputs.push(("nonce", bytes([2; 32])));
        let execution = run(entry, &inputs, &empty()?)?;
        let minted = coin(2, color, 12);
        assert_eq!(
            execution.shielded_actions(),
            [output(minted, recipient.clone())]
        );
        let received = if recipient == own() {
            vec![minted]
        } else {
            vec![]
        };
        assert_claims(&execution, &received);
        assert_eq!(
            execution
                .after
                .effects
                .shielded_mints
                .get(&domain)
                .as_deref(),
            Some(&12)
        );
    }
    let mut inputs = pay(12, &own());
    inputs.retain(|(name, _)| !["key", "changeKey"].contains(name));
    inputs.push(("domain", bytes(domain.0)));
    inputs.push(("nonce", bytes([2; 32])));
    circuit_refuses("mintTo", &inputs, &empty()?)?;
    let execution = run("mintToAnyone", &inputs, &empty()?)?;
    let minted = coin(2, color, 12);
    assert_claims(&execution, &[minted]);
    let pot = slot(&execution.after.state, POT);
    let StateValue::Cell(pot) = &pot else {
        panic!("expected a Cell")
    };
    assert_eq!(**pot, AlignedValue::from(minted));
    Ok(())
}

fn state_hex(state: &ChargedState<Db>) -> Result<String> {
    let snapshot = ContractState::<Db> {
        data: state.clone(),
        ..Default::default()
    };
    let mut bytes = vec![];
    tagged_serialize(&snapshot, &mut bytes)?;
    Ok(hex::encode(bytes))
}

fn claimed<T: Serializable>(claims: impl IntoIterator<Item = T>) -> Result<Json> {
    let mut digests = vec![];
    for claim in claims {
        let mut bytes = vec![];
        claim.serialize(&mut bytes)?;
        digests.push(hex::encode(bytes));
    }
    digests.sort();
    Ok(json!(digests))
}

fn plain(value: &Json) -> Json {
    if let Some(fields) = value["fields"].as_array() {
        return fields
            .iter()
            .map(|field| {
                let name = field["name"].as_str().expect("field name");
                (name.to_owned(), plain(&field["value"]))
            })
            .collect::<serde_json::Map<_, _>>()
            .into();
    }
    if let Some(values) = value["values"].as_array() {
        let bytes: Vec<u8> = values.iter().map(|v| v.as_u64().unwrap() as u8).collect();
        return json!(hex::encode(bytes));
    }
    value["value"].clone()
}

fn compact_inputs(entry: &str, arguments: &Json) -> Result<Inputs> {
    let digest = |value: &Json| -> Result<Json> {
        let bytes = hex::decode(value.as_str().context("bytes")?)?;
        Ok(json!({"kind":"bytes", "values":bytes}))
    };
    let names: &[&str] = match entry {
        "deposit" | "readBack" | "mergeReceived" => &["offered", "key"],
        "store" => &["offered"],
        "pay" => &["key", "changeKey", "amount", "isContract", "recipient"],
        "merge" => &["first", "second", "result"],
        "payAnyone" => &[
            "key",
            "partKey",
            "changeKey",
            "amount",
            "isContract",
            "recipient",
        ],
        "payReceived" => &[
            "offered",
            "partKey",
            "changeKey",
            "amount",
            "isContract",
            "recipient",
        ],
        "split" => &["key", "partKey", "changeKey", "amount"],
        "inTwoParts" => &["first", "offered", "amount", "recipient"],
        "throughCell" | "throughMap" | "throughList" => &["offered", "amount", "recipient"],
        "mint" => &["domain", "nonce", "amount"],
        other => anyhow::bail!("no entrypoint {other}"),
    };
    let mut inputs = vec![];
    for (name, value) in names.iter().zip(arguments.as_array().context("arguments")?) {
        match *name {
            "offered" => inputs.extend([
                ("offered_nonce", digest(&value["nonce"])?),
                ("offered_color", digest(&value["color"])?),
                ("offered_value", value["value"].clone()),
            ]),
            "first" if entry == "inTwoParts" => inputs.extend([
                ("first_nonce", digest(&value["nonce"])?),
                ("first_color", digest(&value["color"])?),
                ("first_value", value["value"].clone()),
            ]),
            "amount" | "isContract" => inputs.push((*name, value.clone())),
            _ => inputs.push((*name, digest(value)?)),
        }
    }
    match entry {
        "store" => inputs.push(("key", bytes([0; 32]))),
        "mint" => {
            inputs.push(("isContract", json!(true)));
            inputs.push(("recipient", bytes([0; 32])));
        }
        _ => {}
    }
    Ok(inputs)
}

#[test]
#[ignore = "requires fresh Coins artifacts in NOCTIUM_COINS_DIR"]
fn compact_makes_the_same_calls() -> Result<()> {
    let recorded: Json = serde_json::from_str(include_str!(
        "../../tests/fixtures/coins/compact-0.38.0.json"
    ))?;
    let mut states = BTreeMap::from([("start".to_owned(), empty()?)]);
    assert_eq!(state_hex(&states["start"])?, recorded["start"]);
    for case in recorded["cases"].as_array().context("cases")? {
        let name = case["name"].as_str().context("name")?;
        let entry = case["circuit"].as_str().context("circuit")?;
        let before = &states[case["before"].as_str().context("before")?];
        let inputs = compact_inputs(entry, &case["arguments"])?;
        let execution = run(entry, &inputs, before).context(name.to_owned())?;
        assert_eq!(state_hex(&execution.after.state)?, case["state"], "{name}");
        let effects = &execution.after.effects;
        for (claims, field) in [
            (
                claimed(effects.claimed_nullifiers.iter().map(|n| n.0))?,
                "nullifiers",
            ),
            (
                claimed(effects.claimed_shielded_receives.iter().map(|c| c.0))?,
                "receives",
            ),
            (
                claimed(effects.claimed_shielded_spends.iter().map(|c| c.0))?,
                "spends",
            ),
        ] {
            assert_eq!(claims, case[field], "{name} {field}");
        }
        let returned = execution.returns_json();
        if entry == "mergeReceived" {
            assert_eq!(plain(&returned["merged"]), case["result"], "{name}");
        }
        if entry.starts_with("pay") {
            for part in ["sent", "change"] {
                assert_eq!(
                    plain(&returned[part]),
                    case["result"][part],
                    "{name} {part}"
                );
            }
        }
        states.insert(name.to_owned(), execution.after.state);
    }
    for case in recorded["refusals"].as_array().context("refusals")? {
        let entry = case["circuit"].as_str().context("circuit")?;
        let before = &states[case["before"].as_str().context("before")?];
        let reason = match entry {
            "deposit" | "readBack" => CIRCUIT,
            "pay" | "payAnyone" | "payReceived" => OVERSPENT,
            "merge" => MEMBERSHIP,
            "mergeReceived" if case["arguments"][0]["color"] == hex::encode(NATIVE) => TOO_LARGE,
            "mergeReceived" => CIRCUIT,
            other => anyhow::bail!("no refusal of {other}"),
        };
        refused(
            run(entry, &compact_inputs(entry, &case["arguments"])?, before),
            reason,
        );
    }
    Ok(())
}
