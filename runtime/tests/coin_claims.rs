#[path = "common/coin_exchange.rs"]
mod coin_exchange;
#[path = "common/refusal.rs"]
mod refusal;

use anyhow::{Context, Result, ensure};
use base_crypto::{
    fab::AlignedValue,
    hash::HashOutput,
    time::{Duration, Timestamp},
};
use coin_exchange::CoinExchange;
use coin_structure::{
    coin::{Info, Nonce, PublicKey, ShieldedTokenType},
    contract::ContractAddress,
    transfer::{Recipient, SenderEvidence},
};
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan, ShieldedAction, WalletCoins, check, create_state,
    field_value, load_circuit, prepare_with_context, shielded_offers,
};
use onchain_runtime::{
    communication_commitment,
    context::{Effects, QueryContext},
    ops::{Key, Op},
    result_mode::ResultModeVerify,
    state::{ChargedState, StateValue},
};
use rand::{SeedableRng, rngs::StdRng};
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::PathBuf,
};
use transient_crypto::{
    curve::Fr, encryption, fab::AlignedValueExt, proofs::ProofPreimage, repr::FieldRepr,
};
use zswap::{Offer, ledger::State};

const OWNER: ContractAddress = ContractAddress(HashOutput([4; 32]));
const PAYEE: PublicKey = PublicKey(HashOutput([9; 32]));
const DOMAIN: HashOutput = HashOutput([3; 32]);
const VALUE: u128 = 5;
const PAID: u128 = 2;
const HOST: &str = "native state transcript rejected (spent nullifier or state mismatch)";
const HOST_LOOKUP: &str = "native map membership query rejected";
const LEDGER_PROGRAM: &str = "index out of bounds in idx: 1 >= 1";

const RECEIVED: &str = "faerie-gold attempt with commitment";
const SPENT: &str = "double-spend attempt with nullifier";

type Program = Vec<Op<ResultModeVerify, Db>>;

fn open(entry: &str, suffix: &str) -> Result<fs::File> {
    let directory = PathBuf::from(env::var("NOCTIUM_COIN_CLAIMS_DIR")?);
    let contract = match entry {
        "receiveEach" => "CoinRelay",
        "keep" | "resetPot" | "spendPot" | "spendKept" | "spendPlaced" => "CoinPlaces",
        "save" | "paySaved" | "payReceived" => "CoinConditions",
        _ => "CoinClaims",
    };
    let path = directory.join(format!("{contract}.{entry}.{suffix}"));
    fs::File::open(&path).with_context(|| path.display().to_string())
}

fn plan(entry: &str) -> Result<Plan> {
    Ok(serde_json::from_reader(open(entry, "impact.json")?)?)
}

fn circuit(entry: &str) -> Result<CheckedCircuit> {
    load_circuit(open(entry, "zkir")?)
}

fn bytes(value: HashOutput) -> Json {
    json!({"kind":"bytes","values":value.0})
}

fn coin(nonce: u8, value: u128) -> Info {
    Info {
        nonce: Nonce(HashOutput([nonce; 32])),
        type_: ShieldedTokenType(HashOutput([1; 32])),
        value,
    }
}

fn sent(coin: &Info, value: u128) -> Info {
    coin.evolve_from(b"midnight:kernel:nonce_evolve", value, coin.type_)
}

fn change(coin: &Info) -> Info {
    coin.evolve_from(
        b"midnight:kernel:nonce_evolve/2",
        coin.value - PAID,
        coin.type_,
    )
}

fn own() -> Recipient {
    Recipient::Contract(OWNER)
}

fn offers(coins: &[(&str, &Info)]) -> Json {
    let mut inputs = json!({"domain":bytes(DOMAIN), "minted":"0"});
    for (name, coin) in coins {
        inputs[format!("{name}_nonce")] = bytes(coin.nonce.0);
        inputs[format!("{name}_color")] = bytes(coin.type_.0);
        inputs[format!("{name}_value")] = json!(coin.value.to_string());
    }
    inputs
}

fn credit(a: &Info, b: &Info, second: bool) -> Json {
    let mut inputs = offers(&[("a", a), ("b", b)]);
    inputs["second"] = json!(second);
    inputs
}

fn payment(offered: &Info, recipient: &Recipient) -> Json {
    let (contract, target) = match recipient {
        Recipient::Contract(address) => (true, address.0),
        Recipient::User(key) => (false, key.0),
    };
    let mut inputs = offers(&[("b", offered)]);
    inputs["paid"] = json!(PAID.to_string());
    inputs["toContract"] = json!(contract);
    inputs["recipient"] = bytes(target);
    inputs
}

fn split(offered: &Info) -> Json {
    let mut inputs = offers(&[("b", offered)]);
    inputs["paid"] = json!(PAID.to_string());
    inputs
}

fn minted(nonce: u8) -> Info {
    Info {
        type_: OWNER.custom_shielded_token_type(DOMAIN),
        ..coin(nonce, VALUE)
    }
}

fn mint_twice(a: u8, b: u8) -> Json {
    let [domain, a, b] = [DOMAIN, HashOutput([a; 32]), HashOutput([b; 32])].map(bytes);
    json!({"domain":domain, "a":a, "b":b})
}

fn payee() -> Json {
    json!({"recipient":bytes(PAYEE.0)})
}

fn commitments(coins: [&Info; 3]) -> Json {
    let [first, second, third] = coins.map(|coin| bytes(coin.commitment(&own()).0));
    json!({"first":first, "second":second, "third":third})
}

fn empty() -> Result<ChargedState<Db>> {
    let config = [
        ("credited", json!("0")),
        ("coins", json!([])),
        ("others", json!([])),
        ("work", json!("0")),
    ];
    create_state(
        &plan("store")?,
        &config.map(|(name, value)| (name.into(), value)).into(),
    )
}

fn empty_places() -> Result<ChargedState<Db>> {
    let zero = bytes(HashOutput([0; 32]));
    let config = [
        ("queue", json!([])),
        ("bag", json!([])),
        ("places", json!([])),
        ("pot", json!({"nonce":zero, "color":zero, "value":"0"})),
    ];
    create_state(
        &plan("keep")?,
        &config.map(|(name, value)| (name.into(), value)).into(),
    )
}

fn prepare(entry: &str, inputs: &Json, state: &ChargedState<Db>) -> Result<Execution> {
    let inputs: BTreeMap<String, Json> = serde_json::from_value(inputs.clone())?;
    let context = QueryContext::new(state.clone(), OWNER);
    prepare_with_context(&plan(entry)?, &inputs, context, &INITIAL_PARAMETERS)
}

fn run(entry: &str, inputs: &Json, state: &ChargedState<Db>) -> Result<Execution> {
    let execution = prepare(entry, inputs, state)?;
    check(&execution, &circuit(entry)?).context("circuit")?;
    Ok(execution)
}

fn preimage(honest: &ProofPreimage, exchange: &CoinExchange, program: &Program) -> ProofPreimage {
    let mut changed = honest.clone();
    changed.inputs = exchange.fields(&honest.inputs);
    changed.private_transcript = exchange.fields(&honest.private_transcript);
    changed.public_transcript_inputs = program_fields(program);
    changed.public_transcript_outputs = read_fields(program);
    let fields: Vec<_> = changed.inputs.iter().copied().map(field_value).collect();
    let opening = Fr::from(41u64);
    let output = AlignedValue::concat([].iter());
    let commitment = communication_commitment(AlignedValue::concat(&fields), output, opening);
    changed.communications_commitment = Some((commitment, opening));
    changed
}

fn ledger_runs(program: &Program, state: &ChargedState<Db>) -> Result<Effects<Db>> {
    let context = QueryContext::new(state.clone(), OWNER);
    let model = &INITIAL_PARAMETERS.cost_model.runtime_cost_model;
    let result = context.query(program, None, model);
    result
        .map(|result| result.context.effects)
        .map_err(|error| anyhow::anyhow!("{error:?}"))
}

struct Case {
    name: &'static str,
    entry: &'static str,
    recipient: Recipient,
    two_coins: Json,
    one_coin: Json,
    exchanged: Vec<(Info, Info)>,
    before: ChargedState<Db>,
    after: ChargedState<Db>,
    repeated: usize,
}

fn cases() -> Result<Vec<Case>> {
    let user = Recipient::User(PAYEE);
    let [a, b, c] = [6, 7, 8].map(|nonce| coin(nonce, VALUE));
    let empty = empty()?;
    let both = run("store", &offers(&[("a", &a), ("b", &b)]), &empty)?
        .after
        .state;
    let one = run("storeTwice", &offers(&[("a", &a)]), &empty)?
        .after
        .state;
    let received = |name, entry, two_coins, one_coin, exchanged| Case {
        name,
        entry,
        recipient: user.clone(),
        two_coins,
        one_coin,
        exchanged,
        before: empty.clone(),
        after: empty.clone(),
        repeated: 1,
    };
    let late = |name, entry, call: &dyn Fn(&Info) -> Json, again: Info| {
        let other = Info {
            nonce: b.nonce,
            ..again
        };
        Case {
            name,
            entry,
            two_coins: call(&other),
            one_coin: call(&again),
            recipient: user.clone(),
            exchanged: vec![(other, again)],
            before: both.clone(),
            after: both.clone(),
            repeated: 1,
        }
    };
    let spent = |name, entry, exchanged, repeated| Case {
        name,
        entry,
        recipient: user.clone(),
        two_coins: payee(),
        one_coin: payee(),
        exchanged,
        before: both.clone(),
        after: one.clone(),
        repeated,
    };
    Ok(vec![
        received(
            "receive and receive",
            "credit",
            credit(&a, &b, true),
            credit(&a, &a, true),
            vec![(b, a)],
        ),
        received(
            "receive into two Maps",
            "store",
            offers(&[("a", &a), ("b", &b)]),
            offers(&[("a", &a), ("b", &a)]),
            vec![(b, a)],
        ),
        received(
            "receive in a loop",
            "receiveEach",
            commitments([&a, &b, &c]),
            commitments([&a, &b, &a]),
            vec![(c, a)],
        ),
        Case {
            repeated: 2,
            ..received(
                "mint twice",
                "mintTwice",
                mint_twice(6, 7),
                mint_twice(6, 6),
                vec![(minted(7), minted(6))],
            )
        },
        late(
            "receive the change",
            "payAndReceive",
            &|coin| payment(coin, &user),
            change(&a),
        ),
        late(
            "receive a part of a split coin",
            "splitAndReceive",
            &split,
            sent(&a, PAID),
        ),
        spent(
            "spend and spend",
            "payBoth",
            vec![(b, a), (sent(&b, VALUE), sent(&a, VALUE))],
            2,
        ),
        spent("merge with itself", "mergeBoth", vec![(b, a)], 1),
    ])
}

fn op_fields(op: &Op<ResultModeVerify, Db>) -> Vec<Fr> {
    let mut fields = vec![];
    op.field_repr(&mut fields);
    fields
}

fn program_fields(program: &[Op<ResultModeVerify, Db>]) -> Vec<Fr> {
    program.iter().flat_map(op_fields).collect()
}

fn read_fields(program: &[Op<ResultModeVerify, Db>]) -> Vec<Fr> {
    let mut fields = vec![];
    for op in program {
        if let Op::Popeq { result, .. } = op {
            result.value_only_field_repr(&mut fields);
        }
    }
    fields
}

fn repeated_claims(program: &[Op<ResultModeVerify, Db>]) -> Vec<usize> {
    let mut claimed = BTreeSet::new();
    let mut repeated = vec![];
    for (at, window) in program.windows(7).enumerate() {
        let [
            slot @ Op::Idx {
                push_path: true, ..
            },
            digest @ Op::Push {
                value: StateValue::Cell(_),
                ..
            },
            Op::Push {
                value: StateValue::Array(_),
                ..
            },
            Op::Dup { n: 2 },
            Op::Dup { n: 2 },
            Op::Member,
            Op::Idx { path, .. },
        ] = window
        else {
            continue;
        };
        assert!(path.iter().all(|key| *key == Key::Stack));
        let claim: Vec<_> = [slot, digest].into_iter().flat_map(op_fields).collect();
        if !claimed.insert(format!("{claim:?}")) {
            repeated.push(at + 5);
        }
    }
    repeated
}

fn without_membership(
    program: &[Op<ResultModeVerify, Db>],
    steps: &[usize],
) -> Vec<Op<ResultModeVerify, Db>> {
    let mut changed = program.to_vec();
    for step in steps {
        changed[*step - 1] = Op::Type;
        changed[*step] = Op::Type;
    }
    changed
}

#[test]
#[ignore = "requires fresh CoinClaims artifacts in NOCTIUM_COIN_CLAIMS_DIR"]
fn one_call_cannot_name_a_coin_twice() -> Result<()> {
    for case in cases()? {
        let Case { name, entry, .. } = case;
        let circuit = circuit(entry)?;
        let honest = run(entry, &case.two_coins, &case.before).context(name)?;
        ledger_runs(&honest.program, &case.before).context(name)?;
        assert_eq!(repeated_claims(&honest.program), [0; 0], "{name}");
        let writers = [
            "store",
            "mintTwice",
            "payAndReceive",
            "splitAndReceive",
            "mergeBoth",
        ];
        let writes = writers.contains(&entry);
        let host = if writes { HOST_LOOKUP } else { HOST };
        refused_in(name, prepare(entry, &case.one_coin, &case.after), host);

        let exchange = CoinExchange::new(OWNER, case.recipient, &case.exchanged);
        let program = exchange.program(&honest.program);
        let call = preimage(&honest.preimage, &exchange, &program);
        let activity = call
            .check(circuit.as_ir())
            .map_err(|error| anyhow::anyhow!("{name}: {error}"))?;
        assert_eq!(activity, honest.activity_schedule, "{name}");
        refused_in(name, ledger_runs(&program, &case.after), LEDGER_PROGRAM);

        let steps = repeated_claims(&program);
        assert_eq!(steps.len(), case.repeated, "{name}");
        let changed = without_membership(&program, &steps);
        ledger_runs(&changed, &case.after).with_context(|| format!("{name}: only the step"))?;
        let first = steps[0] - 1;
        let position = program_fields(&program[..first]).len();
        let [given, fixed] = [&changed, &program].map(|program| op_fields(&program[first])[0]);
        let reason = format!(
            "Public transcript input mismatch for input {position}; \
             expected: {:?}, computed: {:?}",
            Some(given),
            Some(fixed)
        );
        let call = preimage(&honest.preimage, &exchange, &changed);
        assert_eq!(
            call.public_transcript_inputs.len(),
            program_fields(&program).len(),
            "{name}"
        );
        refused_in(name, call.check(circuit.as_ir()), &reason);
    }
    Ok(())
}

fn hashes(entry: &str) -> Result<Vec<Json>> {
    let circuit: Json = serde_json::from_reader(open(entry, "zkir")?)?;
    let instructions = circuit["instructions"].as_array().context("instructions")?;
    let hashes = instructions
        .iter()
        .filter(|instruction| instruction["op"] == "persistent_hash");
    Ok(hashes
        .map(|hash| json!([hash["alignment"], hash["inputs"]]))
        .collect())
}

#[test]
#[ignore = "requires fresh CoinClaims artifacts in NOCTIUM_COIN_CLAIMS_DIR"]
fn a_circuit_hashes_each_coin_once() -> Result<()> {
    let expected = [
        ("payAndReceive", 4),
        ("payBoth", 4),
        ("spendKept", 4),
        ("spendPot", 2),
        ("spendPlaced", 2),
        ("paySaved", 2),
        ("payReceived", 3),
        ("mergeBoth", 3),
        ("mintTwice", 4),
        ("splitAndReceive", 4),
        ("storeTwice", 1),
        ("keep", 3),
    ];
    for (entry, count) in expected {
        let hashes = hashes(entry)?;
        assert_eq!(hashes.len(), count, "{entry}");
        for (at, hash) in hashes.iter().enumerate() {
            assert!(
                !hashes[..at].contains(hash),
                "{entry} repeats the hash {hash}"
            );
        }
    }
    Ok(())
}

fn positions_of_claims_on(program: &Program, coin: &Info) -> Vec<usize> {
    let commitment = AlignedValue::from(coin.commitment(&own()).0);
    let names = |op: &Op<ResultModeVerify, Db>| {
        let Op::Push {
            value: StateValue::Cell(cell),
            ..
        } = op
        else {
            return false;
        };
        AlignedValue::from((**cell).clone()) == commitment
    };
    (0..program.len())
        .filter(|at| names(&program[*at]))
        .collect()
}

#[test]
#[ignore = "requires fresh CoinClaims artifacts in NOCTIUM_COIN_CLAIMS_DIR"]
fn the_circuit_ties_every_claim_to_the_one_commitment() -> Result<()> {
    let [a, b, other] = [6, 7, 8].map(|nonce| coin(nonce, VALUE));
    let empty = empty()?;
    let both = run("store", &offers(&[("a", &a), ("b", &b)]), &empty)?
        .after
        .state;
    let user = Recipient::User(PAYEE);
    let merged = sent(&a, 2 * VALUE);
    let calls = [
        ("payAndReceive", payment(&other, &user), &both, change(&a)),
        ("mintTwice", mint_twice(6, 7), &empty, minted(6)),
        ("mintTwice", mint_twice(6, 7), &empty, minted(7)),
        ("splitAndReceive", split(&other), &both, sent(&a, PAID)),
        ("splitAndReceive", split(&other), &both, change(&a)),
        ("mergeBoth", payee(), &both, merged),
    ];
    for (entry, inputs, state, own_coin) in calls {
        let circuit = circuit(entry)?;
        let honest = run(entry, &inputs, state).context(entry)?;
        let claims = positions_of_claims_on(&honest.program, &own_coin);
        assert_eq!(
            claims.len(),
            2,
            "{entry} pays the coin to itself and receives it"
        );
        let exchange = CoinExchange::new(OWNER, user.clone(), &[(own_coin, other)]);
        for claim in claims {
            let mut program = honest.program.clone();
            program[claim] = exchange.operation(&program[claim]);
            let [given, fixed] = [&program, &honest.program].map(|program| program_fields(program));
            let position = (0..fixed.len())
                .find(|at| given[*at] != fixed[*at])
                .context(entry)?;
            let reason = format!(
                "Public transcript input mismatch for input {position}; \
                 expected: {:?}, computed: {:?}",
                Some(given[position]),
                Some(fixed[position])
            );
            let mut call = honest.preimage.clone();
            call.public_transcript_inputs = given;
            refused_in(entry, call.check(circuit.as_ir()), &reason);
        }
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh CoinClaims artifacts in NOCTIUM_COIN_CLAIMS_DIR"]
fn an_inactive_receive_claims_nothing() -> Result<()> {
    let a = coin(6, VALUE);
    let b = coin(7, VALUE + 1);
    let execution = run("credit", &credit(&a, &b, false), &empty()?)?;
    let receives = &execution.after.effects.claimed_shielded_receives;
    assert_eq!(receives.size(), 1);
    assert!(receives.member(&a.commitment(&own())));
    assert_eq!(
        slots(&execution.after.state)[0],
        StateValue::from(AlignedValue::from(a.value))
    );
    Ok(())
}

fn offer(
    execution: &Execution,
    coins: &State<Db>,
    second: u64,
) -> Result<Option<Offer<ProofPreimage, Db>>> {
    let mut rng = StdRng::seed_from_u64(second);
    let key = encryption::SecretKey::new(&mut rng).public_key();
    let wallet = WalletCoins {
        encryption_keys: BTreeMap::from([(PAYEE, key)]),
        ..WalletCoins::default()
    };
    let offers = shielded_offers(&[execution.coins()], coins, wallet, &mut rng)?;
    ensure!(offers.fallible.is_none());
    Ok(offers.guaranteed)
}

fn settle(execution: &Execution, coins: &State<Db>, second: u64) -> Result<State<Db>> {
    let offer = offer(execution, coins, second)?.context("no offer")?;
    let coins = coins.try_apply(&offer, None)?.0;
    let now = Timestamp::from_secs(second);
    Ok(coins.post_block_update(now, Duration::from_secs(60)))
}

#[test]
#[ignore = "requires fresh CoinClaims artifacts in NOCTIUM_COIN_CLAIMS_DIR"]
fn the_ledger_takes_each_coin_once() -> Result<()> {
    let [a, b, c, d] = [6, 7, 8, 9].map(|nonce| coin(nonce, VALUE));
    let store = run("store", &offers(&[("a", &a), ("b", &b)]), &empty()?)?;
    let coins = settle(&store, &State::new(), 1)?;
    let user = Recipient::User(PAYEE);
    let pay = |offered: &Info| {
        run(
            "payAndReceive",
            &payment(offered, &user),
            &store.after.state,
        )
    };
    let later = settle(&pay(&c)?, &coins, 2)?;
    refused(settle(&pay(&d)?, &later, 3), SPENT);
    for stored in [a, b] {
        refused(settle(&pay(&stored)?, &coins, 2), RECEIVED);
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh CoinClaims artifacts in NOCTIUM_COIN_CLAIMS_DIR"]
fn work_after_a_checkpoint_divides_a_call() -> Result<()> {
    let [a, b] = [6, 7].map(|nonce| coin(nonce, VALUE));
    let [first, second] = [1, 2].map(|key| bytes(HashOutput([key; 32])));
    let amount = json!(VALUE.to_string());
    let mut two_parts = offers(&[("a", &a), ("b", &b)]);
    let mut read_back = offers(&[("a", &a)]);
    let keys = json!({"aKey":first, "bKey":second, "domain":bytes(DOMAIN)});
    for inputs in [&mut two_parts, &mut read_back] {
        let inputs = inputs.as_object_mut().context("inputs")?;
        inputs.remove("minted");
        inputs.extend(keys.as_object().context("keys")?.clone());
    }
    two_parts["before"] = amount.clone();
    two_parts["after"] = amount.clone();
    read_back["minted"] = amount;
    for (entry, inputs) in [("twoParts", two_parts), ("readBack", read_back)] {
        let execution = run(entry, &inputs, &empty()?)?;
        let parts = [&execution.guaranteed, &execution.fallible].map(Option::is_some);
        assert_eq!(parts, [true, true], "{entry}");
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh CoinClaims artifacts in NOCTIUM_COIN_CLAIMS_DIR"]
fn a_call_for_a_free_key_fails_when_the_key_is_used() -> Result<()> {
    let [a, b, c, d] = [6, 7, 8, 9].map(|nonce| coin(nonce, VALUE));
    let free = empty()?;
    let used = run("store", &offers(&[("a", &a), ("b", &b)]), &free)?
        .after
        .state;
    let call = run("store", &offers(&[("a", &c), ("b", &d)]), &free)?;
    ledger_runs(&call.program, &free)?;
    refused(ledger_runs(&call.program, &used), "ReadMismatch");
    Ok(())
}

const COINS: usize = 1;
const QUEUE: usize = 0;
const BAG: usize = 1;
const PLACES: usize = 2;
const POT: usize = 3;

fn slots(state: &ChargedState<Db>) -> Vec<StateValue<Db>> {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected state slots")
    };
    slots.iter().map(|slot| (*slot).clone()).collect()
}

fn cell(coin: Info) -> StateValue<Db> {
    StateValue::from(AlignedValue::from(coin))
}

fn kept(a: &Info, b: &Info, c: &Info) -> Json {
    let mut inputs = offers(&[("a", a), ("b", b), ("c", c)]);
    inputs["owner"] = bytes(HashOutput([1; 32]));
    inputs["index"] = json!("3");
    inputs
}

fn spend_kept(b: &Info) -> Json {
    let mut inputs = offers(&[("b", b)]);
    let fields = inputs.as_object_mut().expect("inputs");
    fields.remove("domain");
    fields.remove("minted");
    inputs["recipient"] = bytes(PAYEE.0);
    inputs
}

#[test]
#[ignore = "requires fresh CoinClaims artifacts in NOCTIUM_COIN_CLAIMS_DIR"]
fn a_coin_is_paid_from_each_container() -> Result<()> {
    let [a, b, c, other] = [6, 7, 8, 9].map(|nonce| coin(nonce, VALUE));
    let keep = run("keep", &kept(&a, &b, &c), &empty_places()?)?;
    let coins = settle(&keep, &State::new(), 1)?;
    let spent = run("spendKept", &spend_kept(&b), &keep.after.state)?;
    let user = Recipient::User(PAYEE);
    let paid = |coin: &Info| {
        let output = ShieldedAction::Output {
            coin: sent(coin, VALUE),
            recipient: user.clone(),
        };
        [ShieldedAction::Input { coin: *coin }, output]
    };
    assert_eq!(spent.shielded_actions(), [paid(&a), paid(&b)].concat());
    let mut expected = slots(&keep.after.state);
    let start = slots(&empty_places()?);
    expected[QUEUE] = start[QUEUE].clone();
    expected[BAG] = start[BAG].clone();
    assert_eq!(slots(&spent.after.state), expected);

    let owner = bytes(HashOutput([1; 32]));
    let place = json!({"owner":owner, "index":"3", "recipient":bytes(PAYEE.0)});
    let placed = run("spendPlaced", &place, &spent.after.state)?;
    assert_eq!(placed.shielded_actions(), paid(&c));
    let owner = AlignedValue::from(HashOutput([1; 32]));
    let StateValue::Map(places) = &mut expected[PLACES] else {
        panic!("expected a Map")
    };
    *places = places.insert(owner, StateValue::Map(Default::default()));
    assert_eq!(slots(&placed.after.state), expected);
    let paid = settle(&placed, &settle(&spent, &coins, 2)?, 3)?;
    for coin in [a, b, c] {
        let payment = sent(&coin, VALUE).commitment(&user);
        assert!(paid.coin_coms_set.contains_key(&payment));
    }

    let absent = prepare("spendKept", &spend_kept(&other), &keep.after.state);
    refused(
        absent.and_then(|call| check(&call, &circuit("spendKept")?)),
        "assertion",
    );
    refused(
        run("spendKept", &spend_kept(&b), &spent.after.state),
        "head of empty List",
    );
    refused(
        prepare("spendPlaced", &place, &placed.after.state),
        "missing map path key",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh CoinClaims artifacts in NOCTIUM_COIN_CLAIMS_DIR"]
fn a_received_coin_joins_a_stored_coin() -> Result<()> {
    let [a, b, c] = [6, 7, 8].map(|nonce| coin(nonce, VALUE));
    let store = run("store", &offers(&[("a", &a), ("b", &b)]), &empty()?)?;
    let coins = settle(&store, &State::new(), 1)?;
    let both = run("mergeBoth", &payee(), &store.after.state)?;
    let coins = settle(&both, &coins, 2)?;
    let state = &both.after.state;
    let joined = run("mergeReceived", &offers(&[("a", &c)]), state)?;
    let [
        ShieldedAction::Output {
            coin: received,
            recipient: holder,
        },
        ShieldedAction::Input { coin: stored },
        ShieldedAction::Input { coin: spent },
        ShieldedAction::Output {
            coin: merged,
            recipient: keeper,
        },
    ] = joined.shielded_actions()
    else {
        panic!("{:?}", joined.shielded_actions())
    };
    assert_eq!((received, holder, spent, keeper), (&c, &own(), &c, &own()));
    assert_eq!([stored.value, merged.value], [2 * VALUE, 3 * VALUE]);
    let key = |name: &[u8]| {
        let mut key = [0; 32];
        key[..name.len()].copy_from_slice(name);
        AlignedValue::from(HashOutput(key))
    };
    let mut expected = slots(state);
    let StateValue::Map(records) = &mut expected[COINS] else {
        panic!("expected a Map")
    };
    *records = records.insert(key(b"merged"), cell(*merged));
    assert_eq!(slots(&joined.after.state), expected);
    let merged_offer = offer(&joined, &coins, 3)?.context("missing merge offer")?;
    assert_eq!(merged_offer.inputs.len(), 1);
    assert_eq!(merged_offer.transient.len(), 1);
    let transient = merged_offer.transient.iter_deref().next().unwrap();
    assert_eq!(
        transient.nullifier,
        c.nullifier(&SenderEvidence::Contract(OWNER))
    );
    assert_eq!(transient.coin_com, c.commitment(&own()));
    let paid = settle(&joined, &coins, 3)?;
    assert!(paid.coin_coms_set.contains_key(&merged.commitment(&own())));
    Ok(())
}

#[test]
#[ignore = "requires fresh CoinClaims artifacts in NOCTIUM_COIN_CLAIMS_DIR"]
fn a_reset_cell_holds_no_coin() -> Result<()> {
    let [a, b, c] = [6, 7, 8].map(|nonce| coin(nonce, VALUE));
    let keep = run("keep", &kept(&a, &b, &c), &empty_places()?)?;
    let coins = settle(&keep, &State::new(), 1)?;
    assert_eq!(slots(&keep.after.state)[POT], cell(a));
    let paid = settle(&run("spendPot", &payee(), &keep.after.state)?, &coins, 2)?;
    let payment = sent(&a, VALUE).commitment(&Recipient::User(PAYEE));
    assert!(paid.coin_coms_set.contains_key(&payment));

    let reset = run("resetPot", &json!({}), &keep.after.state)?;
    let zero = Info {
        nonce: Nonce(HashOutput([0; 32])),
        type_: ShieldedTokenType(HashOutput([0; 32])),
        value: 0,
    };
    let mut expected = slots(&keep.after.state);
    expected[POT] = cell(zero);
    assert_eq!(slots(&reset.after.state), expected);
    assert_eq!(reset.shielded_actions(), []);
    let spend = run("spendPot", &payee(), &reset.after.state)?;
    refused(
        settle(&spend, &coins, 2),
        "is not in the coin commitment tree",
    );
    Ok(())
}

fn nothing_saved() -> Result<ChargedState<Db>> {
    create_state(&plan("save")?, &[("saved".into(), json!([]))].into())
}

fn choice(pays: bool) -> Json {
    json!({"pays":pays, "recipient":bytes(PAYEE.0)})
}

fn received(coin: &Info, pays: bool) -> Json {
    let mut inputs = offers(&[("b", coin)]);
    inputs["minted"] = json!(VALUE.to_string());
    inputs["pays"] = json!(pays);
    inputs["recipient"] = bytes(PAYEE.0);
    inputs
}

fn claimed(spent: &[Info], received: &[Info], paid: &[Info]) -> Effects<Db> {
    let holder = SenderEvidence::Contract(OWNER);
    let user = Recipient::User(PAYEE);
    let mints = received.iter().map(|_| (DOMAIN, VALUE as u64));
    Effects {
        claimed_nullifiers: spent.iter().map(|coin| coin.nullifier(&holder)).collect(),
        claimed_shielded_receives: received
            .iter()
            .map(|coin| coin.commitment(&own()))
            .collect(),
        claimed_shielded_spends: paid
            .iter()
            .map(|coin| sent(coin, VALUE).commitment(&user))
            .collect(),
        shielded_mints: mints.collect(),
        ..Effects::default()
    }
}

fn offered_parts(execution: &Execution, coins: &State<Db>) -> Result<Option<[usize; 3]>> {
    let offer = offer(execution, coins, 1)?;
    Ok(offer.map(|offer| {
        [
            offer.inputs.len(),
            offer.outputs.len(),
            offer.transient.len(),
        ]
    }))
}

fn output(coin: Info, recipient: Recipient) -> ShieldedAction {
    ShieldedAction::Output { coin, recipient }
}

fn holds_payment(coins: &State<Db>, coin: &Info) -> bool {
    let payment = sent(coin, VALUE).commitment(&Recipient::User(PAYEE));
    coins.coin_coms_set.contains_key(&payment)
}

#[test]
#[ignore = "requires fresh CoinClaims artifacts in NOCTIUM_COIN_CLAIMS_DIR"]
fn a_stored_coin_is_paid_only_when_the_condition_is_true() -> Result<()> {
    let a = minted(6);
    let mut inputs = offers(&[("a", &a)]);
    inputs["minted"] = json!(VALUE.to_string());
    let save = run("save", &inputs, &nothing_saved()?)?;
    let coins = settle(&save, &State::new(), 1)?;

    let kept = run("paySaved", &choice(false), &save.after.state)?;
    assert_eq!(kept.after.effects, claimed(&[], &[], &[]));
    assert_eq!(kept.shielded_actions(), []);
    assert_eq!(offered_parts(&kept, &coins)?, None);
    assert_eq!(slots(&kept.after.state), slots(&save.after.state));

    let paid = run("paySaved", &choice(true), &kept.after.state)?;
    assert_eq!(paid.after.effects, claimed(&[a], &[], &[a]));
    assert_eq!(
        paid.shielded_actions(),
        [
            ShieldedAction::Input { coin: a },
            output(sent(&a, VALUE), Recipient::User(PAYEE)),
        ]
    );
    assert_eq!(offered_parts(&paid, &coins)?, Some([1, 1, 0]));
    assert_eq!(slots(&paid.after.state), slots(&nothing_saved()?));
    let later = settle(&paid, &coins, 2)?;
    assert!(holds_payment(&later, &a));
    refused(settle(&paid, &later, 3), SPENT);
    refused(
        prepare("paySaved", &choice(true), &paid.after.state),
        "missing map path key",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh CoinClaims artifacts in NOCTIUM_COIN_CLAIMS_DIR"]
fn a_received_coin_is_paid_only_when_the_condition_is_true() -> Result<()> {
    let [b, c] = [7, 8].map(minted);
    let free = nothing_saved()?;
    let paid = run("payReceived", &received(&b, true), &free)?;
    assert_eq!(paid.after.effects, claimed(&[b], &[b], &[b]));
    assert_eq!(
        paid.shielded_actions(),
        [
            output(b, own()),
            ShieldedAction::Input { coin: b },
            output(sent(&b, VALUE), Recipient::User(PAYEE)),
        ]
    );
    assert_eq!(offered_parts(&paid, &State::new())?, Some([0, 1, 1]));
    assert_eq!(slots(&paid.after.state), slots(&free));
    let coins = settle(&paid, &State::new(), 1)?;
    assert!(holds_payment(&coins, &b));
    refused(settle(&paid, &coins, 2), RECEIVED);

    let kept = run("payReceived", &received(&c, false), &free)?;
    assert_eq!(kept.after.effects, claimed(&[], &[c], &[]));
    assert_eq!(kept.shielded_actions(), [output(c, own())]);
    assert_eq!(offered_parts(&kept, &coins)?, Some([0, 1, 0]));
    let coins = settle(&kept, &coins, 2)?;
    assert!(!holds_payment(&coins, &c));

    let paid = run("paySaved", &choice(true), &kept.after.state)?;
    assert_eq!(paid.after.effects, claimed(&[c], &[], &[c]));
    assert_eq!(offered_parts(&paid, &coins)?, Some([1, 1, 0]));
    assert!(holds_payment(&settle(&paid, &coins, 3)?, &c));
    Ok(())
}
