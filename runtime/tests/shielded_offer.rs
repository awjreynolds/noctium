#[path = "common/refusal.rs"]
mod refusal;

use anyhow::{Result, ensure};
use base_crypto::{
    hash::HashOutput,
    time::{Duration, Timestamp},
};
use coin_structure::{
    coin::{Info, Nonce, PublicKey, ShieldedTokenType},
    contract::ContractAddress,
    transfer::{Recipient, SenderEvidence},
};
use ledger::structure::{GUARANTEED_SEGMENT, INITIAL_PARAMETERS};
use noctium_runtime::{
    CallCoins, CoinOffers, Db, Execution, Plan, ShieldedAction, WalletCoins,
    funding::CONTRACT_SEGMENT, prepare_with_context, profile, shielded_offers,
};
use onchain_runtime::{
    context::{Effects, QueryContext},
    state::ChargedState,
};
use rand::{SeedableRng, rngs::StdRng};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use transient_crypto::{encryption, proofs::ProofPreimage};
use zswap::{Input, Offer, ledger::State};

const A: ContractAddress = ContractAddress(HashOutput([10; 32]));
const B: ContractAddress = ContractAddress(HashOutput([11; 32]));
const USER: PublicKey = PublicKey(HashOutput([3; 32]));

fn coin(nonce: u8, value: u128) -> Info {
    Info {
        nonce: Nonce(HashOutput([nonce; 32])),
        type_: ShieldedTokenType(HashOutput([1; 32])),
        value,
    }
}

fn receive(coin: Info, address: ContractAddress) -> ShieldedAction {
    let recipient = Recipient::Contract(address);
    ShieldedAction::Output { coin, recipient }
}

fn pay(coin: Info) -> ShieldedAction {
    let recipient = Recipient::User(USER);
    ShieldedAction::Output { coin, recipient }
}

fn spend(coin: Info) -> ShieldedAction {
    ShieldedAction::Input { coin }
}

fn one_part<'a>(calls: &[(ContractAddress, &'a [ShieldedAction])]) -> Vec<CallCoins<'a>> {
    let call = |&(address, actions)| CallCoins {
        address,
        actions,
        guaranteed: None,
        fallible: None,
    };
    calls.iter().map(call).collect()
}

fn build(
    calls: &[(ContractAddress, &[ShieldedAction])],
    state: &State<Db>,
) -> Result<Offer<ProofPreimage, Db>> {
    let offers = offers(&one_part(calls), state, WalletCoins::default())?;
    ensure!(offers.fallible.is_none());
    offers.guaranteed.ok_or_else(|| anyhow::anyhow!("no offer"))
}

fn offers(
    calls: &[CallCoins<'_>],
    state: &State<Db>,
    wallet: WalletCoins,
) -> Result<CoinOffers<ProofPreimage>> {
    let mut rng = StdRng::seed_from_u64(7);
    let key = encryption::SecretKey::new(&mut rng);
    let wallet = WalletCoins {
        encryption_keys: BTreeMap::from([
            (USER, key.public_key()),
            (
                PublicKey(HashOutput([2; 32])),
                encryption::SecretKey::new(&mut StdRng::seed_from_u64(8)).public_key(),
            ),
        ]),
        ..wallet
    };
    shielded_offers(calls, state, wallet, &mut rng)
}

fn claims(address: ContractAddress, actions: &[ShieldedAction]) -> Effects<Db> {
    let mut effects = Effects::default();
    for action in actions {
        match action {
            ShieldedAction::Input { coin } => {
                let nullifier = coin.nullifier(&SenderEvidence::Contract(address));
                effects.claimed_nullifiers = effects.claimed_nullifiers.insert(nullifier);
            }
            ShieldedAction::Output { coin, recipient } => {
                let commitment = coin.commitment(recipient);
                if *recipient == Recipient::Contract(address) {
                    effects.claimed_shielded_receives =
                        effects.claimed_shielded_receives.insert(commitment);
                } else {
                    effects.claimed_shielded_spends =
                        effects.claimed_shielded_spends.insert(commitment);
                }
            }
        }
    }
    effects
}

struct Divided {
    address: ContractAddress,
    actions: Vec<ShieldedAction>,
    before: Effects<Db>,
    after: Effects<Db>,
}

impl Divided {
    fn new(address: ContractAddress, before: &[ShieldedAction], after: &[ShieldedAction]) -> Self {
        Self {
            address,
            actions: [before, after].concat(),
            before: claims(address, before),
            after: claims(address, after),
        }
    }

    fn coins(&self) -> CallCoins<'_> {
        CallCoins {
            address: self.address,
            actions: &self.actions,
            guaranteed: Some(&self.before),
            fallible: Some(&self.after),
        }
    }

    fn offers(&self, state: &State<Db>, wallet: WalletCoins) -> Result<CoinOffers<ProofPreimage>> {
        offers(&[self.coins()], state, wallet)
    }
}

fn wallet_input(state: &State<Db>, coin: Info) -> Result<Input<ProofPreimage, Db>> {
    let mut rng = StdRng::seed_from_u64(9);
    Ok(Input::new_contract_owned(
        &mut rng,
        &coin,
        None,
        Some(GUARANTEED_SEGMENT),
        B,
        &state.coin_coms,
    )?)
}

type Summary = Option<(usize, usize, usize)>;

fn summary(offer: &Option<Offer<ProofPreimage, Db>>, segment: u16) -> Result<Summary> {
    let Some(offer) = offer else { return Ok(None) };
    let mut proofs = Vec::new();
    proofs.extend(offer.inputs.iter_deref().map(|input| input.proof.clone()));
    proofs.extend(
        offer
            .outputs
            .iter_deref()
            .map(|output| output.proof.clone()),
    );
    for transient in offer.transient.iter_deref() {
        proofs.push(transient.proof_input.clone());
        proofs.push(transient.proof_output.clone());
    }
    for proof in proofs {
        ensure!(
            proof.public_transcript_outputs.last() == Some(&segment.into()),
            "a coin is bound to another part"
        );
    }
    Ok(Some(counts(offer)))
}

fn both(offers: &CoinOffers<ProofPreimage>) -> Result<(Summary, Summary)> {
    Ok((
        summary(&offers.guaranteed, GUARANTEED_SEGMENT)?,
        summary(&offers.fallible, CONTRACT_SEGMENT)?,
    ))
}

fn message(result: Result<CoinOffers<ProofPreimage>>) -> String {
    match result {
        Ok(_) => "an offer".to_owned(),
        Err(error) => error.to_string(),
    }
}

fn block(state: &State<Db>, offer: &Offer<ProofPreimage, Db>, second: u64) -> Result<State<Db>> {
    let (state, _) = state.try_apply(offer, None)?;
    Ok(state.post_block_update(Timestamp::from_secs(second), Duration::from_secs(60)))
}

fn counts(offer: &Offer<ProofPreimage, Db>) -> (usize, usize, usize) {
    (
        offer.inputs.len(),
        offer.outputs.len(),
        offer.transient.len(),
    )
}

#[test]
fn a_coin_of_the_same_transaction_becomes_a_transient() -> Result<()> {
    let state = State::new();
    let actions = [
        receive(coin(2, 10), A),
        spend(coin(2, 10)),
        pay(coin(4, 10)),
    ];
    let offer = build(&[(A, &actions)], &state)?;
    ensure!(counts(&offer) == (0, 1, 1), "{:?}", counts(&offer));
    let transient = offer.transient.iter_deref().next().unwrap();
    ensure!(transient.nullifier == coin(2, 10).nullifier(&SenderEvidence::Contract(A)));
    ensure!(transient.coin_com == coin(2, 10).commitment(&Recipient::Contract(A)));
    let paid = offer.outputs.iter_deref().next().unwrap();
    ensure!(paid.contract_address.is_none());
    let ciphertext = (**paid.ciphertext.as_ref().unwrap()).clone().into();
    let keys = [7, 8].map(|seed| encryption::SecretKey::new(&mut StdRng::seed_from_u64(seed)));
    let read = keys.map(|key| key.decrypt::<Info>(&ciphertext));
    ensure!(read == [Some(coin(4, 10)), None], "{read:?}");
    let kept = build(&[(A, &[receive(coin(3, 10), A)])], &state)?;
    ensure!(
        kept.outputs
            .iter_deref()
            .all(|output| output.ciphertext.is_none())
    );
    ensure!(state.try_apply(&offer, None).is_ok());

    let sent = [receive(coin(5, 3), B)];
    let used = [receive(coin(5, 3), B), spend(coin(5, 3))];
    let offer = build(&[(A, &sent), (B, &used)], &state)?;
    ensure!(counts(&offer) == (0, 0, 1), "{:?}", counts(&offer));
    Ok(())
}

#[test]
fn a_coin_of_an_earlier_block_is_found_by_its_commitment() -> Result<()> {
    let old = coin(2, 10);
    let mut state = block(
        &State::new(),
        &build(&[(A, &[receive(old, A)])], &State::new())?,
        1,
    )?;
    for nonce in 20..40 {
        let owner = if nonce % 2 == 0 { A } else { B };
        let deposit = [receive(coin(nonce, 5), owner)];
        state = block(&state, &build(&[(owner, &deposit)], &state)?, nonce.into())?;
    }
    let actions = [spend(old), pay(coin(4, 4)), receive(coin(5, 6), A)];
    let offer = build(&[(A, &actions)], &state)?;
    ensure!(counts(&offer) == (1, 2, 0), "{:?}", counts(&offer));
    let after = block(&state, &offer, 41)?;
    ensure!(build(&[(A, &[spend(old)])], &after)?.inputs.len() == 1);
    let again = after.try_apply(&build(&[(A, &[spend(old)])], &after)?, None);
    refused(again, "double-spend attempt with nullifier");
    Ok(())
}

#[test]
fn a_coin_of_the_same_block_waits_for_the_next_block() -> Result<()> {
    let received = coin(2, 10);
    let genesis = State::new().post_block_update(Timestamp::from_secs(1), Duration::from_secs(60));
    let deposit = build(&[(A, &[receive(received, A)])], &genesis)?;
    let (mut within, _) = genesis.try_apply(&deposit, None)?;
    within.coin_coms = within.coin_coms.rehash();
    let spending = build(&[(A, &[spend(received)])], &within)?;
    let error = within
        .try_apply(&spending, None)
        .err()
        .map(|error| error.to_string());
    ensure!(
        error.as_ref().is_some_and(|error| error.contains("root")),
        "{error:?}"
    );
    let next = within.post_block_update(Timestamp::from_secs(2), Duration::from_secs(60));
    ensure!(next.try_apply(&spending, None).is_ok());
    Ok(())
}

#[test]
fn an_old_root_is_refused() -> Result<()> {
    let received = coin(2, 10);
    let deposit = |nonce, state: &State<Db>, second| {
        let actions = [receive(coin(nonce, 5), B)];
        block(state, &build(&[(B, &actions)], state)?, second)
    };
    let start = build(&[(A, &[receive(received, A)])], &State::new())?;
    let first = block(&State::new(), &start, 1)?;
    let spending = build(&[(A, &[spend(received)])], &first)?;
    let recent = deposit(20, &first, 30)?;
    ensure!(recent.try_apply(&spending, None).is_ok());

    let later = deposit(21, &recent, 100)?;
    refused(
        later.try_apply(&spending, None),
        "use of unknown coin tree root",
    );
    let rebuilt = build(&[(A, &[spend(received)])], &later)?;
    ensure!(later.try_apply(&rebuilt, None).is_ok());
    Ok(())
}

#[test]
fn an_unreceived_coin_and_a_coin_of_another_contract_have_no_input() -> Result<()> {
    let deposit = build(&[(A, &[receive(coin(2, 10), A)])], &State::new())?;
    let state = block(&State::new(), &deposit, 1)?;
    for (address, unknown) in [(A, coin(9, 10)), (A, coin(2, 11)), (B, coin(2, 10))] {
        let error = build(&[(address, &[spend(unknown)])], &state)
            .err()
            .unwrap();
        ensure!(
            error
                .to_string()
                .contains("not in the coin commitment tree"),
            "{error}"
        );
    }
    Ok(())
}

#[test]
fn one_output_joins_the_sender_and_the_receiver() -> Result<()> {
    let state = State::new();
    let offer = build(
        &[(A, &[receive(coin(2, 10), A), receive(coin(2, 10), A)])],
        &state,
    )?;
    ensure!(counts(&offer) == (0, 1, 0), "change was created twice");
    let sent = [receive(coin(5, 3), B)];
    let offer = build(&[(A, &sent), (B, &sent)], &state)?;
    ensure!(
        counts(&offer) == (0, 1, 0),
        "a payment to a called contract was created twice"
    );
    let offer = build(
        &[(A, &[receive(coin(2, 10), A), receive(coin(3, 10), A)])],
        &state,
    )?;
    ensure!(counts(&offer) == (0, 2, 0));
    Ok(())
}

#[test]
fn a_paid_user_needs_an_encryption_key() {
    let mut rng = StdRng::seed_from_u64(7);
    let actions = [pay(coin(4, 4))];
    let error = shielded_offers::<StdRng>(
        &one_part(&[(A, &actions)]),
        &State::new(),
        WalletCoins::default(),
        &mut rng,
    )
    .err()
    .unwrap();
    assert!(error.to_string().contains("encryption key"), "{error}");
}

#[test]
fn wallet_coins_join_the_offer_and_no_coins_give_none() -> Result<()> {
    let payer = build(&[(A, &[pay(coin(6, 10))])], &State::new())?;
    let wallet = WalletCoins {
        outputs: payer.outputs.iter_deref().cloned().collect(),
        ..WalletCoins::default()
    };
    let received = [receive(coin(2, 10), A)];
    let joined = offers(&one_part(&[(A, &received)]), &State::new(), wallet)?;
    ensure!(both(&joined)? == (Some((0, 2, 0)), None));
    let none = offers(
        &one_part(&[(A, &[])]),
        &State::new(),
        WalletCoins::default(),
    )?;
    ensure!(both(&none)? == (None, None));
    Ok(())
}

fn deposits(coins: &[(Info, ContractAddress)]) -> Result<State<Db>> {
    let mut received = Vec::new();
    for (coin, address) in coins {
        received.push(receive(*coin, *address));
    }
    block(&State::new(), &build(&[(A, &received)], &State::new())?, 1)
}

#[test]
fn each_part_of_a_call_has_its_own_offer() -> Result<()> {
    let state = deposits(&[(coin(1, 10), A)])?;
    let before = [receive(coin(2, 7), A), spend(coin(2, 7)), pay(coin(3, 7))];
    let after = [spend(coin(1, 10)), pay(coin(4, 4)), receive(coin(5, 6), A)];
    let call = Divided::new(A, &before, &after);
    let offers = call.offers(&state, WalletCoins::default())?;
    ensure!(both(&offers)? == (Some((0, 1, 1)), Some((1, 2, 0))));
    let call = Divided::new(A, &[], &before);
    let offers = call.offers(&state, WalletCoins::default())?;
    ensure!(both(&offers)? == (None, Some((0, 1, 1))));
    Ok(())
}

#[test]
fn a_coin_does_not_cross_the_checkpoint() -> Result<()> {
    let crossing = Divided::new(A, &[receive(coin(2, 7), A)], &[spend(coin(2, 7))]);
    let error = message(crossing.offers(&State::new(), WalletCoins::default()));
    ensure!(error.contains("cannot be spent after it"), "{error}");

    let sender = Divided::new(A, &[receive(coin(2, 7), B)], &[]);
    let receiver = Divided::new(B, &[], &[receive(coin(2, 7), B)]);
    for calls in [[&sender, &receiver], [&receiver, &sender]] {
        let calls = calls.map(Divided::coins);
        let error = message(offers(&calls, &State::new(), WalletCoins::default()));
        ensure!(error.contains("paid before a checkpoint"), "{error}");
    }
    Ok(())
}

#[test]
fn wallet_coins_go_to_the_part_that_needs_their_color() -> Result<()> {
    let state = deposits(&[
        (coin(1, 10), B),
        (coin(2, 5), B),
        (coin(3, 3), B),
        (coin(4, 10), A),
    ])?;
    let wallet = |inputs: &[Info], outputs: &[Info]| -> Result<WalletCoins> {
        let mut coins = WalletCoins::default();
        for input in inputs {
            coins.inputs.push(wallet_input(&state, *input)?);
        }
        for output in outputs {
            let change = build(&[(A, &[pay(*output)])], &State::new())?;
            coins.outputs.extend(change.outputs.iter_deref().cloned());
        }
        Ok(coins)
    };
    let received = |nonce, value| [receive(coin(nonce, value), A)];

    let after = Divided::new(A, &[], &received(20, 8));
    let offers = after.offers(&state, wallet(&[coin(1, 10)], &[coin(30, 2)])?)?;
    ensure!(both(&offers)? == (None, Some((1, 2, 0))));

    let before = Divided::new(A, &received(20, 8), &[]);
    let offers = before.offers(&state, wallet(&[coin(1, 10)], &[coin(30, 2)])?)?;
    ensure!(both(&offers)? == (Some((1, 2, 0)), None));

    let spends = [
        spend(coin(4, 10)),
        pay(coin(31, 4)),
        receive(coin(32, 6), A),
    ];
    let spends_own = Divided::new(A, &spends, &received(20, 8));
    let offers = spends_own.offers(&state, wallet(&[coin(1, 10)], &[coin(30, 2)])?)?;
    ensure!(both(&offers)? == (Some((1, 2, 0)), Some((1, 2, 0))));

    let halves = Divided::new(A, &received(20, 8), &received(21, 6));
    let paid = [coin(1, 10), coin(2, 5), coin(3, 3)];
    let offers = halves.offers(&state, wallet(&paid, &[coin(30, 4)])?)?;
    ensure!(both(&offers)? == (Some((2, 1, 0)), Some((1, 2, 0))));

    let guaranteed = offers.guaranteed.as_ref().unwrap();
    let fallible = offers.fallible.as_ref().unwrap();
    for (part, inputs) in [(guaranteed, &paid[1..]), (fallible, &paid[..1])] {
        for input in inputs {
            let expected = input.nullifier(&SenderEvidence::Contract(B));
            assert!(
                part.inputs
                    .iter_deref()
                    .any(|coin| coin.nullifier == expected)
            );
        }
    }
    let change = coin(30, 4).commitment(&Recipient::User(USER));
    assert!(
        fallible
            .outputs
            .iter_deref()
            .any(|output| output.coin_com == change)
    );

    let error = message(halves.offers(&state, wallet(&paid, &[coin(30, 3)])?));
    ensure!(error.contains("do not divide"), "{error}");

    let uneven = Divided::new(A, &received(20, 7), &received(21, 7));
    let error = message(uneven.offers(&state, wallet(&paid, &[coin(30, 4)])?));
    ensure!(error.contains("do not divide"), "{error}");

    let change: Vec<_> = (30..47).map(|nonce| coin(nonce, 1)).collect();
    let error = message(halves.offers(&state, wallet(&[], &change)?));
    ensure!(error.contains("at most 16 coins"), "{error}");
    let error = message(halves.offers(&state, wallet(&[], &change[..16])?));
    ensure!(error.contains("do not divide"), "{error}");
    Ok(())
}

#[test]
fn a_minted_amount_needs_no_wallet_coin() -> Result<()> {
    let domain = HashOutput([8; 32]);
    let token = |nonce, value| Info {
        type_: A.custom_shielded_token_type(domain),
        ..coin(nonce, value)
    };
    let state = deposits(&[(token(1, 3), B)])?;
    let mut call = Divided::new(A, &[receive(token(2, 3), A)], &[receive(token(3, 5), A)]);
    call.after.shielded_mints = call.after.shielded_mints.insert(domain, 5);
    let wallet = WalletCoins {
        inputs: vec![wallet_input(&state, token(1, 3))?],
        ..WalletCoins::default()
    };
    ensure!(both(&call.offers(&state, wallet)?)? == (Some((1, 1, 0)), Some((0, 1, 0))));
    Ok(())
}

#[test]
fn a_wallet_payment_goes_to_the_part_that_claims_it() -> Result<()> {
    let state = deposits(&[(coin(1, 10), B)])?;
    let payment = build(&[(A, &[pay(coin(6, 10))])], &State::new())?;
    for (before, after, expected) in [
        (vec![pay(coin(6, 10))], vec![], (Some((1, 1, 0)), None)),
        (vec![], vec![pay(coin(6, 10))], (None, Some((1, 1, 0)))),
    ] {
        let mut call = Divided::new(A, &before, &after);
        call.actions.clear();
        let wallet = WalletCoins {
            inputs: vec![wallet_input(&state, coin(1, 10))?],
            outputs: payment.outputs.iter_deref().cloned().collect(),
            ..WalletCoins::default()
        };
        ensure!(both(&call.offers(&state, wallet)?)? == expected);
    }
    Ok(())
}

fn reference(name: &str) -> Json {
    json!({"tag":"reference", "name":name})
}

fn bytes(value: HashOutput) -> Json {
    json!({"kind":"bytes", "values":value.0})
}

const U128: &str = "UIntRange<340282366920938463463374607431768211456>";

fn run(
    received: Info,
    commitment: HashOutput,
    nullifier: HashOutput,
    active: [bool; 2],
) -> Result<Execution> {
    let private = |name: &str, ty: &str| json!({"name":name, "type":ty, "visibility":"private"});
    let coin = json!({
        "nonce":reference("nonce"), "color":reference("color"), "amount":reference("amount")
    });
    let operation = |op: &str, claim: &str| {
        let mut operation = coin.clone();
        operation["op"] = json!(op);
        operation[claim] = reference(claim);
        operation
    };
    let mut plan: Plan = serde_json::from_value(json!({
        "schemaVersion":2,
        "entrypoint":"use",
        "circuit":{"sharedBindings":[],
            "inputs":[
                private("nonce", "Bytes<32>"), private("color", "Bytes<32>"),
                private("amount", U128), private("commitment", "Bytes<32>"),
                private("nullifier", "Bytes<32>"), private("first", "Bool"),
                private("second", "Bool"),
            ],
            "outputs":[]
        },
        "state":[],
        "operations":[
            operation("receiveShielded", "commitment"),
            {"op":"guarded", "guard":reference("first"),
             "operation":operation("spendShieldedInput", "nullifier")},
            {"op":"guarded", "guard":reference("second"),
             "operation":operation("spendShieldedInput", "nullifier")},
        ],
        "reads":[]
    }))?;
    plan.target = Some(profile::NAME.into());
    plan.target_profile = Some(profile::target_json());
    let state: ChargedState<Db> = noctium_runtime::create_state(&plan, &BTreeMap::new())?;
    let inputs = BTreeMap::from([
        ("nonce".to_owned(), bytes(received.nonce.0)),
        ("color".to_owned(), bytes(received.type_.0)),
        ("amount".to_owned(), json!(received.value.to_string())),
        ("commitment".to_owned(), bytes(commitment)),
        ("nullifier".to_owned(), bytes(nullifier)),
        ("first".to_owned(), json!(active[0])),
        ("second".to_owned(), json!(active[1])),
    ]);
    prepare_with_context(
        &plan,
        &inputs,
        QueryContext::new(state, A),
        &INITIAL_PARAMETERS,
    )
}

#[test]
fn a_call_stages_only_the_coins_of_active_operations() -> Result<()> {
    for value in [0, 1, 1 << 64, 1 << 104, u128::MAX] {
        let received = coin(2, value);
        let commitment = received.commitment(&Recipient::Contract(A)).0;
        let nullifier = received.nullifier(&SenderEvidence::Contract(A)).0;
        let all = [receive(received, A), spend(received)];
        for (active, staged) in [
            ([true, false], &all[..]),
            ([false, true], &all[..]),
            ([false, false], &all[..1]),
        ] {
            let execution = run(received, commitment, nullifier, active)?;
            ensure!(execution.shielded_actions() == staged, "{value} {active:?}");
            let effects = &execution.after.effects;
            ensure!(effects.claimed_shielded_receives.size() == 1);
            ensure!(effects.claimed_nullifiers.size() == staged.len() - 1);
        }
        let twice = run(received, commitment, nullifier, [true, true]);
        refused(
            twice,
            "native state transcript rejected (spent nullifier or state mismatch)",
        );
        let other = coin(3, value);
        let wrong = other.commitment(&Recipient::Contract(A)).0;
        refused(
            run(received, wrong, nullifier, [true, false]),
            "shielded output commitment mismatch",
        );
        let wrong = other.nullifier(&SenderEvidence::Contract(A)).0;
        refused(
            run(received, commitment, wrong, [true, false]),
            "shielded input nullifier mismatch",
        );
    }
    Ok(())
}
