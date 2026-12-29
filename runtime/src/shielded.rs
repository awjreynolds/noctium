//! Ordered native staging for the independent shielded operations. Kernel claims
//! are sets, so they cannot recover multiplicity or the caller's chosen order.
use crate::amounts::unshielded_amount;
use crate::expression::evaluate::claim_hash_output;
use crate::primitives::CONTRACT_SEGMENT;
use crate::{Db, Environment, Expr, Program, ShieldedClaimKind, evaluate};
use anyhow::{Result, anyhow, bail, ensure};
use base_crypto::fab::AlignedValue;
use base_crypto::hash::HashOutput;
use coin_structure::coin::Commitment;
use coin_structure::coin::{Info as ShieldedCoinInfo, Nonce, PublicKey, ShieldedTokenType};
use coin_structure::contract::ContractAddress;
use coin_structure::transfer::{Recipient, SenderEvidence};
use ledger::structure::GUARANTEED_SEGMENT;
use onchain_runtime::context::Effects;
use onchain_runtime::ops::expect_checked;
use onchain_runtime::ops::{Key, Op};
use onchain_runtime::result_mode::ResultModeVerify;
use onchain_runtime::state::StateValue;
use rand::{CryptoRng, Rng};
use std::collections::BTreeMap;
use storage::Storable;
use storage::arena::Sp;
use transient_crypto::encryption;
use transient_crypto::proofs::ProofPreimage;
use zswap::{Input as OfferInput, Offer, Output as OfferOutput, Transient};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ShieldedAction {
    Input {
        coin: ShieldedCoinInfo,
    },
    Output {
        coin: ShieldedCoinInfo,
        recipient: Recipient,
    },
}

pub(super) fn coin(
    nonce: &Expr,
    color: &Expr,
    amount: &Expr,
    env: &Environment,
) -> Result<ShieldedCoinInfo> {
    Ok(ShieldedCoinInfo {
        nonce: Nonce(claim_hash_output(
            evaluate(nonce, env)?,
            "shielded coin nonce",
        )?),
        type_: ShieldedTokenType(claim_hash_output(
            evaluate(color, env)?,
            "shielded coin color",
        )?),
        value: unshielded_amount(amount, env)?,
    })
}

pub(super) fn stage_output(
    actions: &mut Vec<ShieldedAction>,
    coin: ShieldedCoinInfo,
    recipient: Recipient,
    supplied: HashOutput,
) -> Result<()> {
    let commitment = coin.commitment(&recipient);
    ensure!(
        commitment.0 == supplied,
        "shielded output commitment mismatch"
    );
    actions.push(ShieldedAction::Output { coin, recipient });
    Ok(())
}

pub(super) fn stage_input(
    actions: &mut Vec<ShieldedAction>,
    address: ContractAddress,
    coin: ShieldedCoinInfo,
    supplied: HashOutput,
) -> Result<()> {
    let nullifier = coin.nullifier(&SenderEvidence::Contract(address));
    ensure!(supplied == nullifier.0, "shielded input nullifier mismatch");
    actions.push(ShieldedAction::Input { coin });
    Ok(())
}

/// Transcript fields of each operation of `claim_ops`.
pub(super) const CLAIM_FIELD_COUNTS: [usize; 10] = [1, 4, 6, 3, 1, 1, 1, 2, 1, 1];

/// Operations that add a digest to one set of claims. The array `[null]` holds one item, so
/// indexing it with the membership of the digest fails for a digest that the set already has.
pub(super) fn claim_ops(
    kind: ShieldedClaimKind,
    digest: HashOutput,
) -> [Op<ResultModeVerify, Db>; 10] {
    let slot: u8 = match kind {
        ShieldedClaimKind::Nullifier => 0,
        ShieldedClaimKind::Receive => 1,
        ShieldedClaimKind::Spend => 2,
    };
    [
        Op::Swap { n: 0 },
        Op::Idx {
            cached: true,
            push_path: true,
            path: vec![Key::Value(expect_checked(AlignedValue::from(slot)))].into(),
        },
        Op::Push {
            storage: false,
            value: StateValue::Cell(Sp::new(expect_checked(AlignedValue::from(digest)))),
        },
        Op::Push {
            storage: false,
            value: StateValue::Array(vec![StateValue::Null].into()),
        },
        Op::Dup { n: 2 },
        Op::Dup { n: 2 },
        Op::Member,
        Op::Idx {
            cached: true,
            push_path: false,
            path: vec![Key::Stack].into(),
        },
        Op::Ins { cached: true, n: 2 },
        Op::Swap { n: 0 },
    ]
}

pub(super) fn append_claim(
    program: &mut Program,
    kind: ShieldedClaimKind,
    digest: HashOutput,
) -> Op<ResultModeVerify, Db> {
    let ops = claim_ops(kind, digest);
    program.extend(ops[..9].iter().cloned());
    ops[9].clone()
}

/// What the wallets add to the coins of the calls.
#[derive(Default)]
pub struct WalletCoins {
    /// Coins that pay for what the contracts receive.
    pub inputs: Vec<OfferInput<ProofPreimage, Db>>,
    /// Change of these coins, and payments that a call requires but does not make.
    pub outputs: Vec<OfferOutput<ProofPreimage, Db>>,
    /// Key that encrypts the coins of each user who is paid by a call.
    pub encryption_keys: BTreeMap<PublicKey, encryption::PublicKey>,
}

/// The coins of one call, and the effects of its two parts. The ledger applies the fallible part,
/// after the checkpoint, only if that part succeeds, together with an offer of its own.
pub struct CallCoins<'a> {
    pub address: ContractAddress,
    pub actions: &'a [ShieldedAction],
    pub guaranteed: Option<&'a Effects<Db>>,
    pub fallible: Option<&'a Effects<Db>>,
}

impl CallCoins<'_> {
    fn segment(&self, claims: impl Fn(&Effects<Db>) -> bool) -> u16 {
        if self.fallible.is_some_and(claims) {
            CONTRACT_SEGMENT
        } else {
            GUARANTEED_SEGMENT
        }
    }
}

/// The shielded offers of the two parts of a transaction.
#[derive(Clone)]
pub struct CoinOffers<P: Storable<Db>> {
    pub guaranteed: Option<Offer<P, Db>>,
    pub fallible: Option<Offer<P, Db>>,
}

#[derive(Default)]
struct Part {
    inputs: Vec<OfferInput<ProofPreimage, Db>>,
    outputs: Vec<OfferOutput<ProofPreimage, Db>>,
    transients: Vec<Transient<ProofPreimage, Db>>,
    balances: BTreeMap<ShieldedTokenType, i128>,
}

impl Part {
    fn add(&mut self, color: ShieldedTokenType, amount: i128) -> Result<()> {
        let balance = self.balances.entry(color).or_default();
        *balance = balance
            .checked_add(amount)
            .ok_or_else(|| anyhow!("the coins of one color exceed the supported total"))?;
        Ok(())
    }

    fn offer(self) -> Option<Offer<ProofPreimage, Db>> {
        Offer::new(self.inputs, self.outputs, self.transients)
    }
}

struct CreatedCoin {
    segment: u16,
    coin: ShieldedCoinInfo,
    recipient: Recipient,
}

struct SpentCoin {
    segment: u16,
    address: ContractAddress,
    coin: ShieldedCoinInfo,
}

fn claims_commitment(effects: &Effects<Db>, commitment: &Commitment) -> bool {
    effects.claimed_shielded_receives.member(commitment)
        || effects.claimed_shielded_spends.member(commitment)
}

/// Build the shielded offers of a transaction from what its calls staged, in call order.
///
/// A coin goes into the part of the transaction that claims it, and a coin of the wallet into the
/// part that needs its color. A coin that one call creates and one of the calls spends becomes a
/// transient. Any other spent coin must be in the tree of `zswap`, where its commitment finds it.
pub fn shielded_offers<R: Rng + CryptoRng + ?Sized>(
    calls: &[CallCoins<'_>],
    zswap: &zswap::ledger::State<Db>,
    wallet: WalletCoins,
    rng: &mut R,
) -> Result<CoinOffers<ProofPreimage>> {
    let (mut created, spent) = staged_coins(calls)?;
    let mut parts = BTreeMap::from([
        (GUARANTEED_SEGMENT, Part::default()),
        (CONTRACT_SEGMENT, Part::default()),
    ]);
    for call in calls {
        for (segment, effects) in [
            (GUARANTEED_SEGMENT, call.guaranteed),
            (CONTRACT_SEGMENT, call.fallible),
        ] {
            for mint in effects
                .iter()
                .flat_map(|effects| effects.shielded_mints.iter())
            {
                let color = call.address.custom_shielded_token_type(*mint.0);
                part(&mut parts, segment)?.add(color, i128::from(*mint.1))?;
            }
        }
    }
    for SpentCoin {
        segment,
        address,
        coin,
    } in spent
    {
        let commitment = coin.commitment(&Recipient::Contract(address));
        let part = part(&mut parts, segment)?;
        if let Some(output) = created.remove(&commitment) {
            ensure!(
                output.segment == segment,
                "a coin that a call receives before its checkpoint cannot be spent after it"
            );
            let output = OfferOutput::new_contract_owned(rng, &coin, Some(segment), address)
                .map_err(|error| anyhow!("shielded output: {error}"))?;
            part.transients.push(
                Transient::new_from_contract_owned_output(rng, &coin, Some(segment), output)
                    .map_err(|error| anyhow!("shielded transient: {error}"))?,
            );
        } else {
            let tree = &zswap.coin_coms;
            let input =
                OfferInput::new_contract_owned(rng, &coin, None, Some(segment), address, tree)
                    .map_err(|error| anyhow!("shielded input: {error}"))?;
            part.add(coin.type_, input.delta().value)?;
            part.inputs.push(input);
        }
    }
    for output in created.into_values() {
        let segment = output.segment;
        let output = create_output(output, &wallet.encryption_keys, rng)?;
        let part = part(&mut parts, segment)?;
        part.add(output.delta().token_type, output.delta().value)?;
        part.outputs.push(output);
    }
    place_wallet_coins(calls, wallet, &mut parts)?;
    let mut offer = |segment| parts.remove(&segment).and_then(Part::offer);
    Ok(CoinOffers {
        guaranteed: offer(GUARANTEED_SEGMENT),
        fallible: offer(CONTRACT_SEGMENT),
    })
}

fn part(parts: &mut BTreeMap<u16, Part>, segment: u16) -> Result<&mut Part> {
    parts
        .get_mut(&segment)
        .ok_or_else(|| anyhow!("a call has no part {segment}"))
}

fn staged_coins(
    calls: &[CallCoins<'_>],
) -> Result<(BTreeMap<Commitment, CreatedCoin>, Vec<SpentCoin>)> {
    let mut created: BTreeMap<Commitment, CreatedCoin> = BTreeMap::new();
    let mut spent = Vec::new();
    for call in calls {
        for action in call.actions {
            match action {
                ShieldedAction::Input { coin } => {
                    let nullifier = coin.nullifier(&SenderEvidence::Contract(call.address));
                    spent.push(SpentCoin {
                        segment: call.segment(|part| part.claimed_nullifiers.member(&nullifier)),
                        address: call.address,
                        coin: *coin,
                    });
                }
                ShieldedAction::Output { coin, recipient } => {
                    let commitment = coin.commitment(recipient);
                    let segment = call.segment(|part| claims_commitment(part, &commitment));
                    if let Some(other) = created.get(&commitment) {
                        ensure!(
                            other.segment == segment,
                            "a coin is paid before a checkpoint and received after one"
                        );
                    }
                    created.insert(
                        commitment,
                        CreatedCoin {
                            segment,
                            coin: *coin,
                            recipient: recipient.clone(),
                        },
                    );
                }
            }
        }
    }
    Ok((created, spent))
}

fn create_output<R: Rng + CryptoRng + ?Sized>(
    output: CreatedCoin,
    encryption_keys: &BTreeMap<PublicKey, encryption::PublicKey>,
    rng: &mut R,
) -> Result<OfferOutput<ProofPreimage, Db>> {
    let CreatedCoin {
        segment,
        coin,
        recipient,
    } = output;
    match recipient {
        Recipient::Contract(address) => {
            OfferOutput::new_contract_owned(rng, &coin, Some(segment), address)
        }
        Recipient::User(user) => {
            let key = encryption_keys
                .get(&user)
                .ok_or_else(|| anyhow!("no encryption key for a user who is paid a coin"))?;
            OfferOutput::new(rng, &coin, Some(segment), &user, Some(*key))
        }
    }
    .map_err(|error| anyhow!("shielded output: {error}"))
}

enum WalletCoin {
    Input(OfferInput<ProofPreimage, Db>),
    Output(OfferOutput<ProofPreimage, Db>),
}

fn place_wallet_coins(
    calls: &[CallCoins<'_>],
    wallet: WalletCoins,
    parts: &mut BTreeMap<u16, Part>,
) -> Result<()> {
    let mut by_color: BTreeMap<ShieldedTokenType, Vec<(i128, WalletCoin)>> = BTreeMap::new();
    for input in wallet.inputs {
        let delta = input.delta();
        let coins = by_color.entry(delta.token_type).or_default();
        coins.push((delta.value, WalletCoin::Input(input)));
    }
    for output in wallet.outputs {
        let delta = output.delta();
        let claims = |effects: &Effects<Db>| claims_commitment(effects, &output.coin_com);
        let segment = if calls.iter().any(|call| call.fallible.is_some_and(claims)) {
            Some(CONTRACT_SEGMENT)
        } else if calls.iter().any(|call| call.guaranteed.is_some_and(claims)) {
            Some(GUARANTEED_SEGMENT)
        } else {
            None
        };
        if let Some(segment) = segment {
            let part = part(parts, segment)?;
            part.add(delta.token_type, delta.value)?;
            part.outputs.push(output.retarget_segment(segment));
        } else {
            let coins = by_color.entry(delta.token_type).or_default();
            coins.push((delta.value, WalletCoin::Output(output)));
        }
    }
    for (color, coins) in by_color {
        let amounts: Vec<_> = coins.iter().map(|(amount, _)| *amount).collect();
        let mut balance =
            |segment| part(parts, segment).map(|part| *part.balances.entry(color).or_default());
        let guaranteed = balance(GUARANTEED_SEGMENT)?;
        let segments = wallet_segments(&amounts, guaranteed, balance(CONTRACT_SEGMENT)?)?;
        for ((_, coin), segment) in coins.into_iter().zip(segments) {
            let part = part(parts, segment)?;
            match coin {
                WalletCoin::Input(input) => part.inputs.push(input.retarget_segment(segment)),
                WalletCoin::Output(output) => part.outputs.push(output.retarget_segment(segment)),
            }
        }
    }
    Ok(())
}

const MAX_DIVIDED_COINS: usize = 16;

/// The part for each wallet coin of one color. When both parts need the color, the coins must
/// divide into exact payments for the two.
fn wallet_segments(amounts: &[i128], guaranteed: i128, fallible: i128) -> Result<Vec<u16>> {
    if fallible == 0 {
        return Ok(vec![GUARANTEED_SEGMENT; amounts.len()]);
    }
    if guaranteed == 0 {
        return Ok(vec![CONTRACT_SEGMENT; amounts.len()]);
    }
    ensure!(
        amounts.len() <= MAX_DIVIDED_COINS,
        "both parts of the call need coins of one color. The wallet can then give at most \
         {MAX_DIVIDED_COINS} coins of that color, and it gives {}",
        amounts.len()
    );
    for choice in 0u32..1 << amounts.len() {
        let mut balances = BTreeMap::from([
            (GUARANTEED_SEGMENT, Some(guaranteed)),
            (CONTRACT_SEGMENT, Some(fallible)),
        ]);
        let mut segments = Vec::new();
        for (index, amount) in amounts.iter().enumerate() {
            let segment = if choice >> index & 1 == 1 {
                CONTRACT_SEGMENT
            } else {
                GUARANTEED_SEGMENT
            };
            balances
                .entry(segment)
                .and_modify(|total| *total = total.and_then(|total| total.checked_add(*amount)));
            segments.push(segment);
        }
        if balances.values().all(|total| *total == Some(0)) {
            return Ok(segments);
        }
    }
    bail!(
        "both parts of the call need coins of one color, and the coins of the wallet do not divide \
         into exact payments for the two parts"
    )
}
