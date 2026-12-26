use super::*;
use coin_structure::transfer::SenderEvidence;

const RECEIVE: &str = "claimReceive";
const SPEND: &str = "claimSpend";
const NULLIFIER: &str = "claimNullifier";
const RAW_ENTRIES: [&str; 10] = [
    NULLIFIER,
    "claimNullifierTwice",
    RECEIVE,
    "claimReceiveTwice",
    SPEND,
    "claimSpendTwice",
    EACH_KIND,
    "guardedClaimReceive",
    "helperClaimReceive",
    "guardedHelperClaimSpendNullifier",
];
const EACH_KIND: &str = "claimEachKind";
const RAW_KINDS: [&str; 3] = [NULLIFIER, RECEIVE, SPEND];
const CLAIMED_TWICE_IN_ONE_CALL: &str =
    "native state transcript rejected (spent nullifier or state mismatch)";

type Claim = (&'static str, HashOutput);

fn claims_of(effects: &Effects<Db>) -> Vec<Claim> {
    let nullifiers = effects.claimed_nullifiers.iter();
    let receives = effects.claimed_shielded_receives.iter();
    let spends = effects.claimed_shielded_spends.iter();
    let mut claims: Vec<_> = nullifiers.map(|claim| (NULLIFIER, claim.0)).collect();
    claims.extend(receives.map(|claim| (RECEIVE, claim.0)));
    claims.extend(spends.map(|claim| (SPEND, claim.0)));
    claims
}

fn claims_json(claims: &[Claim]) -> Json {
    claims
        .iter()
        .map(|(entry, digest)| json!({"operation":entry, "digest":hex::encode(digest.0)}))
        .collect()
}

fn digest_input(digest: HashOutput) -> Json {
    json!({"digest":bytes(digest)})
}

struct CoinMove {
    claims: Vec<Claim>,
    actions: Vec<ShieldedAction>,
}

impl CoinMove {
    fn without(&self, index: usize) -> Self {
        let mut changed = self.claims.clone();
        changed.remove(index);
        self.claiming(changed)
    }

    fn repeating(&self, index: usize) -> Self {
        let mut changed = self.claims.clone();
        changed.push(changed[index]);
        self.claiming(changed)
    }

    fn naming(&self, index: usize, digest: HashOutput) -> Self {
        let mut changed = self.claims.clone();
        changed[index].1 = digest;
        self.claiming(changed)
    }

    fn claiming(&self, claims: Vec<Claim>) -> Self {
        Self {
            claims,
            actions: self.actions.clone(),
        }
    }
}

impl Fixture<'_> {
    fn raw_call(&self, (entry, digest): Claim) -> Result<Call> {
        let execution = self
            .live
            .prepare(&self.contract, entry, &digest_input(digest))?;
        ensure!(
            claims_of(&execution.after.effects) == [(entry, digest)],
            "{entry}: the call claims something else"
        );
        ensure!(
            execution.fallible.is_none(),
            "{entry}: the call has a second part"
        );
        Call::new(entry, &execution)
    }

    async fn send_claims(&self, coin_move: &CoinMove, wallet: WalletCoins) -> Result<Sent> {
        let claims = coin_move.claims.iter();
        let calls: Vec<_> = claims
            .map(|claim| self.raw_call(*claim))
            .collect::<Result<_>>()?;
        let coins = [CallCoins {
            address: self.contract.address,
            actions: &coin_move.actions,
            guaranteed: None,
            fallible: None,
        }];
        self.live.send(&self.contract, &calls, &coins, wallet).await
    }

    async fn settle_claims(
        &self,
        case: &str,
        coin_move: &CoinMove,
        moved: [usize; 2],
    ) -> Result<()> {
        let live = &self.live;
        let before = live.observe(&self.contract)?;
        let from = live.height()?;
        let sent = self.send_claims(coin_move, self.keys()).await?;
        ensure!(sent.answer["error"].is_null(), "{case}: {}", sent.answer);
        let block = live.included(from, &sent.transaction, &sent.extrinsic)?;
        self.claims_settled(&before, &coin_move.claims, moved)
            .with_context(|| case.to_owned())?;
        println!("{case}: applied");
        live.finalized(&self.contract, &names(&coin_move.claims), &applied(block));
        live.note("case", json!(case))?;
        live.note("claims", claims_json(&coin_move.claims))
    }

    fn claims_settled(
        &self,
        before: &Observed,
        claims: &[Claim],
        [spent, created]: [usize; 2],
    ) -> Result<()> {
        let after = self.live.observe(&self.contract)?;
        let zswap = self.live.funded.node.sync()?.state.zswap;
        ensure!(after.state == before.state, "the contract state changed");
        for (entry, digest) in claims {
            let settled = if *entry == NULLIFIER {
                zswap.nullifiers.contains_key(&Nullifier(*digest))
            } else {
                zswap.coin_coms_set.contains_key(&Commitment(*digest))
            };
            ensure!(
                settled,
                "{entry}: the ledger does not hold the claimed digest"
            );
        }
        ensure!(after.nullifiers == before.nullifiers + spent, "spent coins");
        ensure!(
            after.commitments == before.commitments + created,
            "created coins"
        );
        Ok(())
    }

    async fn refuse_claims(
        &self,
        case: &str,
        refusal: Refusal,
        coin_move: &CoinMove,
        wallet: WalletCoins,
    ) -> Result<()> {
        let seen = self.live.seen(&self.contract)?;
        let sent = self.send_claims(coin_move, wallet).await;
        let sent = sent.with_context(|| case.to_owned())?;
        let entries = names(&coin_move.claims);
        self.live
            .unchanged(&self.contract, &entries, (case, refusal), seen, &sent)?;
        let mut record = self.live.record.borrow_mut();
        let last = record.refusals.last_mut().context("no refused call")?;
        last["name"] = json!(case);
        last["claims"] = claims_json(&coin_move.claims);
        last["refusedBy"] = json!("node");
        Ok(())
    }

    fn host_refuses_twice(&self, (entry, digest): Claim) -> Result<()> {
        let twice = format!("{entry}Twice");
        let inputs = digest_input(digest);
        let before = self.live.observe(&self.contract)?;
        self.raw_call((entry, digest))
            .with_context(|| format!("{entry}: the claim made once"))?;
        let each_kind = self
            .live
            .prepare(&self.contract, EACH_KIND, &inputs)
            .with_context(|| format!("{EACH_KIND}: one claim of each kind"))?;
        ensure!(
            claims_of(&each_kind.after.effects) == RAW_KINDS.map(|kind| (kind, digest)),
            "{EACH_KIND}: the call claims something else"
        );
        let result = self.live.prepare(&self.contract, &twice, &inputs);
        let refused = result.err().with_context(|| format!("{twice}: accepted"))?;
        let reason = format!("{refused:#}");
        ensure!(reason == CLAIMED_TWICE_IN_ONE_CALL, "{twice}: {reason}");
        ensure!(
            self.live.observe(&self.contract)? == before,
            "{twice}: the contract or the coins changed"
        );
        println!("{twice}: refused by the host");
        self.live.record.borrow_mut().refusals.push(json!({
            "name":format!("one call that makes {entry} twice"),
            "contract":self.contract.name, "operation":twice,
            "claims":claims_json(&[(entry, digest); 2]),
            "contractStateAndCoins":"unchanged", "refusedBy":"host", "hostReason":reason,
            "acceptedByHostWithSameDigestAndState":[entry, EACH_KIND],
        }));
        Ok(())
    }

    fn nullifier(&self, coin: &Info) -> HashOutput {
        coin.nullifier(&SenderEvidence::Contract(self.contract.address))
            .0
    }
}

fn names(claims: &[Claim]) -> String {
    let names: Vec<_> = claims.iter().map(|(entry, _)| *entry).collect();
    names.join(", ")
}

struct Payment<'a> {
    entry: &'static str,
    coin: Info,
    recipient: Recipient,
    keys: Option<&'a SecretKeys>,
}

impl Payment<'_> {
    fn output(&self) -> Result<Output<ProofPreimage, Db>> {
        let segment = Some(GUARANTEED_SEGMENT);
        Ok(match (&self.recipient, self.keys) {
            (Recipient::Contract(address), _) => {
                Output::new_contract_owned(&mut rng(), &self.coin, segment, *address)?
            }
            (Recipient::User(user), keys) => {
                let key = keys.map(SecretKeys::enc_public_key);
                Output::new(&mut rng(), &self.coin, segment, user, key)?
            }
        })
    }

    fn claim(&self) -> Claim {
        (self.entry, self.coin.commitment(&self.recipient).0)
    }

    fn offer(&self, test: &Fixture<'_>, wallet: &Wallet) -> Result<(WalletCoins, Wallet)> {
        let (mut coins, rest) = wallet.pay(&test.live, self.coin.value)?;
        coins.outputs.push(self.output()?);
        Ok((coins, rest))
    }

    async fn settle(&self, test: &Fixture<'_>, case: &str, wallet: &Wallet) -> Result<Wallet> {
        let live = &test.live;
        let (coins, rest) = self.offer(test, wallet)?;
        let (entry, digest) = self.claim();
        let before = live.observe(&test.contract)?;
        live.accept(&test.contract, entry, &digest_input(digest), coins)
            .await?;
        test.claims_settled(&before, &[(entry, digest)], [1, 2])
            .with_context(|| case.to_owned())?;
        live.note("case", json!(case))?;
        live.note("claims", claims_json(&[(entry, digest)]))?;
        Ok(rest)
    }

    async fn refusals(
        &self,
        test: &Fixture<'_>,
        name: &str,
        wallet: &Wallet,
        other: &Payment<'_>,
        [missing, repeated]: [Refusal; 2],
    ) -> Result<()> {
        let honest = CoinMove {
            claims: vec![self.claim()],
            actions: vec![],
        };
        let (coins, _) = other.offer(test, wallet)?;
        let case = format!("{name} while the wallet makes another payment");
        test.refuse_claims(&case, missing, &honest, coins).await?;
        let (coins, _) = wallet.pay(&test.live, 0)?;
        let case = format!("{name} that the offer does not have");
        test.refuse_claims(&case, missing, &honest, coins).await?;
        let (coins, _) = self.offer(test, wallet)?;
        let case = format!("{name} that two calls claim");
        test.refuse_claims(&case, repeated, &honest.repeating(0), coins)
            .await?;
        test.host_refuses_twice(self.claim())
    }
}

fn received(test: &Fixture<'_>, coin: Info) -> Payment<'static> {
    Payment {
        entry: RECEIVE,
        coin,
        recipient: test.own(),
        keys: None,
    }
}

fn divided(test: &Fixture<'_>, coin: &Info) -> CoinMove {
    let user = Recipient::User(test.payee());
    let (paid, rest) = (sent(coin, PAID), change(coin));
    let kept = rest.commitment(&test.own()).0;
    CoinMove {
        claims: vec![
            (NULLIFIER, test.nullifier(coin)),
            (SPEND, paid.commitment(&user).0),
            (SPEND, kept),
            (RECEIVE, kept),
        ],
        actions: vec![spend(*coin), output(paid, user), output(rest, test.own())],
    }
}

fn merged(a: &Info, b: &Info) -> Info {
    sent(a, a.value + b.value)
}

fn merge(test: &Fixture<'_>, a: &Info, b: &Info) -> CoinMove {
    let whole = merged(a, b);
    let kept = whole.commitment(&test.own()).0;
    CoinMove {
        claims: vec![
            (NULLIFIER, test.nullifier(a)),
            (NULLIFIER, test.nullifier(b)),
            (SPEND, kept),
            (RECEIVE, kept),
        ],
        actions: vec![spend(*a), spend(*b), output(whole, test.own())],
    }
}

async fn partial_spend(test: &Fixture<'_>, [a, b]: [&Info; 2]) -> Result<()> {
    let first = divided(test, a);
    test.settle_claims(
        "a partial spend with its payment and its change",
        &first,
        [1, 2],
    )
    .await?;
    let next = divided(test, b);
    let other = HashOutput([0x77; 32]);
    for (case, refusal, changed) in [
        (
            "a partial spend whose payment two calls claim",
            Refusal::PaymentClaimedTwice,
            next.repeating(1),
        ),
        (
            "a partial spend that claims another payment",
            Refusal::PaymentNotInOffer,
            next.naming(1, other),
        ),
        (
            "a partial spend that claims another change",
            Refusal::PaymentNotInOffer,
            next.naming(2, other),
        ),
        (
            "a partial spend without the receive claim for its change",
            Refusal::PaymentWithoutReceiver,
            next.without(3),
        ),
        (
            "a partial spend without its nullifier claim",
            Refusal::SpentCoinsDiffer,
            next.without(0),
        ),
        (
            "a partial spend whose nullifier two calls claim",
            Refusal::SpentCoinsDiffer,
            next.repeating(0),
        ),
        (
            "a second spend of a spent coin",
            Refusal::CoinSpentBefore,
            first,
        ),
    ] {
        test.refuse_claims(case, refusal, &changed, test.keys())
            .await?;
    }
    Ok(())
}

async fn merges(test: &Fixture<'_>, [a, b, c]: [&Info; 3]) -> Result<()> {
    let first = merge(test, a, b);
    test.settle_claims("a merge with two nullifiers", &first, [2, 1])
        .await?;
    let next = merge(test, &merged(a, b), c);
    let other = HashOutput([0x77; 32]);
    for (case, refusal, changed) in [
        (
            "a merge that claims one nullifier of two",
            Refusal::SpentCoinsDiffer,
            next.without(1),
        ),
        (
            "a merge that claims another nullifier",
            Refusal::SpentCoinsDiffer,
            next.naming(1, other),
        ),
        (
            "a second merge of spent coins",
            Refusal::CoinSpentBefore,
            first,
        ),
    ] {
        test.refuse_claims(case, refusal, &changed, test.keys())
            .await?;
    }
    test.host_refuses_twice((NULLIFIER, test.nullifier(c)))?;
    let case = "a merge of the coins that the refused calls named";
    test.settle_claims(case, &next, [2, 1]).await
}

async fn raw_coins(test: &Fixture<'_>, first: Info) -> Result<()> {
    let coin = |nonce: u8| Info {
        type_: first.type_,
        ..test.coin(nonce, VALUE)
    };
    let [a, b, c, late, other] = [2, 3, 4, 5, 6].map(coin);
    let mut wallet = Wallet {
        keys: test.user.clone(),
        coin: first,
    };
    for coin in [a, b, c] {
        let case = "a coin that the contract receives";
        wallet = received(test, coin).settle(test, case, &wallet).await?;
    }
    let (late, other) = (received(test, late), received(test, other));
    let refusals = [Refusal::PaymentWithoutReceiver; 2];
    late.refusals(test, "a receive", &wallet, &other, refusals)
        .await?;
    partial_spend(test, [&a, &b]).await?;
    merges(test, [&change(&a), &b, &c]).await?;

    let [payee, stranger] = [(); 2].map(|()| SecretKeys::from_rng_seed(&mut rng()));
    let payment = |nonce, keys| paid_to(coin(nonce), keys);
    let case = "a payment to somebody else that the call only demands";
    wallet = payment(7, &payee).settle(test, case, &wallet).await?;
    let refusals = [Refusal::PaymentNotInOffer, Refusal::PaymentClaimedTwice];
    let (next, other) = (payment(8, &payee), payment(8, &stranger));
    next.refusals(test, "a demanded payment", &wallet, &other, refusals)
        .await
}

fn paid_to(coin: Info, keys: &SecretKeys) -> Payment<'_> {
    Payment {
        entry: SPEND,
        coin,
        recipient: Recipient::User(keys.coin_public_key()),
        keys: Some(keys),
    }
}

#[test]
#[ignore = "requires raw claim bundles and an isolated funded development node"]
fn a_node_settles_raw_claims_only_with_their_coins() -> Result<()> {
    block_on(async {
        let setting = |name: &str| {
            let name = format!("NOCTIUM_RAW_CLAIMS_{name}");
            env::var(&name).with_context(|| format!("missing {name}"))
        };
        let bundles = setting("BUNDLES")?;
        let bundles = Path::new(&bundles);
        let manifests: BTreeMap<String, String> = serde_json::from_str(&setting("MANIFESTS")?)?;
        let cache = ProofCache::new(
            setting("PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded = FundedLedgerTest::connect(&setting("NODE")?, &cache).await?;
        let live = Live {
            funded: &funded,
            cache: &cache,
            record: RefCell::default(),
        };
        let empty = br#"{"state":{}}"#;
        let issuer = live
            .deploy("RawClaimCoins", bundles, &manifests, &["mintOut"], empty)
            .await?;
        let raw = live
            .deploy(
                "RawShieldedClaims",
                bundles,
                &manifests,
                &RAW_ENTRIES,
                empty,
            )
            .await?;
        let test = Fixture {
            live,
            contract: issuer,
            user: SecretKeys::from_rng_seed(&mut rng()),
        };
        let first = test.coin(1, 8 * VALUE);
        let mint = with(
            test.recipient(),
            &[
                ("domain", bytes(DOMAIN)),
                ("nonce", bytes(first.nonce.0)),
                ("amount", json!(first.value.to_string())),
            ],
        );
        test.accept("mintOut", &mint).await?;
        let (test, issuer) = test.on(raw);
        raw_coins(&test, first).await?;
        println!("{}", test.live.report(&[&issuer, &test.contract]));
        Ok(())
    })
}
