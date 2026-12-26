// A second development wallet that competes with the owner on one migrating contract.
use crate::funding::{CONTRACT_SEGMENT, SealedTransaction, one_intent};
use base_crypto::time::Timestamp;
use ledger::{
    dust::DustActions,
    structure::{Intent, Signature, Transaction},
};
use rand::Rng;
use storage::arena::Sp;

/// How long the owner's losing calls stay valid.
const SHORT_TTL: u64 = 120;

struct Rivals {
    owner: LayoutHost,
    stranger: FundedLedgerTest,
    migration: LayoutMigration,
}

/// Put the signed update of a public transaction into another caller's own intent.
fn copied_update(owned: &BoundTransaction, ttl: u64) -> anyhow::Result<ProvedNativeIntent> {
    let Transaction::Standard(sealed) = native_decode::<SealedTransaction>(owned.bytes())? else {
        anyhow::bail!("nonstandard transaction");
    };
    let intent = sealed.intents.get(&CONTRACT_SEGMENT).context("contract intent")?;
    Ok(Intent {
        guaranteed_unshielded_offer: None,
        fallible_unshielded_offer: None,
        actions: intent.actions.clone(),
        dust_actions: None,
        ttl: Timestamp::from_secs(ttl),
        binding_commitment: StdRng::from_entropy().r#gen(),
    })
}

/// Where a finalized transaction landed and what the node reported about it.
fn landing(node: &Node, after: u64, transaction_id: &str) -> anyhow::Result<Option<Json>> {
    for height in after + 1..=node.sync()?.height {
        let ScannedBlock {
            hash,
            block,
            events,
        } = node.scan_blocks(&[height])?.remove(0)?;
        let extrinsics = block["block"]["extrinsics"].as_array().context("extrinsics")?;
        for (index, encoded) in extrinsics.iter().enumerate() {
            let (_, native) = node.transactions(std::slice::from_ref(encoded), None, false)?;
            let [ReplayTransaction::Native(native)] = native.as_slice() else {
                continue;
            };
            let native: SealedTransaction = native_decode(native)?;
            if hex::encode(native.transaction_hash().0.0) != transaction_id {
                continue;
            }
            use blake2::Digest;
            let raw = hex_bytes(encoded)?;
            let digest = blake2::Blake2b::<blake2::digest::consts::U32>::digest(&raw);
            let mut names = Vec::new();
            for event in midnight_events(&node.metadata.events(&hex_bytes(&events)?)?, index)? {
                names.push(variant(event)?.0.to_owned());
            }
            return Ok(Some(json!({
                "height": height.to_string(),
                "blockHash": hash,
                "extrinsicIndex": index,
                "extrinsicHash": hex::encode(digest),
                "transactionId": transaction_id,
                "events": names,
            })));
        }
    }
    Ok(None)
}

impl Rivals {
    async fn connect() -> anyhow::Result<(Self, SigningKey)> {
        let journal = PathBuf::from(env::var("NOCTIUM_STAGED_UPGRADE_JOURNAL")?);
        let owner = LayoutHost::connect(journal, None).await?;
        let cache = ProofCache::new(
            env::var("NOCTIUM_STAGED_UPGRADE_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let endpoint = env::var("NOCTIUM_STAGED_UPGRADE_NODE")?;
        let stranger = FundedLedgerTest::connect_wallet(&endpoint, &cache, 2).await?;
        let key = SigningKey::sample(&mut StdRng::from_entropy());
        let migration = layout_versions(key.verifying_key(), owner.ttl)?;
        Ok((Self { owner, stranger, migration }, key))
    }

    fn node(&self) -> &Node {
        &self.owner.funded.node
    }

    fn height(&self) -> anyhow::Result<u64> {
        Ok(self.node().sync()?.height)
    }

    fn now(&self) -> anyhow::Result<u64> {
        Ok(self.node().sync()?.block.tblock.to_secs())
    }

    fn expire(&self, ttl: u64) -> anyhow::Result<()> {
        while self.now()? <= ttl {
            std::thread::sleep(Duration::from_secs(3));
        }
        Ok(())
    }

    fn landed(&self, after: u64, transaction_id: &str) -> anyhow::Result<Json> {
        let deadline = Instant::now() + Duration::from_secs(90);
        loop {
            if let Some(found) = landing(self.node(), after, transaction_id)? {
                return Ok(found);
            }
            ensure!(Instant::now() < deadline, "{transaction_id} did not finalize");
            std::thread::sleep(Duration::from_secs(1));
        }
    }

    /// Journal and broadcast the owner's transaction without waiting for its inclusion.
    async fn start(&self, bound: &BoundTransaction, operation: &str) -> anyhow::Result<String> {
        let id = artifacts::digest(format!("rival:{}", bound.transaction_id()).as_bytes());
        let mut runtime = host::Runtime::new(
            maintenance_context(&id),
            &BTreeMap::new(),
            bound.contract_address().into(),
            operation.into(),
        )?;
        runtime.execution_finished(true)?;
        let store = open_maintenance_journal(&self.owner.journal)?;
        let mut attempt = SubmissionAttempt::new(bound.clone(), &id, &mut runtime)?;
        let sent = attempt.submit_once(&mut runtime, self.node(), &store).await?;
        ensure!(sent == Submission::Broadcast, "{operation} was not broadcast");
        Ok(id)
    }

    async fn stranger_sends(&self, bound: &BoundTransaction) -> anyhow::Result<()> {
        let sent = self.stranger.node.submit(bound).await;
        let sent = sent.map_err(|_| anyhow::anyhow!("the stranger's node failed"))?;
        ensure!(sent == Submission::Broadcast, "the stranger's transaction was not broadcast");
        Ok(())
    }

    /// Observe the contract after an attempt and require its outcome and the resulting contract.
    async fn observed(
        &self,
        id: &str,
        outcome: AttemptOutcome,
        stage: LayoutStage,
        cells: [&str; 2],
    ) -> anyhow::Result<CurrentStateContext> {
        let (current, found) = self.owner.observe(&self.migration, id).await?;
        ensure!(found == outcome, "unexpected outcome {found:?}");
        at(&self.migration, &current, stage, cells)?;
        Ok(current)
    }

    /// Merge the owner's sealed transaction with a funded one of the stranger. The owner's
    /// intents stay intact, and the transaction bytes and hash change.
    async fn merged(
        &self,
        owned: &BoundTransaction,
        ttl: u64,
    ) -> anyhow::Result<SealedTransaction> {
        const SEGMENT: u16 = 3;
        let owned: SealedTransaction = native_decode(owned.bytes())?;
        let node = &self.stranger.node;
        let snapshot = node.sync()?;
        let parameters = &snapshot.state.parameters;
        let now = snapshot.block.tblock;
        let amount = 4 * owned.fees_with_margin(parameters, 3)?;
        let wallet = node.cache.borrow().as_ref().context("stranger wallet")?.dust.clone();
        let secret = node.dust_secret.borrow().clone().context("stranger key")?;
        let output = wallet.utxos().next().context("stranger dust")?;
        let (_, spend) = wallet.spend(&secret, &output, amount, now)?;
        let mut rng = StdRng::from_entropy();
        let mut fee = Intent::<Signature, _, _, Db>::empty(&mut rng, Timestamp::from_secs(ttl));
        fee.dust_actions = Some(Sp::new(DustActions {
            spends: vec![spend].into(),
            registrations: vec![].into(),
            ctime: now,
        }));
        let prover = zswap::prove::zkir_v4::ZkirV4ProvingProvider {
            rng: StdRng::from_entropy(),
            resolver: &self.stranger.dust,
            params: &self.stranger.dust_parameters,
        };
        let cost = &parameters.cost_model.runtime_cost_model;
        let (_, fee) = fee.prove(SEGMENT, prover, cost).await?;
        Ok(owned.merge(&one_intent(&snapshot.chain.network_id, SEGMENT, fee).seal(rng))?)
    }

    /// The stranger copies the owner's signed update and lands it first.
    async fn race_upgrade(
        &self,
        stored: &CurrentStateContext,
        key: &SigningKey,
    ) -> anyhow::Result<(CurrentStateContext, CurrentStateContext, Json)> {
        let ttl = self.owner.ttl;
        let parameters = self.owner.funded.node.sync()?.state.parameters.clone();
        let proposal =
            self.migration.propose_upgrade(stored, ttl, &parameters, &mut StdRng::from_entropy())?;
        let signed = owner_signed(&self.migration, &proposal, key)?;
        let own = prepare_staged_transaction(&self.owner.funded, &signed).await?;
        let copy =
            prepare_staged_transaction(&self.stranger, &copied_update(&own, ttl)?).await?;
        let after = self.height()?;
        self.stranger_sends(&copy).await?;
        let id = self.start(&own, MAINTENANCE_ENTRYPOINT).await?;
        let stranger = self.landed(after, copy.transaction_id())?;
        let owner = self.landed(after, own.transaction_id())?;
        let observed =
            || self.observed(&id, AttemptOutcome::Included, LayoutStage::Upgraded, ["44", "1"]);
        let report = json!({
            "stranger": stranger,
            "owner": owner,
            "outcome": "Included",
        });
        Ok((observed().await?, observed().await?, report))
    }

    /// Both callers prove `migrate` against the same state. The stranger's call lands first.
    async fn race_migration(
        &self,
        [mine, theirs]: [CurrentStateContext; 2],
    ) -> anyhow::Result<(CurrentStateContext, Json)> {
        let ttl = self.now()? + SHORT_TTL;
        let host = &self.owner;
        let step = self.migration.migration().operation("migrate", &host.k9, ttl)?;
        let (own, _) = host.proved(&self.migration, &step, &mut Some(mine), &[]).await?;
        let (theirs, _) = host.proved(&self.migration, &step, &mut Some(theirs), &[]).await?;
        let own = prepare_staged_transaction(&host.funded, own.native()).await?;
        let theirs = prepare_staged_transaction(&self.stranger, theirs.native()).await?;
        let after = self.height()?;
        self.stranger_sends(&theirs).await?;
        let id = self.start(&own, "migrate").await?;
        let stranger = self.landed(after, theirs.transaction_id())?;
        let refused = host.observe(&self.migration, &id).await.err().context("early token")?;
        ensure!(
            matches!(refused.downcast_ref(), Some(ProofError::UnresolvedAttempt)),
            "unexpected refusal {refused:?}"
        );
        self.expire(ttl)?;
        let current = self
            .observed(&id, AttemptOutcome::Absent, LayoutStage::Migrated, ["300", "512"])
            .await?;
        ensure!(
            landing(self.node(), after, own.transaction_id())?.is_none(),
            "the owner's migration landed"
        );
        let report = json!({
            "stranger": stranger,
            "ownerTransactionId": own.transaction_id(),
            "beforeExpiry": "UnresolvedAttempt",
            "outcome": "Absent",
        });
        Ok((current, report))
    }

    /// The owner's call lands only inside a transaction that the stranger merged and sent.
    async fn merge_increase(
        &self,
        current: CurrentStateContext,
    ) -> anyhow::Result<(CurrentStateContext, Json)> {
        let ttl = self.now()? + SHORT_TTL;
        let host = &self.owner;
        let target = self.migration.next().operation("increase", &host.k9, ttl)?;
        let amount = &[("amount", "50")];
        let (own, _) = host.proved(&self.migration, &target, &mut Some(current), amount).await?;
        let own = prepare_staged_transaction(&host.funded, own.native()).await?;
        let merged = self.merged(&own, ttl).await?;
        let after = self.height()?;
        let node = &self.stranger.node;
        let mut bytes = Vec::new();
        serialize::tagged_serialize(&merged, &mut bytes)?;
        let extrinsic = format!("0x{}", hex::encode(node.metadata.extrinsic(&bytes)?));
        node.rpc.call("author_submitExtrinsic", json!([extrinsic]))?;
        let id = self.start(&own, "increase").await?;
        let landed = self.landed(after, &hex::encode(merged.transaction_hash().0.0))?;
        let observed =
            || self.observed(&id, AttemptOutcome::Included, LayoutStage::Migrated, ["350", "512"]);
        observed().await?;
        // The ledger forgets the intent now. The transaction history still shows it.
        self.expire(ttl)?;
        let current = observed().await?;
        ensure!(
            landing(self.node(), after, own.transaction_id())?.is_none(),
            "the owner's own transaction landed"
        );
        let report = json!({
            "merged": landed,
            "ownerTransactionId": own.transaction_id(),
            "ownerIntentId": own.intent_id(),
            "outcome": "Included",
            "outcomeAfterExpiry": "Included",
        });
        Ok((current, report))
    }
}

#[test]
#[ignore = "requires pinned K9 bundles and a fresh disposable development node"]
fn an_owner_finishes_a_migration_that_a_stranger_races() -> anyhow::Result<()> {
    block_on(async {
        let (rivals, key) = Rivals::connect().await?;
        let (host, migration) = (&rivals.owner, &rivals.migration);
        let (initial, _) =
            deploy_with_journal(&host.funded, migration.prior(), "store", &host.journal).await?;
        let values: &[(&str, &str)] = &[("newLow", "44"), ("newHigh", "1")];
        let (stored, _, _) =
            host.call(migration, migration.prior(), ("store", values), initial).await?;
        let (mine, theirs, upgrade) = rivals.race_upgrade(&stored, &key).await?;
        let (migrated, step) = rivals.race_migration([mine, theirs]).await?;
        let (raised, increase) = rivals.merge_increase(migrated).await?;
        let proposal = migration.propose_retirement(&raised, host.ttl)?;
        let retirement = owner_signed(migration, &proposal, &key)?;
        let (retired, receipt) =
            host.settle(migration, MAINTENANCE_ENTRYPOINT, &retirement).await?;
        at(migration, &retired, LayoutStage::Retired, ["350", "512"])?;
        let report = json!({
            "upgrade": upgrade,
            "migration": step,
            "increase": increase,
            "retirement": public_receipt(&receipt),
        });
        let file = std::fs::File::create_new(env::var("NOCTIUM_STAGED_UPGRADE_REPORT")?)?;
        Ok(serde_json::to_writer(file, &report)?)
    })
}
