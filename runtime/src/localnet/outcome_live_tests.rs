// Live outcomes of a sealed attempt on a disposable development ledger. They read the chain through
// the Rust adapter and the relay report. They drive neither a client step nor a host language.
// scripts/proofs/replay-live-outcomes.py builds the contract, starts the ledger and runs them.
use super::*;
use crate::{
    artifacts::{self, Role},
    browser_transport::{
        TransactionRequest, decode_reply, encode_observation, transaction_request,
    },
    client::Observation,
    funding::{FeePolicy, SealedTransaction, UnsealedTransaction, one_intent},
    proof::{CurrentStateContext, LocalProver, TrustedParameters, WitnessContractTarget},
    zkir::IrSource,
};
use anyhow::{Context, Result, ensure};
use futures::executor::block_on;
use ledger::{
    dust::DustActions,
    structure::{Intent, ProofPreimageMarker, Signature},
};
use rand::{SeedableRng, rngs::StdRng};
use std::{env, future::pending, path::PathBuf, thread::sleep, time::Instant};
use storage::arena::Sp;
use transient_crypto::{commitment::PedersenRandomness, proofs::Zkir};

const LIFETIME: u64 = 1800;
/// The number of blocks that the adapter requests at once in a scan.
const BATCH: u64 = 40;
type Unproved = Intent<Signature, ProofPreimageMarker, PedersenRandomness, Db>;

fn setting(name: &str) -> Result<String> {
    env::var(name).with_context(|| format!("missing {name}"))
}

/// A deployed `StoredValue` contract and its funded caller.
struct Bench {
    owner: FundedLedgerTest,
    target: WitnessContractTarget,
    parameters: TrustedParameters,
    deployment: FinalizedReceipt,
}

impl Bench {
    async fn open() -> Result<Self> {
        let endpoint = live_endpoint()?;
        let parameters = PathBuf::from(setting("NOCTIUM_LIVE_OUTCOMES_PARAMETERS")?);
        let cache = ProofCache::new(parameters, "https://srs.midnight.network/".parse()?)?;
        let owner = FundedLedgerTest::connect_wallet(&endpoint, &cache, 1).await?;
        let root = PathBuf::from(setting("NOCTIUM_LIVE_OUTCOMES_BUNDLE")?);
        let pin = setting("NOCTIUM_LIVE_OUTCOMES_PIN")?;
        let bundle = artifacts::verify(&root, Some(&pin))?;
        let circuit = IrSource::load(bundle.file(Role::Circuit)?)?;
        let parameters = cache.parameters(circuit.k()).await?;
        let target = WitnessContractTarget::from_state_config(
            artifacts::ContractBundleSet::new(vec![bundle])?,
            br#"{"state":{"value":"0"}}"#,
            chain_time(&owner.node)? + LIFETIME,
            &mut StdRng::from_entropy(),
        )?;
        let (_, deployment) = owner.deploy(&target, "store").await?;
        Ok(Self {
            owner,
            target,
            parameters,
            deployment,
        })
    }

    fn deployed(&self) -> Result<CurrentStateContext> {
        let state = &self.deployment.contract_state;
        let binding = self.target.deployment_binding("store")?;
        Ok(binding.admit_committed_state(state, state, &self.deployment.finalized_hash, true)?)
    }

    /// Prove `store(1)` on the deployed state, pay for it and seal it. Send nothing.
    async fn seal(&self, ttl: u64) -> Result<BoundTransaction> {
        let wallet = &self.owner;
        let snapshot = wallet.node.sync()?;
        let inputs = BTreeMap::from([("next".to_owned(), json!("1"))]);
        let proved = self
            .target
            .operation("store", &self.parameters, ttl)?
            .prepare_call_in_block(
                &mut Some(self.deployed()?),
                &self.parameters,
                inputs,
                &snapshot.state.parameters,
                &snapshot.block,
                &mut StdRng::from_entropy(),
            )?
            .prove(
                &LocalProver::new(StdRng::from_entropy()),
                &self.parameters,
                1_048_576,
                pending(),
            )
            .await?;
        let policy = wallet.node.policy.clone();
        let fee = FeePolicy {
            max_dust: policy.max_dust,
            margin_blocks: 3,
            max_spends: 8,
        };
        let funding = DevelopmentFunding::new(
            &wallet.node,
            &wallet.dust,
            &wallet.dust_parameters,
            fee,
            StdRng::from_entropy(),
        );
        let approve = |_: &UnsealedTransaction, _: &NetworkPolicy| true;
        let signer = ExplicitSeal::new(approve, StdRng::from_entropy());
        let native = proved.native();
        Ok(BoundTransaction::prepare(native, policy, &wallet.node, &funding, &signer).await?)
    }

    /// The relay's report for the public request, sent through its wire form and decoded again.
    fn relay(&self, bound: &BoundTransaction) -> Result<ObservationReport> {
        let request = serde_json::to_vec(&transaction_request(bound))?;
        let request: TransactionRequest = serde_json::from_slice(&request)?;
        let reference = request.reference(&self.owner.node.policy)?;
        let report = self.owner.node.report_public_reference(&reference)?;
        let reply = serde_json::to_vec(&encode_observation(&report)?)?;
        decode_reply(&reply, host_time()?)?;
        Ok(report)
    }
}

fn host_time() -> Result<u64> {
    Ok(std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)?
        .as_secs())
}

fn chain_time(node: &Node) -> Result<u64> {
    Ok(node.sync()?.block.tblock.to_secs())
}

fn settled(node: &Node, bound: &BoundTransaction) -> Result<ObservationReport> {
    let deadline = Instant::now() + Duration::from_secs(90);
    loop {
        let report = node.finalized_report(bound)?;
        if !matches!(report, ObservationReport::Pending) {
            return Ok(report);
        }
        ensure!(Instant::now() < deadline, "the attempt is still pending");
        sleep(Duration::from_millis(500));
    }
}

/// Another funded development wallet with its own connection.
async fn second_wallet() -> Result<FundedLedgerTest> {
    let parameters = PathBuf::from(setting("NOCTIUM_LIVE_OUTCOMES_PARAMETERS")?);
    let cache = ProofCache::new(parameters, "https://srs.midnight.network/".parse()?)?;
    FundedLedgerTest::connect_wallet(&live_endpoint()?, &cache, 2).await
}

/// Merge the sealed attempt with an intent of another caller, who pays for the additional size.
/// The attempt's own payment covers only its own size, so the node refuses an unpaid merge.
/// Check fees offline with the live chain's parameters. The ledger's defaults give another result.
async fn merged_bytes(
    other: &FundedLedgerTest,
    bound: &BoundTransaction,
    ttl: u64,
) -> Result<Vec<u8>> {
    let snapshot = other.node.sync()?;
    let (parameters, now) = (&snapshot.state.parameters, snapshot.block.tblock);
    let own: SealedTransaction = native_decode(bound.bytes())?;
    let wallet = other
        .node
        .cache
        .borrow()
        .as_ref()
        .context("wallet")?
        .dust
        .clone();
    let secret = other
        .node
        .dust_secret
        .borrow()
        .clone()
        .context("wallet key")?;
    let output = wallet.utxos().next().context("dust")?;
    let amount = 4 * own.fees_with_margin(parameters, 3)?;
    let (_, spend) = wallet.spend(&secret, &output, amount, now)?;
    let mut intent = Unproved::empty(&mut StdRng::from_entropy(), Timestamp::from_secs(ttl));
    intent.dust_actions = Some(Sp::new(DustActions {
        spends: vec![spend].into(),
        registrations: vec![].into(),
        ctime: now,
    }));
    let provider = zswap::prove::zkir_v4::ZkirV4ProvingProvider {
        rng: StdRng::from_entropy(),
        resolver: &other.dust,
        params: &other.dust_parameters,
    };
    let cost = &parameters.cost_model.runtime_cost_model;
    let (segment, intent) = intent.prove(3, provider, cost).await?;
    let intent = one_intent(&snapshot.chain.network_id, segment, intent);
    let merged = own.merge(&intent.seal(StdRng::from_entropy()))?;
    let mut bytes = Vec::new();
    serialize::tagged_serialize(&merged, &mut bytes)?;
    Ok(bytes)
}

/// Send the bytes and require that the node accepts them. A refusal shows the node's own answer.
fn send(node: &Node, bytes: &[u8]) -> Result<()> {
    let extrinsic = format!("0x{}", hex::encode(node.metadata.extrinsic(bytes)?));
    let request = json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "author_submitExtrinsic",
        "params": [extrinsic],
    });
    let answer = node.rpc.send(&request)?;
    ensure!(
        answer.get("error").is_none(),
        "the node refused the transaction: {answer}"
    );
    Ok(())
}

fn report(outcome: &str, facts: &Json) {
    println!(
        "NOCTIUM_LIVE_OUTCOME={}",
        json!({"outcome": outcome, "facts": facts})
    );
}

#[test]
#[ignore = "requires the StoredValue bundle and a fresh disposable development node"]
fn a_merged_attempt_is_reported_with_its_evidence() -> Result<()> {
    block_on(async {
        let bench = Bench::open().await?;
        let node = &bench.owner.node;
        let ttl = chain_time(node)? + LIFETIME;
        let bound = bench.seal(ttl).await?;
        let other = second_wallet().await?;
        let bytes = merged_bytes(&other, &bound, ttl).await.context("merge")?;
        ensure!(
            matches!(node.finalized_report(&bound)?, ObservationReport::Pending),
            "early end"
        );
        send(node, &bytes)?;
        let ObservationReport::Outcome(evidence @ OutcomeEvidence::Merged { .. }) =
            settled(node, &bound)?
        else {
            anyhow::bail!("the attempt was not reported as merged");
        };
        ensure!(
            matches!(bound.check_outcome(&evidence)?, Observation::Merged),
            "reading"
        );
        ensure!(
            matches!(
                bench.relay(&bound)?,
                ObservationReport::Outcome(OutcomeEvidence::Merged { .. })
            ),
            "relay"
        );
        report("merged", &json!({"transactionId": bound.transaction_id()}));
        Ok(())
    })
}

#[test]
#[ignore = "requires the StoredValue bundle and a fresh disposable development node"]
fn the_relay_reports_expiry_only_past_the_margin() -> Result<()> {
    block_on(async {
        let bench = Bench::open().await?;
        let node = &bench.owner.node;
        let now = chain_time(node)?;
        let ttl = now + 60;
        let bound = bench.seal(ttl).await?;
        let mut last_pending = 0;
        loop {
            let before = chain_time(node)?;
            let relayed = bench.relay(&bound)?;
            let native = node.finalized_report(&bound)?;
            if matches!(relayed, ObservationReport::Pending) {
                last_pending = before;
                ensure!(before < ttl + 60, "the attempt never expired");
                sleep(Duration::from_millis(500));
                continue;
            }
            let ObservationReport::Outcome(evidence @ OutcomeEvidence::Expired { .. }) = relayed
            else {
                anyhow::bail!("the relay reported another outcome");
            };
            ensure!(
                chain_time(node)? > ttl + 30,
                "the attempt expired too early"
            );
            ensure!(
                last_pending >= ttl,
                "the attempt was not pending at its time to live"
            );
            let relayed = bound.check_relayed_outcome(&evidence, host_time()?)?;
            ensure!(
                matches!(relayed, Observation::ReportedExpired),
                "a relayed expiry is final"
            );
            ensure!(
                matches!(bound.check_outcome(&evidence)?, Observation::Rejected),
                "reading"
            );
            ensure!(
                matches!(
                    native,
                    ObservationReport::Outcome(OutcomeEvidence::Expired { .. })
                ),
                "the native scan disagrees"
            );
            report(
                "expiry",
                &json!({"ttl": ttl, "lastPendingBlockTime": last_pending}),
            );
            return Ok(());
        }
    })
}

#[test]
#[ignore = "requires the StoredValue bundle and a fresh disposable development node"]
fn an_expiry_scan_crosses_a_batch_boundary() -> Result<()> {
    block_on(async {
        let bench = Bench::open().await?;
        let node = &bench.owner.node;
        let now = chain_time(node)?;
        let ttl = now + 300;
        let bound = bench.seal(ttl).await?;
        while chain_time(node)? <= ttl {
            let report = node.finalized_report(&bound)?;
            ensure!(
                matches!(report, ObservationReport::Pending),
                "the attempt ended early"
            );
            sleep(Duration::from_secs(10));
        }
        let ObservationReport::Outcome(evidence) = settled(node, &bound)? else {
            anyhow::bail!("the attempt was not reported as expired");
        };
        let OutcomeEvidence::Expired { absence } = &evidence else {
            anyhow::bail!("the attempt has another outcome");
        };
        ensure!(
            matches!(bound.check_outcome(&evidence)?, Observation::Rejected),
            "reading"
        );
        ensure!(
            absence.block_time > ttl + 30,
            "the attempt expired too early"
        );
        // A shorter scan would show nothing about the second batch.
        let scanned = absence.finalized_height - absence.after_height;
        ensure!(scanned > BATCH, "the scan stayed inside one batch");
        report("long-expiry", &json!({"scannedBlocks": scanned}));
        Ok(())
    })
}
