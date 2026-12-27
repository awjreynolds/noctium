//! Deploy the certified pair, settle one intent and try every other pairing.
use crate::{
    common::*,
    node_refusal::node_refusal,
    owner::{Material, Owner},
};
use anyhow::{Context, Result, ensure};
use base_crypto::time::Timestamp;
use coin_structure::contract::ContractAddress;
use ledger::{
    structure::{ContractAction, ContractCall, ContractDeploy, ProofVersioned},
    verify::WellFormedStrictness,
};
use noctium_runtime::{
    Db,
    assembly::{CompositionOffer, NativeIntent},
    client::{
        BoundTransaction, ChainAdapter, FinalizedReceipt, FundingAdapter, NetworkPolicy,
        SigningAdapter, Snapshot, Submission,
    },
    funding::{CONTRACT_SEGMENT, DustMaterial, FeePolicy, SealedTransaction, UnsealedTransaction},
    localnet::{DEVELOPMENT_GENESIS, DevelopmentFunding, ExplicitSeal, Node, ProofCache},
    proof::{CompositionDraft, ProvedNativeIntent, TrustedParameters},
};
use onchain_runtime::state::{ChargedState, ContractState};
use rand::{SeedableRng, rngs::StdRng};
use serde_json::{Value as Json, json};
use std::{
    env, fs,
    time::{Duration, Instant},
};
use storage::arena::Sp;
use transient_crypto::commitment::PedersenRandomness;

const SOLD: u64 = 3;
const LEFT: u64 = 42;
const COUNT: u64 = 12;

fn policy() -> NetworkPolicy {
    NetworkPolicy {
        network_id: "undeployed".into(),
        genesis: DEVELOPMENT_GENESIS.into(),
        spec_version: 3_000_000,
        transaction_version: 4,
        profile: noctium_runtime::profile::NAME.into(),
        max_dust: 10u128.pow(22),
    }
}

/// `Node` accepts only loopback endpoints, and the policy only the development genesis.
pub fn node() -> Result<Node> {
    Ok(Node::connect(
        &env::var("NOCTIUM_PAIR_NODE")?,
        policy(),
        Duration::from_secs(30),
        64 * 1024 * 1024,
        100_000,
    )?)
}

/// One call prepared by its owner. `after` is the state which that owner expects.
struct Half {
    id: &'static str,
    offer: CompositionOffer,
    after: Vec<u8>,
}

/// One binding commitment, shared by every draft whose proofs end up in the same intent.
struct Binding {
    opening: PedersenRandomness,
    ttl: u64,
}

impl Binding {
    fn new(snapshot: &Snapshot) -> Self {
        let ttl = snapshot.block.tblock.to_secs() + 3000;
        let empty = NativeIntent::empty(&mut StdRng::from_entropy(), Timestamp::from_secs(ttl));
        Self {
            opening: empty.binding_randomness(),
            ttl,
        }
    }

    fn draft(
        &self,
        halves: &[&Half],
        snapshot: &Snapshot,
    ) -> std::result::Result<CompositionDraft, String> {
        let offers = halves
            .iter()
            .map(|half| half.offer.clone())
            .collect::<Vec<_>>();
        CompositionDraft::from_offers(&offers, &snapshot.state, self.opening.into(), self.ttl)
            .map_err(|error| format!("{error:?}"))
    }

    fn intent(&self, calls: &[&ProvedCall]) -> ProvedNativeIntent {
        ProvedNativeIntent {
            guaranteed_unshielded_offer: None,
            fallible_unshielded_offer: None,
            actions: calls
                .iter()
                .map(|call| ContractAction::Call(Sp::new((*call).clone())))
                .collect::<Vec<_>>()
                .into(),
            dust_actions: None,
            ttl: Timestamp::from_secs(self.ttl),
            binding_commitment: self.opening,
        }
    }
}

fn ask_offer(
    owner: &mut Owner,
    id: &'static str,
    sale: &str,
    contract: &ContractAddress,
    count: u64,
) -> Result<std::result::Result<Half, String>> {
    let answer = owner.ask(&json!({"kind":"prepare", "id":id, "sale":sale,
        "address":hex::encode(contract.0.0), "count":count}))?;
    if answer["kind"] == "refused" {
        return Ok(Err(text(&answer, "reason")?.into()));
    }
    Ok(Ok(Half {
        id,
        offer: CompositionOffer::from_public_bytes(&payload(&answer, "offer")?)?,
        after: payload(&answer, "after")?,
    }))
}

fn prepared(
    owner: &mut Owner,
    id: &'static str,
    sale: &str,
    contract: &ContractAddress,
    count: u64,
) -> Result<Half> {
    ask_offer(owner, id, sale, contract, count)?
        .map_err(|reason| anyhow::anyhow!("owner refused {id}: {reason}"))
}

/// Ask an owner to prove one slot, and attach the proof to the draft's public call.
fn proved(
    owner: &mut Owner,
    half: &Half,
    draft: &CompositionDraft,
    slot: usize,
    assume_installed: bool,
) -> Result<std::result::Result<ProvedCall, String>> {
    let answer = owner.ask(&json!({"kind":"prove", "id":half.id, "slot":slot,
        "draft":hex::encode(draft.public_bytes()?), "assumeInstalled":assume_installed}))?;
    if answer["kind"] == "refused" {
        return Ok(Err(text(&answer, "reason")?.into()));
    }
    let ProofVersioned::V4(proof) = decode(&payload(&answer, "proof")?)? else {
        anyhow::bail!("unexpected proof version");
    };
    let call = &draft.calls()[slot];
    Ok(Ok(ContractCall {
        address: call.address,
        entry_point: call.entry_point.clone(),
        guaranteed_transcript: call.guaranteed_transcript.clone(),
        fallible_transcript: call.fallible_transcript.clone(),
        communication_commitment: call.communication_commitment,
        proof: ProofVersioned::V4(proof),
    }))
}

fn must(result: std::result::Result<ProvedCall, String>) -> Result<ProvedCall> {
    result.map_err(|reason| anyhow::anyhow!("owner refused to prove: {reason}"))
}

struct Chain {
    node: Node,
    dust: DustMaterial,
    parameters: TrustedParameters,
    steps: Vec<Json>,
}

impl Chain {
    async fn connect() -> Result<Self> {
        let node = node()?;
        let cache = ProofCache::new(
            root()?.join("params"),
            "https://srs.midnight.network/".parse()?,
        )?;
        let dust = cache.dust().await.context("load pinned DUST keys")?;
        let parameters = cache.parameters(dust.k()).await?;
        // The public development seed of a disposable chain.
        let mut seed = [0u8; 32];
        seed[31] = 1;
        node.attach_dust_seed(&seed)?;
        Ok(Self {
            node,
            dust,
            parameters,
            steps: vec![],
        })
    }

    fn funding(&self) -> DevelopmentFunding<'_> {
        let fees = FeePolicy {
            max_dust: policy().max_dust,
            margin_blocks: 3,
            max_spends: 8,
        };
        DevelopmentFunding::new(
            &self.node,
            &self.dust,
            &self.parameters,
            fees,
            StdRng::from_entropy(),
        )
    }

    fn signer(&self) -> impl SigningAdapter {
        let approved = policy();
        ExplicitSeal::new(
            move |_: &UnsealedTransaction, candidate: &NetworkPolicy| *candidate == approved,
            StdRng::from_entropy(),
        )
    }

    /// Pay for an intent and seal it, without asking whether the ledger would accept it.
    async fn seal(
        &self,
        intent: &ProvedNativeIntent,
        snapshot: &Snapshot,
    ) -> Result<SealedTransaction> {
        let failed = |stage| move |_| anyhow::anyhow!("{stage} failed");
        let funded = self
            .funding()
            .fund(intent, snapshot, &policy())
            .await
            .map_err(failed("funding"))?;
        self.signer()
            .approve_and_sign(&funded, snapshot, &policy())
            .await
            .map_err(failed("sealing"))
    }

    async fn finalize(
        &self,
        intent: &ProvedNativeIntent,
        origin: Option<&Snapshot>,
    ) -> Result<(Vec<u8>, FinalizedReceipt)> {
        let bound = if let Some(snapshot) = origin {
            BoundTransaction::prepare_proved_call(
                intent,
                noctium_runtime::client::CallOrigin::from_snapshot(intent, &snapshot.state)?,
                policy(),
                &self.node,
                &self.funding(),
                &self.signer(),
            )
            .await?
        } else {
            BoundTransaction::prepare(
                intent,
                policy(),
                &self.node,
                &self.funding(),
                &self.signer(),
            )
            .await?
        };
        let submission = self.node.submit(&bound).await;
        ensure!(
            submission.is_ok_and(|sent| sent != Submission::Rejected),
            "development submission rejected"
        );
        let deadline = Instant::now() + Duration::from_secs(120);
        loop {
            if let Some(receipt) = self.node.finalized_receipt(&bound)? {
                bound.check_receipt(&receipt)?;
                return Ok((bound.bytes().to_vec(), receipt));
            }
            ensure!(Instant::now() < deadline, "receipt did not finalize");
            std::thread::sleep(Duration::from_secs(1));
        }
    }

    fn state(&self, contract: &ContractAddress) -> Result<ContractState<Db>> {
        let bytes = self
            .node
            .finalized_contract_state(&hex::encode(contract.0.0))?
            .bytes;
        decode(&bytes)
    }

    async fn deploy(
        &mut self,
        role: &str,
        artifact: &Material,
        data: ChargedState<Db>,
    ) -> Result<ContractAddress> {
        let state = contract_state(
            data,
            &artifact.plan.entrypoint,
            artifact.checked.operation(),
        )?;
        let deploy = ContractDeploy::new(&mut StdRng::from_entropy(), state);
        let contract = deploy.address();
        let snapshot = self.node.sync()?;
        let ttl = Timestamp::from_secs(snapshot.block.tblock.to_secs() + 1800);
        let intent = NativeIntent::empty(&mut StdRng::from_entropy(), ttl)
            .add_deploy(deploy.clone())
            .prove(
                CONTRACT_SEGMENT,
                zswap::prove::zkir_v4::ZkirV4ProvingProvider {
                    rng: StdRng::from_entropy(),
                    resolver: &self.dust,
                    params: &self.parameters,
                },
                &snapshot.state.parameters.cost_model.runtime_cost_model,
            )
            .await?
            .1;
        let (transaction, receipt) = self.finalize(&intent, None).await?;
        ensure!(
            receipt.contract_address == hex::encode(contract.0.0)
                && decode::<ContractState<Db>>(&receipt.contract_state)? == deploy.initial_state,
            "{role} deployment differs"
        );
        self.steps
            .push(json!({"step":"deploy", "outcome":"accepted", "role":role,
            "transaction":hex::encode(transaction), "receipt":public(&receipt)?}));
        Ok(contract)
    }

    /// Settle an intent and require every owner's own expected state.
    async fn accept(
        &mut self,
        snapshot: &Snapshot,
        step: &str,
        intent: &ProvedNativeIntent,
        expected: &[&Half],
    ) -> Result<()> {
        let (transaction, receipt) = self.finalize(intent, Some(snapshot)).await?;
        let mut states = receipt.secondary_states.clone();
        states.insert(
            receipt.contract_address.clone(),
            receipt.contract_state.clone(),
        );
        ensure!(
            states.len() == expected.len(),
            "{step} changed other contracts"
        );
        for half in expected {
            ensure!(
                states.values().any(|state| *state == half.after),
                "{step} state differs from its owner"
            );
        }
        self.steps.push(json!({"step":step, "outcome":"accepted",
            "transaction":hex::encode(transaction), "receipt":public(&receipt)?}));
        Ok(())
    }

    /// Fund and seal an intent, record the pinned ledger's reason, then submit the same
    /// bytes to the node. Both must refuse and no watched contract may change.
    async fn refuse(
        &mut self,
        step: &str,
        intent: &ProvedNativeIntent,
        host: Json,
        watched: &[&ContractAddress],
    ) -> Result<()> {
        let snapshot = self
            .node
            .snapshot()
            .await
            .map_err(|_| anyhow::anyhow!("snapshot"))?;
        let sealed = self.seal(intent, &snapshot).await?;
        let reason = verdict(
            &sealed,
            &snapshot.state,
            &snapshot.block,
            WellFormedStrictness::default(),
        )
        .err()
        .with_context(|| format!("the ledger rules accept {step}"))?;
        let before = watched
            .iter()
            .map(|contract| encode(&self.state(contract)?))
            .collect::<Result<Vec<_>>>()?;
        let bytes = encode(&sealed)?;
        let endpoint = env::var("NOCTIUM_PAIR_NODE")?;
        let error =
            node_refusal(&endpoint, &snapshot.finalized_hash, &bytes).context(step.to_owned())?;
        for (contract, state) in watched.iter().zip(&before) {
            ensure!(
                encode(&self.state(contract)?)? == *state,
                "{step} changed a state"
            );
        }
        println!("{step}: ledger {reason}, node {error}");
        self.steps.push(json!({"step":step, "outcome":"refused",
            "transaction":hex::encode(bytes), "ledgerReason":reason,
            "nodeError":error, "hostReason":host,
            "atHeight":snapshot.height, "blockTime":snapshot.block.tblock.to_secs()}));
        Ok(())
    }
}

/// Keep the public receipt fields. Every state is public ledger data.
fn public(receipt: &FinalizedReceipt) -> Result<Json> {
    let mut value = serde_json::to_value(receipt)?;
    let fields = value.as_object_mut().context("receipt object")?;
    fields.remove("chain");
    fields.remove("contractAddress");
    fields.remove("contractState");
    fields.remove("secondaryStates");
    fields.remove("event");
    let mut states = receipt.secondary_states.clone();
    states.insert(
        receipt.contract_address.clone(),
        receipt.contract_state.clone(),
    );
    fields.insert(
        "states".into(),
        states
            .into_iter()
            .map(|(contract, state)| (contract, json!(hex::encode(state))))
            .collect::<serde_json::Map<_, _>>()
            .into(),
    );
    Ok(value)
}

struct Artifacts {
    booth: Material,
    quota: Material,
    loose: Material,
}

struct Deployed {
    booth: ContractAddress,
    quota: ContractAddress,
    twin: ContractAddress,
    loose: ContractAddress,
    stray: ContractAddress,
}

async fn deploy_all(chain: &mut Chain, artifacts: &Artifacts) -> Result<Deployed> {
    let Artifacts {
        booth,
        quota,
        loose,
    } = artifacts;
    let certified = chain
        .deploy("quota", quota, quota_data(&quota.plan, LEFT)?)
        .await?;
    let twin = chain
        .deploy("twinQuota", quota, quota_data(&quota.plan, LEFT)?)
        .await?;
    let unlowered = chain
        .deploy("looseQuota", loose, quota_data(&loose.plan, LEFT)?)
        .await?;
    let caller = booth_data(&booth.plan, &certified, SOLD)?;
    let astray = booth_data(&booth.plan, &unlowered, SOLD)?;
    Ok(Deployed {
        booth: chain.deploy("booth", booth, caller).await?,
        stray: chain.deploy("strayBooth", booth, astray).await?,
        quota: certified,
        twin,
        loose: unlowered,
    })
}

/// Record which deployed pairs the certificates cover. Only the first may pass.
fn admissions(chain: &Chain, artifacts: &Artifacts, at: &Deployed) -> Result<Json> {
    let mut found = serde_json::Map::new();
    for (name, booth, quota) in [
        ("booth+quota", &at.booth, &at.quota),
        ("booth+twinQuota", &at.booth, &at.twin),
        ("booth+looseQuota", &at.booth, &at.loose),
        ("strayBooth+looseQuota", &at.stray, &at.loose),
    ] {
        let result = admit(
            &chain.state(booth)?,
            (quota, &chain.state(quota)?),
            (&artifacts.booth.plan, &artifacts.quota.plan),
            (SOLD, LEFT),
            (artifacts.booth.verifier()?, artifacts.quota.verifier()?),
        )?;
        found.insert(name.into(), json!(result));
    }
    Ok(found.into())
}

/// Every pairing that starts from the entering state, then the one valid sale.
async fn first_sale(
    chain: &mut Chain,
    at: &Deployed,
    owners: &mut [Owner; 3],
) -> Result<(ProvedNativeIntent, Vec<ContractAddress>)> {
    let [booth, quota, loose] = owners;
    let snapshot = chain.node.sync()?;
    let binding = Binding::new(&snapshot);
    let sell = prepared(booth, "sell", "first", &at.booth, COUNT)?;
    let take = prepared(quota, "take", "first", &at.quota, COUNT)?;
    let twin = prepared(quota, "twin", "first", &at.twin, COUNT)?;
    let fewer = prepared(quota, "fewer", "first", &at.quota, 1)?;
    let unlowered = prepared(loose, "loose", "first", &at.quota, COUNT)?;

    let alone = |half: &Half| {
        binding
            .draft(&[half], &snapshot)
            .map_err(anyhow::Error::msg)
    };
    let pair = binding
        .draft(&[&sell, &take], &snapshot)
        .map_err(anyhow::Error::msg)?;
    let sold = must(proved(booth, &sell, &pair, 0, false)?)?;
    let taken = must(proved(quota, &take, &pair, 1, false)?)?;
    let twin_taken = must(proved(quota, &twin, &alone(&twin)?, 0, false)?)?;
    let fewer_taken = must(proved(quota, &fewer, &alone(&fewer)?, 0, false)?)?;
    // The other supplier's own host already refuses, because its operation is not installed.
    let loose_draft = alone(&unlowered)?;
    let loose_host = proved(loose, &unlowered, &loose_draft, 0, false)?.err();
    let loose_taken = must(proved(loose, &unlowered, &loose_draft, 0, true)?)?;
    let mut altered = taken.clone();
    altered.guaranteed_transcript = fewer_taken.guaranteed_transcript.clone();
    altered.fallible_transcript = fewer_taken.fallible_transcript.clone();

    let refused = |halves: &[&Half]| json!(binding.draft(halves, &snapshot).err());
    let watched = [&at.booth, &at.quota, &at.twin];
    for (step, calls, host) in [
        (
            "mismatchedCallee",
            vec![&sold, &twin_taken],
            refused(&[&sell, &twin]),
        ),
        (
            "changedCount",
            vec![&sold, &fewer_taken],
            refused(&[&sell, &fewer]),
        ),
        ("changedTranscript", vec![&sold, &altered], Json::Null),
        (
            "uncertifiedOperation",
            vec![&sold, &loose_taken],
            json!(loose_host),
        ),
        (
            "reversedOrder",
            vec![&taken, &sold],
            refused(&[&take, &sell]),
        ),
        ("callerAlone", vec![&sold], refused(&[&sell])),
    ] {
        chain
            .refuse(step, &binding.intent(&calls), host, &watched)
            .await?;
    }

    // A second valid sale from the same entering state. It is admitted before the first settles.
    let late = Binding::new(&snapshot);
    let late_sell = prepared(booth, "lateSell", "second", &at.booth, 5)?;
    let late_take = prepared(quota, "lateTake", "second", &at.quota, 5)?;
    let draft = late
        .draft(&[&late_sell, &late_take], &snapshot)
        .map_err(anyhow::Error::msg)?;
    let late_sold = must(proved(booth, &late_sell, &draft, 0, false)?)?;
    let late_taken = must(proved(quota, &late_take, &draft, 1, false)?)?;
    let second = late.intent(&[&late_sold, &late_taken]);
    let now = chain.node.sync()?;
    let candidate = chain.seal(&second, &now).await?;
    verdict(
        &candidate,
        &now.state,
        &now.block,
        WellFormedStrictness::default(),
    )
    .map_err(|reason| anyhow::anyhow!("the second sale was never admissible: {reason}"))?;
    chain
        .steps
        .push(json!({"step":"secondSaleAdmitted", "outcome":"admissible",
        "atHeight":now.height}));

    chain
        .accept(
            &snapshot,
            "sale",
            &binding.intent(&[&sold, &taken]),
            &[&sell, &take],
        )
        .await?;
    Ok((second, vec![at.booth, at.quota]))
}

/// Steps after the sale: two refusals, then two intents the ledger accepts although the
/// joint certificate does not cover them.
async fn later_steps(chain: &mut Chain, at: &Deployed, owners: &mut [Owner; 3]) -> Result<()> {
    let [booth, quota, loose] = owners;
    let (sold, left) = (SOLD + COUNT, LEFT - COUNT);
    prepared(booth, "oversell", "third", &at.booth, left + 1)?;
    let reason = ask_offer(quota, "overdraw", "third", &at.quota, left + 1)?
        .err()
        .context("the quota owner accepted an overdraw")?;
    chain.steps.push(
        json!({"step":"overdraw", "outcome":"refused", "count":left + 1,
        "sold":sold, "left":left, "callerPrepared":true, "calleeReason":reason}),
    );

    let snapshot = chain.node.sync()?;
    let binding = Binding::new(&snapshot);
    let sell = prepared(booth, "straySell", "fourth", &at.stray, COUNT)?;
    let take = prepared(loose, "looseTake", "fourth", &at.loose, COUNT)?;
    let draft = binding
        .draft(&[&sell, &take], &snapshot)
        .map_err(anyhow::Error::msg)?;
    let calls = [
        must(proved(booth, &sell, &draft, 0, false)?)?,
        must(proved(loose, &take, &draft, 1, false)?)?,
    ];
    let intent = binding.intent(&[&calls[0], &calls[1]]);
    chain
        .accept(&snapshot, "uncertifiedPair", &intent, &[&sell, &take])
        .await?;

    let snapshot = chain.node.sync()?;
    let binding = Binding::new(&snapshot);
    // The quota owner needs no caller, so reuse an opening it already holds.
    let take = prepared(quota, "aloneTake", "second", &at.quota, 1)?;
    let draft = binding
        .draft(&[&take], &snapshot)
        .map_err(anyhow::Error::msg)?;
    let taken = must(proved(quota, &take, &draft, 0, false)?)?;
    chain
        .accept(
            &snapshot,
            "calleeAlone",
            &binding.intent(&[&taken]),
            &[&take],
        )
        .await
}

pub async fn replay() -> Result<()> {
    let mut chain = Chain::connect().await?;
    let artifacts = Artifacts {
        booth: Material::load("booth")?,
        quota: Material::load("quota")?,
        loose: Material::load("loose")?,
    };
    let at = deploy_all(&mut chain, &artifacts).await?;
    let admissions = admissions(&chain, &artifacts, &at)?;
    let mut owners = [
        Owner::spawn("booth")?,
        Owner::spawn("quota")?,
        Owner::spawn("loose")?,
    ];
    let (second, watched) = first_sale(&mut chain, &at, &mut owners).await?;
    let watched = watched.iter().collect::<Vec<_>>();
    chain
        .refuse("secondSale", &second, Json::Null, &watched)
        .await?;
    later_steps(&mut chain, &at, &mut owners).await?;
    for owner in owners {
        owner.finish()?;
    }
    let (runtime_code, metadata) = chain.node.runtime_fingerprint();
    let addresses = [
        ("booth", &at.booth),
        ("quota", &at.quota),
        ("twinQuota", &at.twin),
        ("looseQuota", &at.loose),
        ("strayBooth", &at.stray),
    ]
    .map(|(role, contract)| (role.to_owned(), json!(hex::encode(contract.0.0))));
    let report = json!({
        "runtimeCodeHash": runtime_code,
        "metadataSha256": metadata,
        "addresses": serde_json::Map::from_iter(addresses),
        "admissions": admissions,
        "steps": chain.steps,
    });
    fs::write(
        root()?.join("live.json"),
        serde_json::to_vec_pretty(&report)?,
    )?;
    Ok(())
}
