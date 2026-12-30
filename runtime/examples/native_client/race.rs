use super::*;
use anyhow::Context;
use coin_structure::contract::ContractAddress;
use ledger::{
    error::TransactionInvalid,
    semantics::{TransactionContext, TransactionResult},
    verify::WellFormedStrictness,
};
use noctium_runtime::{
    assembly::{CheckedNativeCall, assemble_checked_calls},
    client::FundingAdapter,
    deployment_audit::{encode, hash},
    funding::DustMaterial,
    localnet::Rpc,
    proof::{CompositionMaterial, PreparedComposition, ProvedIntent, TrustedParameters},
};
use onchain_runtime::{
    context::QueryContext, error::TranscriptRejected, state::EntryPointBuf,
    vm_error::OnchainProgramError,
};
use rand::Rng;

/// A later step that is proved before an accepted call and sent after it, with its fingerprint.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Rival {
    pub call: usize,
    pub step: usize,
    pub fingerprint: String,
}

impl Rival {
    /// Return the hash of the code of this rival when the installed cell holds it.
    pub fn identify(&self, inputs: &Fields, installed: &Fields) -> Result<String> {
        let bytes = |value: Option<&Json>| -> Result<Vec<u8>> {
            let value = value.context("a rival without a code or a fingerprint")?;
            ensure!(value["kind"] == "bytes", "a rival without bytes");
            Ok(serde_json::from_value(value["values"].clone())?)
        };
        let digest = Sha256::digest(bytes(inputs.get("code"))?).to_vec();
        ensure!(
            digest == bytes(installed.get(&self.fingerprint))?,
            "the rival of call {} has another code than {}",
            self.call,
            self.fingerprint
        );
        Ok(hex::encode(digest))
    }
}

pub struct Race<'a> {
    pub config: &'a Configuration,
    pub node: &'a Node,
    pub material: &'a DustMaterial,
    pub dust: &'a TrustedParameters,
}

impl Race<'_> {
    fn funding(&self) -> DevelopmentFunding<'_> {
        DevelopmentFunding::new(
            self.node,
            self.material,
            self.dust,
            FeePolicy {
                max_dust: self.config.policy.max_dust,
                margin_blocks: 3,
                max_spends: 8,
            },
            StdRng::from_entropy(),
        )
    }

    pub async fn prepare(
        &self,
        address: &str,
        snapshot: &Snapshot,
        parameters: &TrustedParameters,
        inputs: &Fields,
        ttl: u64,
    ) -> Result<ProvedIntent> {
        ensure!(
            self.config.policy.genesis == DEVELOPMENT_GENESIS
                && matches!(self.config.seed, Seed::PublicDevelopmentGenesis),
            "development only"
        );
        let bundle = artifacts::verify(&self.config.bundle, Some(&self.config.manifest_sha256))?;
        bundle.check_keys(parameters)?;
        let plan: Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
        let circuit = load_circuit(bundle.file(Role::Circuit)?)?;
        let address = ContractAddress(base_crypto::hash::HashOutput(
            hex::decode(address)?
                .try_into()
                .map_err(|_| anyhow!("address length"))?,
        ));
        let state = snapshot
            .state
            .contract
            .get(&address)
            .context("missing deployment")?;
        let execution = noctium_runtime::prepare(
            &plan,
            inputs,
            &state.data,
            &snapshot.state.parameters,
            address,
        )?;
        noctium_runtime::check(&execution, &circuit)?;
        let intent = assemble_checked_calls(
            &[CheckedNativeCall {
                execution: &execution,
                circuit: &circuit,
                initial_context: QueryContext::new(state.data.clone(), address),
                entry_point: EntryPointBuf(plan.entrypoint.as_bytes().to_vec()),
                communication_commitment_rand: OsRng.r#gen(),
            }],
            &snapshot.state.parameters,
            ttl,
            &mut OsRng,
        )?;
        let prepared = PreparedComposition::from_intent(
            intent,
            &snapshot.state,
            &[CompositionMaterial {
                bundle: &bundle,
                parameters,
            }],
        )?;
        let proved = prepared.prove_locally(OsRng, pending()).await?;
        let checked = self.bind(&proved).await?;
        ensure!(
            checked.contract_address() == hex::encode(address.0.0),
            "wrong competing target"
        );
        eprintln!(
            "Validated competing call before submission at height {} intent {}",
            snapshot.height,
            hash(&proved.public_serialized()?)
        );
        Ok(proved)
    }

    async fn bind(
        &self,
        proved: &ProvedIntent,
    ) -> std::result::Result<BoundTransaction, noctium_runtime::client::Error> {
        let signing = ExplicitSeal::new(
            |_: &noctium_runtime::funding::UnsealedTransaction, p: &NetworkPolicy| {
                *p == self.config.policy
            },
            StdRng::from_entropy(),
        );
        TransactionSource::Call(proved)
            .bind(
                self.config.policy.clone(),
                self.node,
                &self.funding(),
                &signing,
            )
            .await
    }

    pub async fn submit(
        &self,
        address: &str,
        call: usize,
        fingerprint: &str,
        proved: ProvedIntent,
    ) -> Result<()> {
        ensure!(
            matches!(
                self.bind(&proved).await,
                Err(noctium_runtime::client::Error::StaleState)
            ),
            "expected client StaleState"
        );
        let before = self.node.finalized_contract_state(address)?;
        let snapshot = self.node.sync()?;
        let funded = self
            .funding()
            .fund(proved.native(), &snapshot, &self.config.policy)
            .await
            .map_err(|_| anyhow!("competing fee funding"))?;
        let tx = funded.seal(StdRng::from_entropy());
        let verified = tx.well_formed(
            &snapshot.state,
            WellFormedStrictness::default(),
            snapshot.block.tblock,
        )?;
        let ctx = TransactionContext {
            ref_state: snapshot.state.clone(),
            block_context: snapshot.block.clone(),
            whitelist: None,
        };
        let (_, result) = snapshot.state.apply(&verified, &ctx);
        let TransactionResult::Failure(TransactionInvalid::Transcript(
            TranscriptRejected::Execution(OnchainProgramError::ReadMismatch { expected, actual }),
        )) = result
        else {
            anyhow::bail!("expected stale read rejection")
        };
        ensure!(
            expected == base_crypto::fab::AlignedValue::from(false)
                && actual == base_crypto::fab::AlignedValue::from(true),
            "another read mismatch than a bit that the first call set"
        );
        eprintln!(
            "rc.2 ReadMismatch false to true for intent {}",
            hash(&proved.public_serialized()?)
        );
        let rpc = Rpc::new(
            &self.config.endpoint,
            Duration::from_secs(30),
            64 * 1024 * 1024,
        )?;
        let extrinsic = rpc
            .metadata(&snapshot.finalized_hash)?
            .extrinsic(&encode(&tx)?)?;
        let wire = format!("0x{}", hex::encode(&extrinsic));
        let reply: Json = reqwest::blocking::Client::builder()
            .no_proxy()
            .redirect(reqwest::redirect::Policy::none())
            .timeout(Duration::from_secs(30))
            .build()?
            .post(&self.config.endpoint)
            .json(
                &json!({"jsonrpc":"2.0","method":"author_submitExtrinsic","params":[&wire],"id":1}),
            )
            .send()?
            .error_for_status()?
            .json()?;
        eprintln!("competing call RPC {}", reply["error"]);
        ensure!(
            reply["id"] == 1
                && reply["jsonrpc"] == "2.0"
                && reply.get("result").is_none()
                && reply["error"]
                    == json!({"code":1010,"message":"Invalid Transaction","data":"Custom error: 104"}),
            "expected node read mismatch"
        );
        let start = self.node.finalized_contract_state(address)?.height;
        let deadline = Instant::now() + Duration::from_secs(90);
        loop {
            let after = self.node.finalized_contract_state(address)?;
            ensure!(after.bytes == before.bytes, "state changed after refusal");
            if after.height >= start + 2 {
                for height in before.height..=after.height {
                    let block = rpc.call("chain_getBlockHash", json!([height]))?;
                    ensure!(block.is_string(), "missing finalized hash");
                    let body = rpc.call("chain_getBlock", json!([block]))?;
                    let items = body["block"]["extrinsics"]
                        .as_array()
                        .context("missing extrinsics")?;
                    for item in items {
                        let text = item
                            .as_str()
                            .and_then(|s| s.strip_prefix("0x"))
                            .context("invalid extrinsic")?;
                        ensure!(hex::decode(text)? != extrinsic, "competing call included");
                    }
                }
                eprintln!(
                    "PASS stale call {} rejected before inclusion, absent finalized heights {}..={}, unchanged state {}",
                    hash(&extrinsic),
                    before.height,
                    after.height,
                    hash(&after.bytes)
                );
                println!(
                    "{}",
                    json!({"race":"StaleState/ReadMismatch/104","call":call,"fingerprint":fingerprint,"address":address,"state":hash(&after.bytes),
                        "from":before.height,"to":after.height})
                );
                return Ok(());
            }
            ensure!(Instant::now() < deadline, "finality timeout");
            std::thread::sleep(Duration::from_secs(1));
        }
    }
}
