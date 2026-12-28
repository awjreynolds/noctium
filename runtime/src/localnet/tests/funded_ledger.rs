enum TestFunding {
    Ordinary,
    Caller(ledger::structure::SigningKey),
    Mint,
}

fn ensure_refused<T, E: Into<anyhow::Error>>(
    case: &str,
    result: std::result::Result<T, E>,
    reason: &str,
) -> anyhow::Result<()> {
    let Err(refusal) = result.map_err(Into::into) else {
        anyhow::bail!("{case} was accepted")
    };
    anyhow::ensure!(
        format!("{refusal:#}").contains(reason),
        "{case} was refused for another reason: {refusal:#}"
    );
    Ok(())
}

struct RefusedCall<'a> {
    operation: &'a crate::proof::ContractOperationTarget,
    parameters: &'a crate::proof::TrustedParameters,
    plan: &'a crate::Plan,
    inputs: BTreeMap<String, Json>,
    state: &'a [u8],
}

impl RefusedCall<'_> {
    fn refuse(
        self,
        funded: &FundedLedgerTest,
        current: &mut Option<crate::proof::CurrentStateContext>,
        refusals: &mut crate::refusal::Refusals,
        (case, reason): (&str, &str),
    ) -> anyhow::Result<()> {
        use rand::{SeedableRng, rngs::StdRng};

        let state: onchain_runtime::state::ContractState<Db> = native_decode(self.state)?;
        let address = ContractAddress(HashOutput(
            hex::decode(self.operation.contract_address())?
                .try_into()
                .map_err(|_| anyhow::anyhow!("invalid contract address"))?,
        ));
        let chain_parameters = &funded.node.sync()?.state.parameters;
        refusals.add(
            case,
            crate::prepare(
                self.plan,
                &self.inputs,
                &state.data,
                chain_parameters,
                address,
            ),
            reason,
        );
        let call = self.operation.prepare_call(
            current,
            self.parameters,
            self.inputs,
            chain_parameters,
            &mut StdRng::from_entropy(),
        );
        anyhow::ensure!(
            matches!(call, Err(crate::proof::Error::InvalidPrivateInput)) && current.is_some(),
            "{case}: the call was not refused with its state token kept"
        );
        Ok(())
    }
}

struct FundedLedgerTest {
    node: Node,
    dust: crate::funding::DustMaterial,
    dust_parameters: crate::proof::TrustedParameters,
}

impl FundedLedgerTest {
    async fn connect(endpoint: &str, cache: &ProofCache) -> anyhow::Result<Self> {
        Self::connect_wallet(endpoint, cache, 1).await
    }

    async fn connect_wallet(
        endpoint: &str,
        cache: &ProofCache,
        wallet: u8,
    ) -> anyhow::Result<Self> {
        let policy = NetworkPolicy {
            network_id: "undeployed".into(),
            genesis: DEVELOPMENT_GENESIS.into(),
            spec_version: 3_000_000,
            transaction_version: 4,
            profile: crate::profile::NAME.into(),
            max_dust: 10u128.pow(22),
        };
        let node = Node::connect(
            endpoint,
            policy.clone(),
            Duration::from_secs(15),
            64 * 1024 * 1024,
            100_000,
        )?;
        let mut local_seed = [0; 32];
        local_seed[31] = wallet;
        node.attach_dust_seed(&local_seed)?;
        let dust = cache.dust().await?;
        let dust_parameters = cache.parameters(dust.k()).await?;
        Ok(Self {
            node,
            dust,
            dust_parameters,
        })
    }

    async fn finalize<'a>(
        &self,
        intent: impl Into<crate::client::TransactionSource<'a>>,
    ) -> anyhow::Result<(BoundTransaction, FinalizedReceipt)> {
        self.finalize_with_funding(intent, TestFunding::Ordinary)
            .await
    }

    async fn finalize_with_funding<'a>(
        &self,
        intent: impl Into<crate::client::TransactionSource<'a>>,
        mode: TestFunding,
    ) -> anyhow::Result<(BoundTransaction, FinalizedReceipt)> {
        let bound = self.bind(intent, mode).await?;
        let receipt = self.submit_and_finalize(&bound).await?;
        Ok((bound, receipt))
    }

    async fn bind<'a>(
        &self,
        intent: impl Into<crate::client::TransactionSource<'a>>,
        mode: TestFunding,
    ) -> anyhow::Result<BoundTransaction> {
        use crate::funding::{FeePolicy, UnsealedTransaction};
        use anyhow::ensure;
        use rand::{SeedableRng, rngs::StdRng};

        let policy = &self.node.policy;
        let funding = DevelopmentFunding::new(
            &self.node,
            &self.dust,
            &self.dust_parameters,
            FeePolicy {
                max_dust: policy.max_dust,
                margin_blocks: 3,
                max_spends: 8,
            },
            StdRng::from_entropy(),
        );
        let approve = |_: &UnsealedTransaction, candidate: &NetworkPolicy| candidate == policy;
        let signer = ExplicitSeal::new(approve, StdRng::from_entropy());
        let source = intent.into();
        let proved = || match source {
            crate::client::TransactionSource::Call(call) => Ok(call),
            _ => Err(anyhow::anyhow!("unshielded funding requires a proved call")),
        };
        Ok(match mode {
            TestFunding::Caller(key) => {
                ensure!(
                    matches!(
                        BoundTransaction::prepare(
                            proved()?.native(),
                            policy.clone(),
                            &self.node,
                            &funding,
                            &signer
                        )
                        .await,
                        Err(crate::client::Error::InvalidTransaction)
                    ),
                    "ordinary funding accepted the caller offer"
                );
                let signer = signer.with_unshielded_caller_key(key);
                BoundTransaction::prepare_unshielded_caller(
                    proved()?.native(),
                    proved()?.origin(),
                    policy.clone(),
                    &self.node,
                    &funding,
                    &signer,
                )
                .await?
            }
            TestFunding::Mint => {
                BoundTransaction::prepare_unshielded_mint(
                    proved()?.native(),
                    proved()?.origin(),
                    policy.clone(),
                    &self.node,
                    &funding,
                    &signer,
                )
                .await?
            }
            TestFunding::Ordinary => {
                source
                    .bind(policy.clone(), &self.node, &funding, &signer)
                    .await?
            }
        })
    }

    async fn submit_and_finalize(
        &self,
        bound: &BoundTransaction,
    ) -> anyhow::Result<FinalizedReceipt> {
        use crate::client::{ChainAdapter, Submission};
        use anyhow::ensure;
        use std::time::Instant;

        ensure!(
            self.node
                .submit(bound)
                .await
                .map_err(|_| anyhow::anyhow!("submit failed"))?
                != Submission::Rejected,
            "localnet rejected intent"
        );
        let deadline = Instant::now() + Duration::from_secs(90);
        loop {
            if let Some(receipt) = self.node.finalized_receipt(bound)? {
                bound.check_receipt(&receipt)?;
                return Ok(receipt);
            }
            ensure!(Instant::now() < deadline, "receipt did not finalize");
            std::thread::sleep(Duration::from_millis(500));
        }
    }

    async fn deploy(
        &self,
        target: &crate::proof::WitnessContractTarget,
        operation: &str,
    ) -> anyhow::Result<(crate::proof::CurrentStateContext, FinalizedReceipt)> {
        use crate::funding::CONTRACT_SEGMENT;
        use rand::{SeedableRng, rngs::StdRng};

        target.check_keys(&crate::circuit_keys::local_parameters()?)?;
        let (_, deployment) = target
            .deployment_intent()?
            .prove(
                CONTRACT_SEGMENT,
                zswap::prove::zkir_v4::ZkirV4ProvingProvider {
                    rng: StdRng::from_entropy(),
                    resolver: &self.dust,
                    params: &self.dust_parameters,
                },
                &self
                    .node
                    .sync()?
                    .state
                    .parameters
                    .cost_model
                    .runtime_cost_model,
            )
            .await
            .map_err(|error| anyhow::anyhow!("deployment proof: {error:?}"))?;
        let (bound, receipt) = self.finalize(&deployment).await?;
        let state = target
            .deployment_binding(operation)?
            .admit_committed_state(
                &receipt.contract_state,
                bound.expected_state(),
                &receipt.finalized_hash,
                true,
            )?;
        Ok((state, receipt))
    }

    async fn call(
        &self,
        operation: &crate::proof::ContractOperationTarget,
        current: &mut Option<crate::proof::CurrentStateContext>,
        parameters: &crate::proof::TrustedParameters,
        inputs: BTreeMap<String, Json>,
    ) -> anyhow::Result<FinalizedReceipt> {
        Ok(self
            .call_with_bound(operation, current, parameters, inputs)
            .await?
            .1)
    }

    async fn call_with_bound(
        &self,
        operation: &crate::proof::ContractOperationTarget,
        current: &mut Option<crate::proof::CurrentStateContext>,
        parameters: &crate::proof::TrustedParameters,
        inputs: BTreeMap<String, Json>,
    ) -> anyhow::Result<(BoundTransaction, FinalizedReceipt)> {
        use crate::proof::LocalProver;
        use anyhow::Context;
        use rand::{SeedableRng, rngs::StdRng};

        let proved = operation
            .prepare_call(
                current,
                parameters,
                inputs,
                &self.node.sync()?.state.parameters,
                &mut StdRng::from_entropy(),
            )?
            .prove(
                &LocalProver::new(StdRng::from_entropy()),
                parameters,
                1_048_576,
                futures::future::pending(),
            )
            .await?;
        let (bound, receipt) = self.finalize(&proved).await?;
        *current = Some(
            proved
                .contract_binding()
                .context("missing checked contract binding")?
                .admit_committed_state(
                    &receipt.contract_state,
                    bound.expected_state(),
                    &receipt.finalized_hash,
                    false,
                )?,
        );
        Ok((bound, receipt))
    }
}
