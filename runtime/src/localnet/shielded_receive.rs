use super::{DEVELOPMENT_GENESIS, DevelopmentFunding, Error, ProofCache, Result, check};
use crate::{
    Db,
    client::{BoundTransaction, HostFailure, SigningAdapter, Snapshot},
    proof::{
        ContractOperationTarget, ContractStateBinding, CurrentStateContext, LocalProver,
        PreparedProof, TrustedParameters,
    },
};
use base_crypto::{hash::HashOutput, rng::SplittableRng};
use coin_structure::{
    coin::{Commitment, Info, PublicKey},
    contract::ContractAddress,
    transfer::Recipient,
};
use ledger::structure::GUARANTEED_SEGMENT;
use rand::rngs::StdRng;
use serde_json::Value;
use std::{collections::BTreeMap, future::pending};
use transient_crypto::{
    commitment::PedersenRandomness,
    encryption,
    proofs::{Proof, ProofPreimage},
};
use zswap::{Input, Offer, Output, prove::ZswapResolver};

fn read_witness_bytes32(inputs: &BTreeMap<String, Value>, name: &str) -> Result<[u8; 32]> {
    let value = inputs.get(name).ok_or(Error::State)?;
    check(
        value.get("kind").and_then(Value::as_str) == Some("bytes"),
        Error::State,
    )?;
    let values = value
        .get("values")
        .and_then(Value::as_array)
        .ok_or(Error::State)?;
    check(values.len() == 32, Error::State)?;
    let mut bytes = [0; 32];
    for (slot, value) in bytes.iter_mut().zip(values) {
        *slot = u8::try_from(value.as_u64().ok_or(Error::State)?).map_err(|_| Error::State)?;
    }
    Ok(bytes)
}

fn read_witness_uint64(inputs: &BTreeMap<String, Value>, name: &str) -> Result<u64> {
    let value = inputs.get(name).ok_or(Error::State)?;
    if let Some(value) = value.as_u64() {
        return Ok(value);
    }
    value
        .as_str()
        .ok_or(Error::State)?
        .parse()
        .map_err(|_| Error::State)
}

pub(super) struct BookedOffer {
    pub(super) offer: Offer<Proof, Db>,
    pub(super) randomness: PedersenRandomness,
    address: ContractAddress,
    commitment: Commitment,
    index: u64,
    current_state: Vec<u8>,
}

impl BookedOffer {
    pub(super) fn check_booking(
        &self,
        snapshot: &Snapshot,
    ) -> std::result::Result<(), HostFailure> {
        let (_, indices) = snapshot
            .state
            .zswap
            .try_apply(&self.offer, None)
            .map_err(|_| HostFailure)?;
        let state = snapshot
            .state
            .contract
            .get(&self.address)
            .ok_or(HostFailure)?;
        let mut bytes = Vec::new();
        serialize::tagged_serialize(&*state, &mut bytes).map_err(|_| HostFailure)?;
        if indices.get(&self.commitment).as_deref() != Some(&self.index)
            || bytes != self.current_state
        {
            return Err(HostFailure);
        }
        Ok(())
    }
}

pub(super) struct BookedWalletOffer {
    pub(super) offer: Offer<Proof, Db>,
    pub(super) randomness: PedersenRandomness,
    address: ContractAddress,
    commitment: Commitment,
    index: u64,
    current_state: Vec<u8>,
}

pub(super) struct BookedWalletMint {
    pub(super) offer: Offer<Proof, Db>,
    pub(super) randomness: PedersenRandomness,
    pub(super) domain: HashOutput,
    pub(super) coin: Info,
    pub(super) recipient: PublicKey,
    address: ContractAddress,
    commitment: Commitment,
    index: u64,
    current_state: Vec<u8>,
}

impl BookedWalletMint {
    pub(super) fn check_booking(
        &self,
        snapshot: &Snapshot,
    ) -> std::result::Result<(), HostFailure> {
        let (_, indices) = snapshot
            .state
            .zswap
            .try_apply(&self.offer, None)
            .map_err(|_| HostFailure)?;
        let state = snapshot
            .state
            .contract
            .get(&self.address)
            .ok_or(HostFailure)?;
        let mut bytes = Vec::new();
        serialize::tagged_serialize(&*state, &mut bytes).map_err(|_| HostFailure)?;
        let Some(output) = self.offer.outputs.get(0) else {
            return Err(HostFailure);
        };
        if bytes != self.current_state
            || indices.get(&self.commitment).as_deref() != Some(&self.index)
            || self.offer.inputs.len() != 0
            || self.offer.outputs.len() != 1
            || !self.offer.transient.is_empty()
            || self.commitment != self.coin.commitment(&Recipient::User(self.recipient))
            || output.coin_com != self.commitment
            || output.contract_address.is_some()
            || output.ciphertext.is_none()
        {
            return Err(HostFailure);
        }
        Ok(())
    }
}

impl BookedWalletOffer {
    pub(super) fn check_booking(
        &self,
        snapshot: &Snapshot,
    ) -> std::result::Result<(), HostFailure> {
        let (_, indices) = snapshot
            .state
            .zswap
            .try_apply(&self.offer, None)
            .map_err(|_| HostFailure)?;
        let state = snapshot
            .state
            .contract
            .get(&self.address)
            .ok_or(HostFailure)?;
        let mut bytes = Vec::new();
        serialize::tagged_serialize(&*state, &mut bytes).map_err(|_| HostFailure)?;
        let zswap = &snapshot.state.zswap;
        let Some(input) = self.offer.inputs.get(0) else {
            return Err(HostFailure);
        };
        let Some(output) = self.offer.outputs.get(0) else {
            return Err(HostFailure);
        };
        if bytes != self.current_state
            || indices.get(&self.commitment).as_deref() != Some(&self.index)
            || !zswap.past_roots.contains(&input.merkle_tree_root)
            || zswap.nullifiers.contains_key(&input.nullifier)
            || self.offer.inputs.len() != 1
            || self.offer.outputs.len() != 1
            || !self.offer.transient.is_empty()
            || input.contract_address.is_some()
            || output.coin_com != self.commitment
            || output.contract_address.as_deref() != Some(&self.address)
            || output.ciphertext.is_some()
        {
            return Err(HostFailure);
        }
        Ok(())
    }
}

impl DevelopmentFunding<'_> {
    /// Bind one mint-funded contract-owned output from the development chain's
    /// current Zswap state. The caller approves the complete transaction before sealing.
    pub async fn bind_minted_shielded_receive(
        self,
        target: &ContractOperationTarget,
        current: &CurrentStateContext,
        inputs: BTreeMap<String, Value>,
        coin: &Info,
        parameters: &TrustedParameters,
        cache: &ProofCache,
        signer: &impl SigningAdapter,
        rng: StdRng,
    ) -> Result<BoundTransaction> {
        self.bind_minted_shielded_receive_with_binding(
            target, current, inputs, coin, parameters, cache, signer, rng,
        )
        .await
        .map(|(bound, _)| bound)
    }

    /// Mint one shielded coin directly to a wallet key and bind its exact output.
    pub async fn bind_minted_shielded_wallet(
        self,
        target: &ContractOperationTarget,
        current: &CurrentStateContext,
        inputs: BTreeMap<String, Value>,
        coin: &Info,
        recipient: PublicKey,
        recipient_encryption_key: encryption::PublicKey,
        parameters: &TrustedParameters,
        cache: &ProofCache,
        signer: &impl SigningAdapter,
        rng: StdRng,
    ) -> Result<BoundTransaction> {
        self.bind_minted_shielded_wallet_with_binding(
            target,
            current,
            inputs,
            coin,
            recipient,
            recipient_encryption_key,
            parameters,
            cache,
            signer,
            rng,
        )
        .await
        .map(|(bound, _)| bound)
    }

    pub(crate) async fn bind_minted_shielded_wallet_with_binding(
        mut self,
        target: &ContractOperationTarget,
        current: &CurrentStateContext,
        inputs: BTreeMap<String, Value>,
        coin: &Info,
        recipient: PublicKey,
        recipient_encryption_key: encryption::PublicKey,
        parameters: &TrustedParameters,
        cache: &ProofCache,
        signer: &impl SigningAdapter,
        mut rng: StdRng,
    ) -> Result<(BoundTransaction, ContractStateBinding)> {
        check(inputs.len() == 4, Error::State)?;
        let domain = HashOutput(read_witness_bytes32(&inputs, "domain")?);
        check(
            read_witness_bytes32(&inputs, "nonce")? == coin.nonce.0.0
                && read_witness_bytes32(&inputs, "recipient")? == recipient.0.0
                && read_witness_uint64(&inputs, "amount")?
                    == u64::try_from(coin.value).map_err(|_| Error::State)?,
            Error::State,
        )?;

        let policy = self.node.policy.clone();
        check(policy.genesis == DEVELOPMENT_GENESIS, Error::Policy)?;
        check(
            coin.value > 0 && coin.value <= u128::from(u64::MAX),
            Error::State,
        )?;
        let address_bytes = hex::decode(
            target
                .contract_address()
                .strip_prefix("0x")
                .unwrap_or(target.contract_address()),
        )
        .map_err(|_| Error::State)?;
        let address = ContractAddress(HashOutput(
            address_bytes.try_into().map_err(|_| Error::State)?,
        ));
        check(
            coin.type_ == address.custom_shielded_token_type(domain),
            Error::State,
        )?;

        let snapshot = self.node.sync()?;
        snapshot.validate(&policy).map_err(|_| Error::Network)?;
        check(policy == self.node.policy, Error::Policy)?;
        let mut current_rng = rng.split();
        let output = Output::<_, Db>::new(
            &mut current_rng,
            coin,
            Some(GUARANTEED_SEGMENT),
            &recipient,
            Some(recipient_encryption_key),
        )
        .map_err(|_| Error::State)?;
        let commitment = coin.commitment(&Recipient::User(recipient));
        check(output.coin_com == commitment, Error::State)?;
        let offer = Offer::new(vec![], vec![output], vec![]).ok_or(Error::State)?;
        let (_, indices) = snapshot
            .state
            .zswap
            .try_apply(&offer, None)
            .map_err(|_| Error::State)?;
        let index = *indices.get(&commitment).ok_or(Error::State)?;

        let prepared = PreparedProof::from_contract_witness_inputs_with_com_indices(
            target, current, inputs, indices, &mut rng,
        )
        .map_err(|_| Error::Proof)?;
        let proved = prepared
            .prove(
                &LocalProver::new(rng.split()),
                parameters,
                1_048_576,
                pending(),
            )
            .await
            .map_err(|_| Error::Proof)?;
        let binding = proved.contract_binding().ok_or(Error::State)?;
        let current_state = binding.current_state_bytes().ok_or(Error::State)?.to_vec();

        let mut provider = cache.provider.clone();
        provider.expected_data = zswap::ZSWAP_EXPECTED_FILES.to_vec();
        let resolver = ZswapResolver(provider);
        let randomness = offer.binding_randomness();
        let (_, offer) = offer
            .prove(
                builtin_zkir::LocalProvingProvider {
                    rng: rng.split(),
                    resolver: &resolver,
                    params: &resolver,
                },
                GUARANTEED_SEGMENT,
            )
            .await
            .map_err(|_| Error::Proof)?;
        self.wallet_shielded_mint = Some(BookedWalletMint {
            offer,
            randomness,
            domain,
            coin: *coin,
            recipient,
            address,
            commitment,
            index,
            current_state,
        });
        let expected = &self
            .wallet_shielded_mint
            .as_ref()
            .ok_or(Error::State)?
            .offer;
        let bound = BoundTransaction::prepare_shielded_receive(
            proved.native(),
            expected,
            policy,
            self.node,
            &self,
            signer,
        )
        .await
        .map_err(|_| Error::State)?;
        check(
            bound.expected_state() == binding.expected_state(),
            Error::State,
        )?;
        Ok((bound, binding.clone()))
    }

    /// Bind one wallet-owned input into one contract-owned Map coin.
    /// The caller builds the input with its wallet SDK. This method receives only the
    /// proof preimage, never wallet keys or wallet state.
    pub async fn bind_wallet_shielded_receive(
        mut self,
        target: &ContractOperationTarget,
        current: &CurrentStateContext,
        inputs: BTreeMap<String, Value>,
        coin: &Info,
        input: Input<ProofPreimage, Db>,
        parameters: &TrustedParameters,
        cache: &ProofCache,
        signer: &impl SigningAdapter,
        mut rng: StdRng,
    ) -> Result<BoundTransaction> {
        let policy = self.node.policy.clone();
        check(policy.genesis == DEVELOPMENT_GENESIS, Error::Policy)?;
        check(
            coin.value > 0 && coin.value <= i128::MAX as u128,
            Error::State,
        )?;
        check(input.contract_address.is_none(), Error::State)?;
        check(input.segment() == Some(GUARANTEED_SEGMENT), Error::State)?;

        let input_delta = input.delta();
        let bytes = hex::decode(
            target
                .contract_address()
                .strip_prefix("0x")
                .unwrap_or(target.contract_address()),
        )
        .map_err(|_| Error::State)?;
        let address = ContractAddress(HashOutput(bytes.try_into().map_err(|_| Error::State)?));
        let snapshot = self.node.sync()?;
        snapshot.validate(&policy).map_err(|_| Error::Network)?;
        check(policy == self.node.policy, Error::Policy)?;

        let output =
            Output::<_, Db>::new_contract_owned(&mut rng, coin, Some(GUARANTEED_SEGMENT), address)
                .map_err(|_| Error::State)?;
        let output_delta = output.delta();
        check(
            input_delta.token_type == output_delta.token_type
                && input_delta.value.checked_neg() == Some(output_delta.value),
            Error::State,
        )?;
        let commitment = output.coin_com;
        let offer = Offer::new(vec![input], vec![output], vec![]).ok_or(Error::State)?;
        let (_, indices) = snapshot
            .state
            .zswap
            .try_apply(&offer, None)
            .map_err(|_| Error::State)?;
        let index = *indices.get(&commitment).ok_or(Error::State)?;

        let prepared = PreparedProof::from_contract_witness_inputs_with_com_indices(
            target, current, inputs, indices, &mut rng,
        )
        .map_err(|_| Error::Proof)?;
        let proved = prepared
            .prove(
                &LocalProver::new(rng.split()),
                parameters,
                1_048_576,
                pending(),
            )
            .await
            .map_err(|_| Error::Proof)?;
        let binding = proved.contract_binding().ok_or(Error::State)?;
        let current_state = binding.current_state_bytes().ok_or(Error::State)?.to_vec();

        let mut provider = cache.provider.clone();
        provider.expected_data = zswap::ZSWAP_EXPECTED_FILES.to_vec();
        let resolver = ZswapResolver(provider);
        let randomness = offer.binding_randomness();
        let (_, offer) = offer
            .prove(
                builtin_zkir::LocalProvingProvider {
                    rng: rng.split(),
                    resolver: &resolver,
                    params: &resolver,
                },
                GUARANTEED_SEGMENT,
            )
            .await
            .map_err(|_| Error::Proof)?;
        self.wallet_shielded_receive = Some(BookedWalletOffer {
            offer,
            randomness,
            address,
            commitment,
            index,
            current_state,
        });
        let expected = &self
            .wallet_shielded_receive
            .as_ref()
            .ok_or(Error::State)?
            .offer;
        let bound = BoundTransaction::prepare_wallet_shielded_receive(
            proved.native(),
            expected,
            policy,
            self.node,
            &self,
            signer,
        )
        .await
        .map_err(|_| Error::State)?;
        check(
            bound.expected_state() == binding.expected_state(),
            Error::State,
        )?;
        Ok(bound)
    }

    pub(crate) async fn bind_minted_shielded_receive_with_binding(
        mut self,
        target: &ContractOperationTarget,
        current: &CurrentStateContext,
        inputs: BTreeMap<String, Value>,
        coin: &Info,
        parameters: &TrustedParameters,
        cache: &ProofCache,
        signer: &impl SigningAdapter,
        mut rng: StdRng,
    ) -> Result<(BoundTransaction, ContractStateBinding)> {
        let policy = self.node.policy.clone();
        check(policy.genesis == DEVELOPMENT_GENESIS, Error::Policy)?;
        check(
            coin.value > 0 && coin.value <= u128::from(u64::MAX),
            Error::State,
        )?;
        let bytes = hex::decode(target.contract_address()).map_err(|_| Error::State)?;
        let address = ContractAddress(HashOutput(bytes.try_into().map_err(|_| Error::State)?));
        let snapshot = self.node.sync()?;
        snapshot.validate(&policy).map_err(|_| Error::Network)?;
        let output =
            Output::<_, Db>::new_contract_owned(&mut rng, coin, Some(GUARANTEED_SEGMENT), address)
                .map_err(|_| Error::State)?;
        let commitment = output.coin_com;
        let offer = Offer::new(vec![], vec![output], vec![]).ok_or(Error::State)?;
        let (_, indices) = snapshot
            .state
            .zswap
            .try_apply(&offer, None)
            .map_err(|_| Error::State)?;
        let index = *indices.get(&commitment).ok_or(Error::State)?;
        let prepared = PreparedProof::from_contract_witness_inputs_with_com_indices(
            target, current, inputs, indices, &mut rng,
        )
        .map_err(|_| Error::State)?;
        let proved = prepared
            .prove(
                &LocalProver::new(rng.split()),
                parameters,
                1_048_576,
                pending(),
            )
            .await
            .map_err(|_| Error::Proof)?;
        let binding = proved.contract_binding().ok_or(Error::State)?;
        let current_state = binding.current_state_bytes().ok_or(Error::State)?.to_vec();

        let mut provider = cache.provider.clone();
        provider.expected_data = zswap::ZSWAP_EXPECTED_FILES.to_vec();
        let resolver = ZswapResolver(provider);
        let randomness = offer.binding_randomness();
        let (_, offer) = offer
            .prove(
                builtin_zkir::LocalProvingProvider {
                    rng: rng.split(),
                    resolver: &resolver,
                    params: &resolver,
                },
                GUARANTEED_SEGMENT,
            )
            .await
            .map_err(|_| Error::Proof)?;
        self.shielded_receive = Some(BookedOffer {
            offer,
            randomness,
            address,
            commitment,
            index,
            current_state,
        });
        let expected = &self.shielded_receive.as_ref().ok_or(Error::State)?.offer;
        let bound = BoundTransaction::prepare_shielded_receive(
            proved.native(),
            expected,
            policy,
            self.node,
            &self,
            signer,
        )
        .await
        .map_err(|_| Error::State)?;
        check(
            bound.expected_state() == binding.expected_state(),
            Error::State,
        )?;
        Ok((bound, binding.clone()))
    }
}

#[cfg(all(test, any(feature = "zkir-321", feature = "zkir-330")))]
mod tests {
    mod replay_identity;
    mod replay_journal;
    #[cfg(unix)]
    mod restored_node;

    use super::*;
    use crate::{
        Instruction,
        Plan,
        artifacts::{self, ContractBundleSet, Role},
        client::{
            ChainAdapter, ContractEvent, FinalizedReceipt, NetworkPolicy,
            PublicTransactionReference, Submission, SubmissionAttempt,
        },
        funding::{CONTRACT_SEGMENT, FeePolicy, SealedTransaction, UnsealedTransaction},
        localnet::{ExplicitSeal, Node, native_decode},
        proof::WitnessContractTarget,
        zkir::IrSource,
    };
    use anyhow::{Context, Result, ensure};
    use base_crypto::fab::AlignedValue;
    use coin_structure::transfer::{Recipient, SenderEvidence};
    use ledger::structure::Transaction;
    use onchain_runtime::state::{ContractState, StateValue};
    use parity_scale_codec::Decode;
    use rand::{SeedableRng, rngs::OsRng};
    use serde_json::json;
    use std::{
        borrow::Cow,
        env,
        fs::{self, OpenOptions},
        io::Write,
        path::Path,
        path::PathBuf,
        thread,
        time::{Duration, Instant},
    };
    use storage::{arena::Sp, storage::Map};
    use transient_crypto::{
        merkle_tree::MerkleTreeCollapsedUpdate,
        proofs::{Proof, Zkir},
    };
    use zswap::{Offer, keys::SecretKeys, local::State as WalletState};

    async fn finalize(node: &Node, bound: &BoundTransaction) -> Result<FinalizedReceipt> {
        let sent = node
            .submit(bound)
            .await
            .map_err(|_| anyhow::anyhow!("submit failed"))?;
        ensure!(sent != Submission::Rejected, "node rejected transaction");
        let deadline = Instant::now() + Duration::from_secs(60);
        loop {
            if let Some(receipt) = node.finalized_receipt(bound)? {
                bound.check_receipt(&receipt)?;
                return Ok(receipt);
            }
            ensure!(
                Instant::now() < deadline,
                "finalized receipt did not arrive"
            );
            thread::sleep(Duration::from_millis(500));
        }
    }

    fn replay_evidence_directory(deep_list_only: bool) -> Result<Option<PathBuf>> {
        let Some(requested) = env::var_os("NOCTIUM_RECEIPT_REPLAY_DIR") else {
            return Ok(None);
        };
        ensure!(
            deep_list_only,
            "receipt replay retention requires deep List mode"
        );
        let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).canonicalize()?;
        let project = manifest
            .parent()
            .context("Cargo manifest has no project root")?;
        let build = project.join("build");
        fs::create_dir_all(&build)?;
        let build = build.canonicalize()?;
        ensure!(
            build.starts_with(project),
            "build directory escapes the worktree"
        );
        let experiments = build.join("experiments");
        fs::create_dir_all(&experiments)?;
        let experiments = experiments.canonicalize()?;
        ensure!(
            experiments.starts_with(&build),
            "experiment directory escapes worktree build"
        );
        let requested = PathBuf::from(requested);
        let directory = if requested.is_absolute() {
            requested
        } else {
            project.join(requested)
        };
        let relative = directory
            .strip_prefix(&experiments)
            .context("receipt replay path must be inside build/experiments")?;
        ensure!(
            relative.components().count() == 1
                && matches!(
                    relative.components().next(),
                    Some(std::path::Component::Normal(_))
                ),
            "receipt replay path must name a new direct child of build/experiments"
        );
        fs::create_dir(&directory).context("create fresh receipt replay directory")?;
        let directory = directory.canonicalize()?;
        ensure!(
            directory.parent() == Some(experiments.as_path()),
            "receipt replay directory escapes build/experiments"
        );
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&directory, fs::Permissions::from_mode(0o700))?;
        }
        Ok(Some(directory))
    }

    fn retained_deployment_directory(
        deep_list_only: bool,
        fresh_run: Option<&Path>,
    ) -> Result<Option<PathBuf>> {
        let Some(requested) = env::var_os("NOCTIUM_RECEIPT_REPLAY_RESUME_DIR") else {
            return Ok(None);
        };
        ensure!(
            deep_list_only,
            "retained deployment resume requires deep List mode"
        );
        let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).canonicalize()?;
        let project = manifest
            .parent()
            .context("Cargo manifest has no project root")?;
        let experiments = project.join("build/experiments").canonicalize()?;
        ensure!(
            experiments.starts_with(project),
            "receipt replay experiments directory escapes the worktree"
        );
        let requested = PathBuf::from(requested);
        let directory = if requested.is_absolute() {
            requested
        } else {
            project.join(requested)
        };
        let directory = directory.canonicalize()?;
        ensure!(
            directory.parent() == Some(experiments.as_path()),
            "resume path must be a direct child of build/experiments"
        );
        ensure!(
            fresh_run != Some(directory.as_path()),
            "resume source and fresh evidence directory must differ"
        );
        let metadata = fs::symlink_metadata(&directory)?;
        ensure!(
            metadata.file_type().is_dir(),
            "resume path must be a regular directory"
        );
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            ensure!(
                metadata.permissions().mode() & 0o077 == 0,
                "resume directory permissions must exclude group and other access"
            );
        }
        let deployment = directory.join("deployment");
        let deployment_metadata = fs::symlink_metadata(&deployment)?;
        ensure!(
            deployment_metadata.file_type().is_dir(),
            "resume deployment path must be a regular directory"
        );
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            ensure!(
                deployment_metadata.permissions().mode() & 0o077 == 0,
                "resume deployment permissions must exclude group and other access"
            );
        }
        Ok(Some(directory))
    }

    fn read_private_replay_artifact(
        directory: &Path,
        name: &str,
        max_bytes: usize,
    ) -> Result<Vec<u8>> {
        let path = directory.join(name);
        let metadata = fs::symlink_metadata(&path)
            .with_context(|| format!("read retained replay artifact {name}"))?;
        ensure!(
            metadata.file_type().is_file() && metadata.len() <= max_bytes as u64,
            "retained replay artifact is not a bounded regular file"
        );
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            ensure!(
                metadata.permissions().mode() & 0o077 == 0,
                "retained replay artifact permissions must exclude group and other access"
            );
        }
        fs::read(path).map_err(Into::into)
    }

    fn resume_retained_deployment(
        target: WitnessContractTarget,
        node: &Node,
        policy: NetworkPolicy,
        source_directory: &Path,
        ttl: u64,
    ) -> Result<(WitnessContractTarget, BoundTransaction, FinalizedReceipt)> {
        let deployment_directory = source_directory.join("deployment");
        let transaction = read_private_replay_artifact(
            &deployment_directory,
            "sealed-transaction.bin",
            4 * 1024 * 1024,
        )?;
        let pre_state =
            read_private_replay_artifact(&deployment_directory, "pre-state.bin", 1024 * 1024)?;
        ensure!(pre_state.is_empty(), "deployment pre-state must be empty");
        let predicted_state = read_private_replay_artifact(
            &deployment_directory,
            "bound-predicted-state.bin",
            1024 * 1024,
        )?;
        let receipt_state =
            read_private_replay_artifact(&deployment_directory, "receipt-state.bin", 1024 * 1024)?;
        ensure!(
            predicted_state == receipt_state,
            "retained deployment receipt state differs from its bound prediction"
        );

        // The original run retained no host journal. Rebuild a read-only public reference from
        // its exact sealed deployment bytes, then require the node to return that finalized
        // transaction and state before restoring the authenticated target. This attempt stays
        // in memory and is never persisted or submitted.
        let reference =
            PublicTransactionReference::from_bytes(policy, &transaction, 0, &predicted_state)?;
        ensure!(
            reference.event() == ContractEvent::Deploy,
            "retained resume transaction is not a deployment"
        );
        let bound = reference.bound_view();
        let receipt = node
            .finalized_receipt(&bound)?
            .context("retained deployment is not finalized on the pinned node")?;
        bound.check_receipt(&receipt)?;
        receipt_block_hashes_match_node(node, &receipt)?;
        ensure!(
            receipt.contract_state == receipt_state,
            "node deployment receipt state differs from retained receipt state"
        );

        let mut runtime =
            replay_journal::runtime(&bound, "receipt-replay-deployment", "receipt-replay")?;
        let attempt = SubmissionAttempt::new(bound.clone(), bound.transaction_id(), &mut runtime)?;
        let target = target.restore_deployment(&attempt, ttl, &mut OsRng)?;
        ensure!(
            target.contract_address() == receipt.contract_address,
            "restored target address differs from its finalized deployment receipt"
        );
        Ok((target, bound, receipt))
    }

    fn write_private_artifact(directory: &Path, name: &str, bytes: &[u8]) -> Result<()> {
        let mut options = OpenOptions::new();
        options.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o600);
        }
        let path = directory.join(name);
        let mut file = options
            .open(&path)
            .with_context(|| format!("create {}", path.display()))?;
        file.write_all(bytes)?;
        file.sync_all()?;
        Ok(())
    }

    fn retained_network_policy(policy: &NetworkPolicy) -> serde_json::Value {
        serde_json::json!({
            "networkId": policy.network_id,
            "genesis": policy.genesis,
            "specVersion": policy.spec_version,
            "transactionVersion": policy.transaction_version,
            "profile": policy.profile,
            "maxDust": policy.max_dust.to_string()
        })
    }

    fn replay_manifest_bytes(
        policy: &NetworkPolicy,
        steps: &[Value],
        replay: &Value,
    ) -> Result<Vec<u8>> {
        Ok(serde_json::to_vec_pretty(&json!({
            "schemaVersion": 1,
            "scope": "funded two-call receipt and cold charged-state replay",
            "chainPolicy": retained_network_policy(policy),
            "receiptSteps": steps,
            "freshReplay": replay
        }))?)
    }

    #[test]
    #[ignore = "offline four-parent receipt manifest qualification"]
    fn replay_manifest_retains_full_dust_limit() -> Result<()> {
        // The funded run uses 10^22, above serde_json::Value's u64 range. Exercise
        // the final writer without repeating any of the four submissions.
        for max_dust in [10u128.pow(22), u128::MAX] {
            let policy = NetworkPolicy {
                network_id: "undeployed".into(),
                genesis: DEVELOPMENT_GENESIS.into(),
                spec_version: 2_001_100,
                transaction_version: 4,
                profile: crate::profile::NAME.into(),
                max_dust,
            };
            let steps = ["deploy", "initialize", "first", "second"].map(
                |step| json!({"step": step, "networkPolicy": retained_network_policy(&policy)}),
            );
            let replay = json!({"replayedFromGenesis": true});
            let bytes = replay_manifest_bytes(&policy, &steps, &replay)?;
            let report: Value = serde_json::from_slice(&bytes)?;
            assert_eq!(report["chainPolicy"]["maxDust"], max_dust.to_string());
            assert_eq!(report["chainPolicy"], steps[0]["networkPolicy"]);
            assert_eq!(report["receiptSteps"], json!(steps));
            assert_eq!(report["freshReplay"], replay);
        }
        Ok(())
    }

    fn retain_receipt_step(
        root: &Path,
        name: &str,
        bound: &BoundTransaction,
        pre_state: &[u8],
        receipt: &FinalizedReceipt,
        node: &Node,
        journal: Option<&Value>,
    ) -> Result<serde_json::Value> {
        bound.check_receipt(receipt)?;
        let directory = root.join(name);
        fs::create_dir(&directory)?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&directory, fs::Permissions::from_mode(0o700))?;
        }

        let transaction = bound.bytes();
        let expected_state = bound.expected_state();
        write_private_artifact(&directory, "sealed-transaction.bin", transaction)?;
        write_private_artifact(&directory, "pre-state.bin", pre_state)?;
        write_private_artifact(&directory, "bound-predicted-state.bin", expected_state)?;
        write_private_artifact(&directory, "receipt-state.bin", &receipt.contract_state)?;

        let (runtime_code_hash, metadata_sha256) = node.runtime_fingerprint();
        let secondary_state_sha256 = receipt
            .secondary_states
            .iter()
            .map(|(address, state)| (address.clone(), artifacts::digest(state)))
            .collect::<BTreeMap<_, _>>();
        let network_policy = retained_network_policy(bound.policy());
        let observation = replay_identity::check(node, bound, receipt, name)?;
        let mut record = serde_json::json!({
            "schemaVersion": 1,
            "step": name,
            "verifiedObservation": observation,
            "networkPolicy": network_policy,
            "chain": receipt.chain,
            "runtimeCodeHash": runtime_code_hash,
            "metadataSha256": metadata_sha256,
            "transactionId": receipt.transaction_id,
            "intentId": receipt.intent_id,
            "contractAddress": receipt.contract_address,
            "event": receipt.event,
            "inclusion": {
                "height": receipt.height,
                "blockHash": receipt.block_hash,
                "extrinsicHash": receipt.extrinsic_hash,
                "extrinsicIndex": receipt.extrinsic_index
            },
            "finalization": {
                "height": receipt.finalized_height,
                "blockHash": receipt.finalized_hash
            },
            "files": {
                "sealedTransaction": {"name": "sealed-transaction.bin", "bytes": transaction.len(), "sha256": artifacts::digest(transaction)},
                "preState": {"name": "pre-state.bin", "bytes": pre_state.len(), "sha256": artifacts::digest(pre_state)},
                "boundPredictedState": {"name": "bound-predicted-state.bin", "bytes": expected_state.len(), "sha256": artifacts::digest(expected_state)},
                "receiptState": {"name": "receipt-state.bin", "bytes": receipt.contract_state.len(), "sha256": artifacts::digest(&receipt.contract_state)},
                "secondaryStates": secondary_state_sha256
            }
        });
        if let Some(journal) = journal {
            record["clientJournal"] = journal.clone();
        }
        write_private_artifact(
            &directory,
            "receipt.json",
            &serde_json::to_vec_pretty(&record)?,
        )?;
        Ok(record)
    }

    fn receipt_block_hashes_match_node(node: &Node, receipt: &FinalizedReceipt) -> Result<()> {
        let block_hash = |height| -> Result<String> {
            let value = node.rpc.call("chain_getBlockHash", json!([height]))?;
            let value = value
                .as_str()
                .context("node block hash RPC did not return text")?;
            let bytes = hex::decode(value.strip_prefix("0x").unwrap_or(value))?;
            ensure!(bytes.len() == 32, "node returned a malformed block hash");
            Ok(hex::encode(bytes))
        };
        ensure!(
            receipt.block_hash == block_hash(receipt.height)?,
            "receipt inclusion hash differs from the node's block at that height"
        );
        ensure!(
            receipt.finalized_hash == block_hash(receipt.finalized_height)?,
            "receipt finalization hash differs from the node's block at that height"
        );
        Ok(())
    }

    fn reject_altered_receipts(
        node: &Node,
        bound: &BoundTransaction,
        receipt: &FinalizedReceipt,
    ) -> Result<Value> {
        receipt_block_hashes_match_node(node, receipt)?;
        let mut changed_transaction = receipt.clone();
        changed_transaction.transaction_id = "0".repeat(64);
        ensure!(
            bound.check_receipt(&changed_transaction).is_err(),
            "receipt accepted a changed transaction id"
        );

        let mut changed_inclusion = receipt.clone();
        let mut inclusion = hex::decode(&changed_inclusion.block_hash)?;
        inclusion[0] ^= 1;
        changed_inclusion.block_hash = hex::encode(inclusion);
        ensure!(
            receipt_block_hashes_match_node(node, &changed_inclusion).is_err(),
            "node block identity check accepted a changed inclusion hash"
        );

        let mut changed_finality = receipt.clone();
        let mut finalized = hex::decode(&changed_finality.finalized_hash)?;
        finalized[0] ^= 1;
        changed_finality.finalized_hash = hex::encode(finalized);
        ensure!(
            receipt_block_hashes_match_node(node, &changed_finality).is_err(),
            "node block identity check accepted a changed finalized hash"
        );

        let mut changed_state = receipt.clone();
        ensure!(
            !changed_state.contract_state.is_empty(),
            "receipt state is unexpectedly empty"
        );
        changed_state.contract_state[0] ^= 1;
        ensure!(
            bound.check_receipt(&changed_state).is_err(),
            "receipt accepted a changed charged state"
        );
        Ok(json!(["transactionId", "inclusionBlock", "finalizationBlock", "chargedState"]))
    }

    fn assert_zswap_leaf(
        snapshot: &Snapshot,
        index: u64,
        commitment: &[u8; 32],
        owner: &ContractAddress,
    ) -> Result<()> {
        let leaf = snapshot
            .state
            .zswap
            .coin_coms
            .index(index)
            .context("finalized Zswap output leaf missing")?;
        ensure!(
            leaf.0.0 == *commitment && leaf.1.as_deref() == Some(owner),
            "finalized Zswap leaf identity differs"
        );
        Ok(())
    }

    fn offer_from_bound(bound: &BoundTransaction) -> Result<Offer<Proof, Db>> {
        let sealed: SealedTransaction = serialize::tagged_deserialize(bound.bytes())?;
        let Transaction::Standard(transaction) = sealed else {
            anyhow::bail!("expected a standard transaction")
        };
        transaction
            .guaranteed_coins
            .as_deref()
            .cloned()
            .context("missing guaranteed shielded offer")
    }

    fn assert_group_coin_map_path(
        value: &StateValue,
        group: &AlignedValue,
        repeated_group_maps: usize,
        expected_leaf: Option<(&AlignedValue, &AlignedValue)>,
    ) -> Result<()> {
        use anyhow::ensure;

        let mut current = (*value).clone();
        for _ in 0..repeated_group_maps {
            let StateValue::Map(groups) = &current else {
                anyhow::bail!("expected an intermediate qualified coin Map");
            };
            ensure!(groups.size() == 1, "intermediate qualified coin Map is not singular");
            let Some(next) = groups.get(group) else {
                anyhow::bail!("intermediate Map is missing its repeated group key");
            };
            current = (*next).clone();
        }
        let StateValue::Map(coins) = &current else {
            anyhow::bail!("expected qualified coin leaf Map");
        };
        if let Some((map_key, qualified)) = expected_leaf {
            ensure!(
                coins.size() == 1
                    && coins.get(map_key).as_deref()
                        == Some(&StateValue::Cell(Sp::new(qualified.clone()))),
                "qualified coin leaf does not match the expected coin under its key"
            );
        } else {
            ensure!(coins.size() == 0, "qualified coin leaf is not empty");
        }
        Ok(())
    }

    fn assert_group_coin_set_path(
        value: &StateValue,
        group: &AlignedValue,
        repeated_group_maps: usize,
        expected_members: &[AlignedValue],
    ) -> Result<()> {
        use anyhow::ensure;

        let mut current = (*value).clone();
        for _ in 0..repeated_group_maps {
            let StateValue::Map(groups) = &current else {
                anyhow::bail!("expected an intermediate qualified coin Set Map");
            };
            ensure!(
                groups.size() == 1,
                "intermediate qualified coin Set Map is not singular"
            );
            let Some(next) = groups.get(group) else {
                anyhow::bail!("intermediate Set Map is missing its repeated group key");
            };
            current = (*next).clone();
        }
        let StateValue::Map(members) = &current else {
            anyhow::bail!("expected qualified coin Set leaf Map");
        };
        ensure!(
            members.size() == expected_members.len(),
            "qualified coin Set member count differs from finalized coins"
        );
        for member in expected_members {
            ensure!(
                matches!(members.get(member), Some(value) if matches!(*value, StateValue::Null)),
                "qualified coin Set is missing a finalized member"
            );
        }
        Ok(())
    }

    fn assert_nested_qualified_coin_owners_empty(
        state_bytes: &[u8],
        plan: &Plan,
        selected_owner: &[u8; 32],
        other_owner: &[u8; 32],
        deep_groups: Option<(&[u8; 32], &[u8; 32], usize)>,
    ) -> Result<()> {
        use anyhow::ensure;

        let state: ContractState<Db> = native_decode(state_bytes)?;
        let StateValue::Array(slots) = state.data.get_ref() else {
            anyhow::bail!("expected initialized nested collection state slots");
        };
        let slot = |name: &str| {
            plan.state
                .iter()
                .position(|declaration| declaration.name == name)
                .with_context(|| format!("{name} state slot missing from plan"))
        };
        let owners = [
            AlignedValue::from(*selected_owner),
            AlignedValue::from(*other_owner),
        ];
        let set_slot = slot("coinSets")?;
        let Some(StateValue::Map(set_owners)) = slots.get(set_slot) else {
            anyhow::bail!("expected initialized owner Set map");
        };
        ensure!(
            set_owners.size() == 2,
            "initializer did not create both Set owners"
        );
        for owner in &owners {
            let Some(set) = set_owners.get(owner) else {
                anyhow::bail!("initializer omitted a Set owner");
            };
            let StateValue::Map(members) = &*set else {
                anyhow::bail!("expected initialized owner Set");
            };
            ensure!(members.size() == 0, "initialized owner Set is not empty");
        }

        let list_slot = slot("coinLists")?;
        let Some(StateValue::Map(list_owners)) = slots.get(list_slot) else {
            anyhow::bail!("expected initialized owner List map");
        };
        ensure!(
            list_owners.size() == 2,
            "initializer did not create both List owners"
        );
        for owner in &owners {
            let Some(list) = list_owners.get(owner) else {
                anyhow::bail!("initializer omitted a List owner");
            };
            let StateValue::Array(list) = &*list else {
                anyhow::bail!("expected initialized owner List");
            };
            ensure!(
                list.len() == 3
                    && matches!(list.get(0), Some(StateValue::Null))
                    && matches!(list.get(1), Some(StateValue::Null))
                    && matches!(list.get(2), Some(StateValue::Cell(length)) if **length == AlignedValue::from(0u64)),
                "initialized owner List is not empty"
            );
        }

        if let Some(deep_list_slot) = plan
            .state
            .iter()
            .position(|declaration| declaration.name == "deepCoinLists")
        {
            let Some((selected_group, other_group, _)) = deep_groups else {
                anyhow::bail!("deepCoinLists requires the selected and sibling groups");
            };
            assert_two_parent_coin_lists(
                slots.get(deep_list_slot).context("deepCoinLists state slot missing")?,
                selected_owner,
                other_owner,
                selected_group,
                other_group,
                &[],
            )?;
        }

        let root_map_slot = slot("rootCoinMap")?;
        let Some(StateValue::Map(root_coins)) = slots.get(root_map_slot) else {
            anyhow::bail!("expected initialized root qualified coin Map");
        };
        ensure!(root_coins.size() == 0, "initialized root coin Map is not empty");

        let coin_maps_slot = slot("coinMaps")?;
        let Some(StateValue::Map(coin_map_owners)) = slots.get(coin_maps_slot) else {
            anyhow::bail!("expected initialized owner-keyed qualified coin Map");
        };
        ensure!(
            coin_map_owners.size() == 2,
            "initializer did not create both qualified coin Map owners"
        );
        for owner in &owners {
            let Some(coins) = coin_map_owners.get(owner) else {
                anyhow::bail!("initializer omitted a qualified coin Map owner");
            };
            let StateValue::Map(coins) = &*coins else {
                anyhow::bail!("expected initialized owner qualified coin Map");
            };
            if let Some((selected_group, other_group, map_parent_count)) = deep_groups {
                let groups = [
                    AlignedValue::from(*selected_group),
                    AlignedValue::from(*other_group),
                ];
                ensure!(coins.size() == groups.len(), "initializer group count differs");
                for group in &groups {
                    let Some(group_coins) = coins.get(group) else {
                        anyhow::bail!("initializer omitted a qualified coin Map group");
                    };
                    assert_group_coin_map_path(
                        &*group_coins,
                        group,
                        map_parent_count - 2,
                        None,
                    )?;
                }
            } else {
                ensure!(coins.size() == 0, "initialized owner coin Map is not empty");
            }
        }
        Ok(())
    }

    fn assert_nested_qualified_coin_collections(
        state_bytes: &[u8],
        plan: &Plan,
        selected_owner: &[u8; 32],
        other_owner: &[u8; 32],
        map_key: &[u8; 32],
        deep_groups: Option<(&[u8; 32], &[u8; 32], usize)>,
        newest_first: &[(&Info, u64)],
    ) -> Result<()> {
        use anyhow::ensure;

        ensure!(!newest_first.is_empty(), "expected at least one nested coin");
        let state: ContractState<Db> = native_decode(state_bytes)?;
        let StateValue::Array(slots) = state.data.get_ref() else {
            anyhow::bail!("expected initialized nested collection state slots");
        };
        let slot = |name: &str| {
            plan.state
                .iter()
                .position(|declaration| declaration.name == name)
                .with_context(|| format!("{name} state slot missing from plan"))
        };
        let selected_key = AlignedValue::from(*selected_owner);
        let other_key = AlignedValue::from(*other_owner);
        let map_key = AlignedValue::from(*map_key);
        let qualified = newest_first
            .iter()
            .map(|(coin, index)| AlignedValue::from(coin.qualify(*index)))
            .collect::<Vec<_>>();
        for coin in &qualified {
            ensure!(
                coin.alignment.fits(&coin.value),
                "qualified coin does not fit its Map key alignment"
            );
        }

        let pot_slot = slot("pot")?;
        let Some(StateValue::Map(pot)) = slots.get(pot_slot) else {
            anyhow::bail!("expected finalized pot Map");
        };
        ensure!(pot.size() == newest_first.len(), "pot coin count differs");
        for ((coin, _), qualified) in newest_first.iter().zip(&qualified) {
            ensure!(
                pot.get(&AlignedValue::from(coin.nonce)).as_deref()
                    == Some(&StateValue::Cell(Sp::new(qualified.clone()))),
                "pot is missing a qualified coin by nonce"
            );
        }

        let root_map_slot = slot("rootCoinMap")?;
        let Some(StateValue::Map(root_coins)) = slots.get(root_map_slot) else {
            anyhow::bail!("expected finalized root qualified coin Map");
        };
        ensure!(
            root_coins.size() == 1
                && root_coins.get(&map_key).as_deref()
                    == Some(&StateValue::Cell(Sp::new(qualified[0].clone()))),
            "root Map does not contain the newest coin under the original key"
        );

        let coin_maps_slot = slot("coinMaps")?;
        let Some(StateValue::Map(coin_map_owners)) = slots.get(coin_maps_slot) else {
            anyhow::bail!("expected owner-keyed finalized qualified coin Map");
        };
        ensure!(coin_map_owners.size() == 2, "qualified coin Map owner buckets differ");
        if let Some((selected_group, other_group, map_parent_count)) = deep_groups {
            let selected_group = AlignedValue::from(*selected_group);
            let other_group = AlignedValue::from(*other_group);
            let repeated_group_maps = map_parent_count - 2;
            let Some(selected_owner_groups) = coin_map_owners.get(&selected_key) else {
                anyhow::bail!("selected owner is missing from the qualified coin Map");
            };
            let StateValue::Map(selected_owner_groups) = &*selected_owner_groups else {
                anyhow::bail!("expected selected owner's group Map");
            };
            ensure!(selected_owner_groups.size() == 2, "selected owner group count differs");
            let Some(selected_coins) = selected_owner_groups.get(&selected_group) else {
                anyhow::bail!("selected group is missing from the qualified coin Map");
            };
            assert_group_coin_map_path(
                &*selected_coins,
                &selected_group,
                repeated_group_maps,
                Some((&map_key, &qualified[0])),
            )?;
            let Some(sibling_coins) = selected_owner_groups.get(&other_group) else {
                anyhow::bail!("sibling group is missing from the qualified coin Map");
            };
            assert_group_coin_map_path(
                &*sibling_coins,
                &other_group,
                repeated_group_maps,
                None,
            )?;

            let Some(other_owner_groups) = coin_map_owners.get(&other_key) else {
                anyhow::bail!("other owner is missing from the qualified coin Map");
            };
            let StateValue::Map(other_owner_groups) = &*other_owner_groups else {
                anyhow::bail!("expected other owner's group Map");
            };
            ensure!(other_owner_groups.size() == 2, "other owner group count differs");
            for group in [&selected_group, &other_group] {
                let Some(group_coins) = other_owner_groups.get(group) else {
                    anyhow::bail!("other owner is missing a qualified coin Map group");
                };
                assert_group_coin_map_path(&*group_coins, group, repeated_group_maps, None)?;
            }
        } else {
            let Some(selected_coin_map) = coin_map_owners.get(&selected_key) else {
                anyhow::bail!("selected owner is missing from the qualified coin Map");
            };
            let StateValue::Map(selected_coins) = &*selected_coin_map else {
                anyhow::bail!("expected selected owner's qualified coin Map");
            };
            ensure!(
                selected_coins.size() == 1
                    && selected_coins.get(&map_key).as_deref()
                        == Some(&StateValue::Cell(Sp::new(qualified[0].clone()))),
                "selected owner Map does not contain the newest coin under the original key"
            );
            let Some(other_coin_map) = coin_map_owners.get(&other_key) else {
                anyhow::bail!("other owner is missing from the qualified coin Map");
            };
            let StateValue::Map(other_coins) = &*other_coin_map else {
                anyhow::bail!("expected other owner's qualified coin Map");
            };
            ensure!(other_coins.size() == 0, "replacement leaked into other owner Map");
        }

        let set_slot = slot("coinSets")?;
        let Some(StateValue::Map(set_owners)) = slots.get(set_slot) else {
            anyhow::bail!("expected owner-keyed qualified coin Set");
        };
        ensure!(set_owners.size() == 2, "qualified coin Set owner buckets differ");
        let Some(selected_set) = set_owners.get(&selected_key) else {
            anyhow::bail!("selected owner is missing from the qualified coin Set");
        };
        let StateValue::Map(selected_members) = &*selected_set else {
            anyhow::bail!("expected selected owner's qualified coin Set");
        };
        ensure!(
            selected_members.size() == newest_first.len(),
            "selected owner Set coin count differs"
        );
        for qualified in &qualified {
            ensure!(
                matches!(selected_members.get(qualified), Some(marker) if matches!(*marker, StateValue::Null)),
                "selected owner Set is missing a qualified coin"
            );
        }
        let Some(other_set) = set_owners.get(&other_key) else {
            anyhow::bail!("other owner is missing from the qualified coin Set");
        };
        let StateValue::Map(other_members) = &*other_set else {
            anyhow::bail!("expected other owner's qualified coin Set");
        };
        ensure!(other_members.size() == 0, "replacement leaked into other owner Set");

        let list_slot = slot("coinLists")?;
        let Some(StateValue::Map(list_owners)) = slots.get(list_slot) else {
            anyhow::bail!("expected owner-keyed qualified coin List");
        };
        ensure!(list_owners.size() == 2, "qualified coin List owner buckets differ");
        let Some(selected_list) = list_owners.get(&selected_key) else {
            anyhow::bail!("selected owner is missing from the qualified coin List");
        };
        let StateValue::Array(coin_list) = &*selected_list else {
            anyhow::bail!("expected selected owner's qualified coin List");
        };
        let mut list_node = coin_list;
        for (index, expected) in qualified.iter().enumerate() {
            ensure!(
                list_node.len() == 3
                    && matches!(list_node.get(0), Some(StateValue::Cell(value)) if **value == *expected)
                    && matches!(list_node.get(2), Some(StateValue::Cell(length)) if **length == AlignedValue::from((qualified.len() - index) as u64)),
                "selected List order or length differs from finalized coins"
            );
            if index + 1 < qualified.len() {
                let Some(StateValue::Array(tail)) = list_node.get(1) else {
                    anyhow::bail!("expected selected qualified coin List tail");
                };
                list_node = tail;
            } else {
                ensure!(
                    matches!(list_node.get(1), Some(StateValue::Array(empty)) if empty.len() == 3
                        && matches!(empty.get(0), Some(StateValue::Null))
                        && matches!(empty.get(1), Some(StateValue::Null))
                        && matches!(empty.get(2), Some(StateValue::Cell(length)) if **length == AlignedValue::from(0u64))),
                    "selected List does not end in an empty tail"
                );
            }
        }
        let Some(other_list) = list_owners.get(&other_key) else {
            anyhow::bail!("other owner is missing from the qualified coin List");
        };
        let StateValue::Array(other_list) = &*other_list else {
            anyhow::bail!("expected other owner's qualified coin List");
        };
        ensure!(
            other_list.len() == 3
                && matches!(other_list.get(0), Some(StateValue::Null))
                && matches!(other_list.get(1), Some(StateValue::Null))
                && matches!(other_list.get(2), Some(StateValue::Cell(length)) if **length == AlignedValue::from(0u64)),
            "replacement leaked into other owner List"
        );

        if let Some(deep_list_slot) = plan
            .state
            .iter()
            .position(|declaration| declaration.name == "deepCoinLists")
        {
            let Some((selected_group, other_group, _)) = deep_groups else {
                anyhow::bail!("deepCoinLists requires the selected and sibling groups");
            };
            assert_two_parent_coin_lists(
                slots.get(deep_list_slot).context("deepCoinLists state slot missing")?,
                selected_owner,
                other_owner,
                selected_group,
                other_group,
                &qualified,
            )?;
        }

        Ok(())
    }

    fn assert_five_parent_coin_sets(
        value: &StateValue<Db>,
        selected_owner: &[u8; 32],
        other_owner: &[u8; 32],
        selected_group: &[u8; 32],
        other_group: &[u8; 32],
        selected_members: &[AlignedValue],
    ) -> Result<()> {
        use anyhow::ensure;

        let StateValue::Map(owners) = value else {
            anyhow::bail!("expected five-parent qualified coin Set owner Map");
        };
        ensure!(owners.size() == 2, "five-parent Set owner buckets differ");
        let owner_paths = [
            (AlignedValue::from(*selected_owner), true),
            (AlignedValue::from(*other_owner), false),
        ];
        let group_paths = [
            (AlignedValue::from(*selected_group), true),
            (AlignedValue::from(*other_group), false),
        ];
        for (owner_key, is_selected_owner) in owner_paths {
            let Some(groups) = owners.get(&owner_key) else {
                anyhow::bail!("five-parent Set owner path is missing");
            };
            let StateValue::Map(groups) = &*groups else {
                anyhow::bail!("expected five-parent Set group Map");
            };
            ensure!(groups.size() == 2, "five-parent Set group count differs");
            for (group_key, is_selected_group) in &group_paths {
                let Some(set_path) = groups.get(group_key) else {
                    anyhow::bail!("five-parent Set group path is missing");
                };
                let expected = if is_selected_owner && *is_selected_group {
                    selected_members
                } else {
                    &[]
                };
                // The owner and first group key are already selected. Three
                // repeated group Maps lead to the qualified Set itself.
                assert_group_coin_set_path(&set_path, group_key, 3, expected)?;
            }
        }
        Ok(())
    }

    fn assert_five_parent_coin_set_state(
        state_bytes: &[u8],
        plan: &Plan,
        selected_owner: &[u8; 32],
        other_owner: &[u8; 32],
        selected_group: &[u8; 32],
        other_group: &[u8; 32],
        selected_members: &[AlignedValue],
    ) -> Result<()> {
        let state: ContractState<Db> = native_decode(state_bytes)?;
        let StateValue::Array(slots) = state.data.get_ref() else {
            anyhow::bail!("expected five-parent Set state slots");
        };
        let slot = plan
            .state
            .iter()
            .position(|declaration| declaration.name == "deepCoinSets")
            .context("deepCoinSets state slot missing from plan")?;
        let value = slots
            .get(slot)
            .context("deepCoinSets state slot missing from contract state")?;
        assert_five_parent_coin_sets(
            value,
            selected_owner,
            other_owner,
            selected_group,
            other_group,
            selected_members,
        )
    }

    fn assert_fourteen_parent_coin_sets(
        value: &StateValue<Db>,
        selected_owner: &[u8; 32],
        selected_group: &[u8; 32],
        other_group: &[u8; 32],
        selected_members: &[AlignedValue],
    ) -> Result<()> {
        use anyhow::ensure;

        let StateValue::Map(owners) = value else {
            anyhow::bail!("expected fourteen-parent qualified coin Set owner Map");
        };
        ensure!(owners.size() == 1, "fourteen-parent Set owner buckets differ");
        let owner_key = AlignedValue::from(*selected_owner);
        let Some(owner_groups) = owners.get(&owner_key) else {
            anyhow::bail!("fourteen-parent Set selected owner path is missing");
        };
        let group_key = AlignedValue::from(*selected_group);
        let mut current = (*owner_groups).clone();
        for _ in 0..12 {
            let StateValue::Map(groups) = &current else {
                anyhow::bail!("expected an intermediate fourteen-parent Set Map");
            };
            ensure!(
                groups.size() == 1,
                "intermediate fourteen-parent Set Map is not singular"
            );
            let Some(next) = groups.get(&group_key) else {
                anyhow::bail!("fourteen-parent Set path is missing a repeated group key");
            };
            current = (*next).clone();
        }

        let StateValue::Map(leaves) = &current else {
            anyhow::bail!("expected fourteen-parent qualified coin Set leaf Map");
        };
        ensure!(leaves.size() == 2, "fourteen-parent Set leaf count differs");
        let Some(selected_set) = leaves.get(&group_key) else {
            anyhow::bail!("fourteen-parent Set selected leaf is missing");
        };
        let sibling_key = AlignedValue::from(*other_group);
        let Some(sibling_set) = leaves.get(&sibling_key) else {
            anyhow::bail!("fourteen-parent Set sibling leaf is missing");
        };
        assert_group_coin_set_path(&selected_set, &group_key, 0, selected_members)?;
        assert_group_coin_set_path(&sibling_set, &sibling_key, 0, &[])?;
        Ok(())
    }

    fn assert_fourteen_parent_coin_set_state(
        state_bytes: &[u8],
        plan: &Plan,
        selected_owner: &[u8; 32],
        selected_group: &[u8; 32],
        other_group: &[u8; 32],
        selected_members: &[AlignedValue],
    ) -> Result<()> {
        let state: ContractState<Db> = native_decode(state_bytes)?;
        let StateValue::Array(slots) = state.data.get_ref() else {
            anyhow::bail!("expected fourteen-parent Set state slots");
        };
        let slot = plan
            .state
            .iter()
            .position(|declaration| declaration.name == "deepCoinSets")
            .context("deepCoinSets state slot missing from plan")?;
        let value = slots
            .get(slot)
            .context("deepCoinSets state slot missing from contract state")?;
        assert_fourteen_parent_coin_sets(
            value,
            selected_owner,
            selected_group,
            other_group,
            selected_members,
        )
    }

    fn collect_deep_coin_set_path_lengths(
        instruction: &Instruction,
        slot: u32,
        lengths: &mut Vec<usize>,
    ) {
        match instruction {
            Instruction::Guarded { operation, .. } => {
                collect_deep_coin_set_path_lengths(operation, slot, lengths);
            }
            Instruction::InsertShieldedCoinSet {
                slot: operation_slot,
                keys,
                ..
            }
            | Instruction::InsertShieldedCoinSetTo {
                slot: operation_slot,
                keys,
                ..
            } if *operation_slot == slot => lengths.push(keys.len()),
            _ => {}
        }
    }

    fn deep_coin_set_path_key_count(plan: &Plan) -> Result<usize> {
        let slot = plan
            .state
            .iter()
            .position(|declaration| declaration.name == "deepCoinSets")
            .context("deepCoinSets state slot missing from plan")?;
        let slot = u32::try_from(slot).context("deepCoinSets state slot exceeds u32")?;
        let mut lengths = Vec::new();
        for instruction in &plan.operations {
            collect_deep_coin_set_path_lengths(instruction, slot, &mut lengths);
        }
        anyhow::ensure!(
            lengths.len() == 1,
            "deepCoinSets bundle must contain exactly one Set insertion"
        );
        Ok(lengths[0])
    }

    fn assert_four_parent_coin_lists(
        value: &StateValue<Db>,
        selected_owner: &[u8; 32],
        selected_group: &[u8; 32],
        other_group: &[u8; 32],
        selected_newest_first: &[AlignedValue],
    ) -> Result<()> {
        use anyhow::ensure;

        let StateValue::Map(owners) = value else {
            anyhow::bail!("expected four-parent qualified coin List owner Map");
        };
        ensure!(owners.size() == 1, "four-parent List owner bucket differs");
        let owner_key = AlignedValue::from(*selected_owner);
        let Some(owner_groups) = owners.get(&owner_key) else {
            anyhow::bail!("four-parent List selected owner path is missing");
        };
        let group_paths = [
            ([*selected_group, *selected_group, *selected_group], true),
            ([*selected_group, *selected_group, *other_group], false),
            ([*selected_group, *other_group, *selected_group], false),
            ([*other_group, *selected_group, *selected_group], false),
        ];
        for (path, selected) in group_paths {
            let expected = if selected { selected_newest_first } else { &[] };
            let mut current = (*owner_groups).clone();
            for group in path {
                let StateValue::Map(groups) = &current else {
                    anyhow::bail!("expected an intermediate four-parent List Map");
                };
                let group_key = AlignedValue::from(group);
                let Some(next) = groups.get(&group_key) else {
                    anyhow::bail!("four-parent List path is missing an initialized group");
                };
                current = (*next).clone();
            }
            assert_qualified_coin_list(&current, expected)?;
        }
        Ok(())
    }

    fn assert_four_parent_coin_list_state(
        state_bytes: &[u8],
        plan: &Plan,
        selected_owner: &[u8; 32],
        selected_group: &[u8; 32],
        other_group: &[u8; 32],
        selected_newest_first: &[AlignedValue],
    ) -> Result<()> {
        let state: ContractState<Db> = native_decode(state_bytes)?;
        let StateValue::Array(slots) = state.data.get_ref() else {
            anyhow::bail!("expected four-parent List state slots");
        };
        let slot = plan
            .state
            .iter()
            .position(|declaration| declaration.name == "deepCoinLists")
            .context("deepCoinLists state slot missing from plan")?;
        let value = slots
            .get(slot)
            .context("deepCoinLists state slot missing from contract state")?;
        assert_four_parent_coin_lists(
            value,
            selected_owner,
            selected_group,
            other_group,
            selected_newest_first,
        )
    }

    fn assert_two_parent_coin_lists(
        value: &StateValue<Db>,
        selected_owner: &[u8; 32],
        other_owner: &[u8; 32],
        selected_group: &[u8; 32],
        other_group: &[u8; 32],
        selected_newest_first: &[AlignedValue],
    ) -> Result<()> {
        use anyhow::ensure;

        let StateValue::Map(owners) = value else {
            anyhow::bail!("expected two-parent qualified coin List owner Map");
        };
        ensure!(owners.size() == 2, "two-parent List owner buckets differ");
        let owner_paths = [
            (AlignedValue::from(*selected_owner), true),
            (AlignedValue::from(*other_owner), false),
        ];
        let group_paths = [
            (AlignedValue::from(*selected_group), true),
            (AlignedValue::from(*other_group), false),
        ];
        for (owner_key, is_selected_owner) in owner_paths {
            let Some(groups) = owners.get(&owner_key) else {
                anyhow::bail!("two-parent List owner is missing");
            };
            let StateValue::Map(groups) = &*groups else {
                anyhow::bail!("expected two-parent List group Map");
            };
            ensure!(groups.size() == 2, "two-parent List group count differs");
            for (group_key, is_selected_group) in &group_paths {
                let Some(list) = groups.get(group_key) else {
                    anyhow::bail!("two-parent List group is missing");
                };
                let expected = if is_selected_owner && *is_selected_group {
                    selected_newest_first
                } else {
                    &[]
                };
                assert_qualified_coin_list(&list, expected)?;
            }
        }
        Ok(())
    }

    fn assert_qualified_coin_list(
        value: &StateValue<Db>,
        newest_first: &[AlignedValue],
    ) -> Result<()> {
        use anyhow::ensure;

        let mut cursor = value;
        for (index, expected) in newest_first.iter().enumerate() {
            let StateValue::Array(node) = cursor else {
                anyhow::bail!("expected qualified coin List node");
            };
            ensure!(
                node.len() == 3
                    && matches!(node.get(0), Some(StateValue::Cell(value)) if **value == *expected)
                    && matches!(node.get(2), Some(StateValue::Cell(length)) if **length == AlignedValue::from((newest_first.len() - index) as u64)),
                "qualified List order or length differs from finalized coins"
            );
            cursor = node.get(1).context("expected qualified List tail")?;
        }
        let StateValue::Array(node) = cursor else {
            anyhow::bail!("expected canonical empty qualified List tail");
        };
        ensure!(
            node.len() == 3
                && matches!(node.get(0), Some(StateValue::Null))
                && matches!(node.get(1), Some(StateValue::Null))
                && matches!(node.get(2), Some(StateValue::Cell(length)) if **length == AlignedValue::from(0u64)),
            "qualified List does not end in the canonical empty node"
        );
        Ok(())
    }

    #[test]
    #[ignore = "requires a generated funded receive bundle and isolated development node"]
    fn funded_shielded_receive_localnet() -> Result<()> {
        futures::executor::block_on(async {
            let setting = |name| env::var(name).with_context(|| format!("missing {name}"));
            let nested_directory = env::var_os("NOCTIUM_NESTED_QUALIFIED_COIN_COLLECTIONS_BUNDLES");
            let nested_pins = env::var("NOCTIUM_NESTED_QUALIFIED_COIN_COLLECTIONS_MANIFESTS").ok();
            ensure!(
                nested_directory.is_some() == nested_pins.is_some(),
                "nested collection mode requires both nested bundle and manifest settings"
            );
            let nested = nested_directory.is_some();
            let two_parent_map = match env::var_os("NOCTIUM_FUNDED_TWO_PARENT_MAP") {
                Some(value) => {
                    ensure!(
                        value.to_str() == Some("1"),
                        "NOCTIUM_FUNDED_TWO_PARENT_MAP must be set to 1 to enable deep Map mode"
                    );
                    true
                }
                None => false,
            };
            let six_parent_map = match env::var_os("NOCTIUM_FUNDED_SIX_PARENT_MAP") {
                Some(value) => {
                    ensure!(
                        value.to_str() == Some("1"),
                        "NOCTIUM_FUNDED_SIX_PARENT_MAP must be set to 1 to enable deep Map mode"
                    );
                    true
                }
                None => false,
            };
            ensure!(
                !(two_parent_map && six_parent_map),
                "NOCTIUM_FUNDED_TWO_PARENT_MAP and NOCTIUM_FUNDED_SIX_PARENT_MAP are mutually exclusive"
            );
            let deep_map = two_parent_map || six_parent_map;
            let map_parent_count = if six_parent_map { 6 } else if two_parent_map { 2 } else { 0 };
            let overwrite = match env::var_os("NOCTIUM_FUNDED_MAP_OVERWRITE") {
                Some(value) => {
                    ensure!(
                        value.to_str() == Some("1"),
                        "NOCTIUM_FUNDED_MAP_OVERWRITE must be set to 1 to enable overwrite mode"
                    );
                    true
                }
                None => false,
            };
            ensure!(
                !overwrite || nested,
                "NOCTIUM_FUNDED_MAP_OVERWRITE=1 requires nested collection mode"
            );
            ensure!(
                !two_parent_map || (nested && overwrite),
                "NOCTIUM_FUNDED_TWO_PARENT_MAP=1 requires nested collection and overwrite modes"
            );
            ensure!(
                !six_parent_map || (nested && overwrite),
                "NOCTIUM_FUNDED_SIX_PARENT_MAP=1 requires nested collection and overwrite modes"
            );
            let root_bundle = if nested {
                None
            } else {
                Some(artifacts::verify(
                    Path::new(&setting("NOCTIUM_RECEIVE_BUNDLE")?),
                    Some(&setting("NOCTIUM_RECEIVE_MANIFEST_SHA256")?),
                )?)
            };
            let cache = ProofCache::new(
                setting("NOCTIUM_RECEIVE_PARAMETER_CACHE")?.into(),
                "https://srs.midnight.network/".parse()?,
            )?;
            let policy = NetworkPolicy {
                network_id: "undeployed".into(),
                genesis: DEVELOPMENT_GENESIS.into(),
                spec_version: 2_001_100,
                transaction_version: 4,
                profile: crate::profile::NAME.into(),
                max_dust: 10u128.pow(22),
            };
            let node = Node::connect(
                &setting("NOCTIUM_RECEIVE_NODE")?,
                policy.clone(),
                Duration::from_secs(15),
                64 * 1024 * 1024,
                100_000,
            )?;
            let mut seed = [0; 32];
            seed[31] = 1;
            node.attach_dust_seed(&seed)?;
            let dust = cache.dust().await?;
            let dust_parameters = cache.parameters(dust.k()).await?;
            let ttl = node
                .sync()
                .context("replay the development ledger")?
                .block
                .tblock
                .to_secs()
                + 1800;
            let (target, operation, initializer, plan, circuit, parameters, initialize_parameters) =
                if nested {
                    let directory = Path::new(
                        nested_directory
                            .as_ref()
                            .expect("nested collection directory"),
                    );
                    let pins: BTreeMap<String, String> = serde_json::from_str(
                        nested_pins
                            .as_deref()
                            .expect("nested collection manifest pins"),
                    )?;
                    ensure!(
                        pins.len() == 2
                            && pins.contains_key("initializeOwners")
                            && pins.contains_key("tip"),
                        "nested collection manifest map must pin initializeOwners and tip"
                    );
                    let initialize_bundle = artifacts::verify(
                        &directory.join("initializeOwners"),
                        Some(&pins["initializeOwners"]),
                    )?;
                    let tip_bundle = artifacts::verify(&directory.join("tip"), Some(&pins["tip"]))?;
                    let initialize_circuit =
                        IrSource::load(initialize_bundle.file(Role::Circuit)?)?;
                    let tip_circuit = IrSource::load(tip_bundle.file(Role::Circuit)?)?;
                    let initialize_parameters = cache.parameters(initialize_circuit.k()).await?;
                    let parameters = cache.parameters(tip_circuit.k()).await?;
                    let plan: Plan = serde_json::from_slice(tip_bundle.file(Role::Plan)?)?;
                    let state = plan
                        .state
                        .iter()
                        .map(|declaration| (declaration.name.clone(), json!([])))
                        .collect::<BTreeMap<_, _>>();
                    let state_config = serde_json::to_vec(&json!({"state": state}))?;
                    let target = WitnessContractTarget::from_state_config(
                        ContractBundleSet::new(vec![initialize_bundle, tip_bundle])?,
                        &state_config,
                        ttl,
                        &mut OsRng,
                    ).context("prepare the nested collection deployment")?;
                    let initializer =
                        target.operation("initializeOwners", &initialize_parameters, ttl)?;
                    let operation = target.operation("tip", &parameters, ttl)?;
                    (
                        target,
                        operation,
                        Some(initializer),
                        plan,
                        tip_circuit,
                        parameters,
                        Some(initialize_parameters),
                    )
                } else {
                    let bundle = root_bundle.expect("root receive bundle");
                    let circuit = IrSource::load(bundle.file(Role::Circuit)?)?;
                    let parameters = cache.parameters(circuit.k()).await?;
                    let zero_bytes = json!({"kind":"bytes", "values": vec![0; 32]});
                    let state_config = serde_json::to_vec(&json!({"state": {
                        "pot": [],
                        "held": {
                            "nonce": zero_bytes.clone(),
                            "color": zero_bytes,
                            "value": "0",
                            "mtIndex": "0"
                        },
                        "registry": [],
                        "coinList": []
                    }}))?;
                    let target = WitnessContractTarget::from_state_config(
                        ContractBundleSet::new(vec![bundle])?,
                        &state_config,
                        ttl,
                        &mut OsRng,
                    )?;
                    let operation = target.operation("tip", &parameters, ttl)?;
                    let plan: Plan = serde_json::from_slice(operation.bundle()?.file(Role::Plan)?)?;
                    (target, operation, None, plan, circuit, parameters, None)
                };
            let has_state = |name: &str| {
                plan.state
                    .iter()
                    .any(|declaration| declaration.name == name)
            };
            let deep_set_only = nested
                && has_state("pot")
                && has_state("deepCoinSets")
                && plan.state.len() == 2
                && ["coinSets", "coinLists", "deepCoinLists", "rootCoinMap", "coinMaps"]
                    .iter()
                    .all(|name| !has_state(name));
            let deep_set_path_key_count = if deep_set_only {
                Some(deep_coin_set_path_key_count(&plan)?)
            } else {
                None
            };
            let deep_fourteen_set = deep_set_path_key_count == Some(14);
            let deep_list_only = nested
                && has_state("pot")
                && has_state("deepCoinLists")
                && plan.state.len() == 2
                && ["coinSets", "deepCoinSets", "coinLists", "rootCoinMap", "coinMaps"]
                    .iter()
                    .all(|name| !has_state(name));
            let replay_directory = replay_evidence_directory(deep_list_only)?;
            let resume_directory =
                retained_deployment_directory(deep_list_only, replay_directory.as_deref())?;
            ensure!(
                resume_directory.is_none() || replay_directory.is_some(),
                "retained deployment resume requires a fresh receipt replay directory"
            );
            let (target, operation, initializer, resumed_deployment) =
                if let Some(source_directory) = &resume_directory {
                    drop(operation);
                    drop(initializer);
                    let (target, bound, receipt) = resume_retained_deployment(
                        target,
                        &node,
                        policy.clone(),
                        source_directory,
                        ttl,
                    )?;
                    let initializer = initialize_parameters
                        .as_ref()
                        .map(|parameters| {
                            target.operation("initializeOwners", parameters, ttl)
                        })
                        .transpose()?;
                    let operation = target.operation("tip", &parameters, ttl)?;
                    (target, operation, initializer, Some((bound, receipt)))
                } else {
                    (target, operation, initializer, None)
                };
            let mut retained_receipt_steps = Vec::new();
            ensure!(
                !deep_set_only || (!deep_map && !overwrite),
                "a Set-only bundle does not use Map-depth or overwrite mode"
            );
            ensure!(
                !deep_list_only || (!deep_map && !overwrite),
                "a List-only bundle does not use Map-depth or overwrite mode"
            );
            let make_funding = || {
                DevelopmentFunding::new(
                    &node,
                    &dust,
                    &dust_parameters,
                    FeePolicy {
                        max_dust: policy.max_dust,
                        margin_blocks: 3,
                        max_spends: 8,
                    },
                    StdRng::from_entropy(),
                )
            };
            let approve = |_: &UnsealedTransaction, candidate: &NetworkPolicy| *candidate == policy;
            let signer = ExplicitSeal::new(approve, StdRng::from_entropy());
            let (deploy, deployed, deployment_journal) = if let Some((bound, receipt)) = resumed_deployment {
                (bound, receipt, None)
            } else {
                let (_, deploy) = target
                    .deployment_intent()
                    .prove(
                        CONTRACT_SEGMENT,
                        builtin_zkir::LocalProvingProvider {
                            rng: StdRng::from_entropy(),
                            resolver: &dust,
                            params: &dust_parameters,
                        },
                        &node.sync()?.state.parameters.cost_model.runtime_cost_model,
                    )
                    .await
                    .map_err(|error| anyhow::anyhow!("{error:?}"))?;
                let deploy = BoundTransaction::prepare(
                    &deploy,
                    policy.clone(),
                    &node,
                    &make_funding(),
                    &signer,
                )
                .await
                .context("fund the receive deployment")?;
                let (deployed, journal) =
                    replay_journal::finalize(&node, &deploy, "deploy", replay_directory.as_deref())
                        .await
                        .context("finalize the receive deployment")?;
                (deploy, deployed, journal)
            };
            if let Some(directory) = &replay_directory {
                retained_receipt_steps.push(retain_receipt_step(
                    directory,
                    "deployment",
                    &deploy,
                    &[],
                    &deployed,
                    &node,
                    deployment_journal.as_ref(),
                )?);
            }
            let deployment_entry = if nested { "initializeOwners" } else { "tip" };
            let mut current = Some(
                target
                    .deployment_binding(deployment_entry)?
                    .admit_committed_state(
                        &deployed.contract_state,
                        deploy.expected_state(),
                        &deployed.finalized_hash,
                        true,
                    )?,
            );
            let selected_owner = [1u8; 32];
            let other_owner = [2u8; 32];
            let selected_group = [5u8; 32];
            let other_group = [6u8; 32];
            let mut before_funded_call = deployed.contract_state.clone();
            let mut initialization_inclusion = None;
            let initialization_observation = if let Some(initializer) = &initializer {
                let initialize_parameters = initialize_parameters
                    .as_ref()
                    .context("nested initializer parameters missing")?;
                let mut initialize_inputs = BTreeMap::from([(
                    "selectedOwner".into(),
                    json!({"kind":"bytes", "values": selected_owner}),
                )]);
                if !deep_list_only && !deep_fourteen_set {
                    initialize_inputs.insert(
                        "otherOwner".into(),
                        json!({"kind":"bytes", "values": other_owner}),
                    );
                }
                if deep_map || deep_set_only || deep_list_only {
                    initialize_inputs.insert(
                        "selectedGroup".into(),
                        json!({"kind":"bytes", "values": selected_group}),
                    );
                    initialize_inputs.insert(
                        "otherGroup".into(),
                        json!({"kind":"bytes", "values": other_group}),
                    );
                }
                let proved = initializer
                    .prepare_call(
                        &mut current,
                        initialize_parameters,
                        initialize_inputs,
                        &mut OsRng,
                    )?
                    .prove(
                        &LocalProver::new(StdRng::from_entropy()),
                        initialize_parameters,
                        1_048_576,
                        futures::future::pending(),
                    )
                    .await?;
                let initialize_signer = ExplicitSeal::new(approve, StdRng::from_entropy());
                let bound = BoundTransaction::prepare(
                    proved.native(),
                    policy.clone(),
                    &node,
                    &make_funding(),
                    &initialize_signer,
                )
                .await
                .context("fund the owner initializer")?;
                let (receipt, initialization_journal) = replay_journal::finalize(
                    &node,
                    &bound,
                    "initializeOwners",
                    replay_directory.as_deref(),
                )
                .await
                .context("finalize the owner initializer")?;
                if let Some(directory) = &replay_directory {
                    retained_receipt_steps.push(retain_receipt_step(
                        directory,
                        "initialization",
                        &bound,
                        &deployed.contract_state,
                        &receipt,
                        &node,
                        initialization_journal.as_ref(),
                    )?);
                }
                if deep_map || deep_set_only || deep_list_only {
                    initialization_inclusion = Some(json!({
                        "height": receipt.height,
                        "blockHash": receipt.block_hash,
                        "finalizedHeight": receipt.finalized_height,
                        "finalizedBlockHash": receipt.finalized_hash,
                        "transactionId": receipt.transaction_id,
                        "stateSha256": artifacts::digest(&receipt.contract_state)
                    }));
                }
                if deep_fourteen_set {
                    assert_fourteen_parent_coin_set_state(
                        &receipt.contract_state,
                        &plan,
                        &selected_owner,
                        &selected_group,
                        &other_group,
                        &[],
                    )?;
                } else if deep_set_only {
                    assert_five_parent_coin_set_state(
                        &receipt.contract_state,
                        &plan,
                        &selected_owner,
                        &other_owner,
                        &selected_group,
                        &other_group,
                        &[],
                    )?;
                } else if deep_list_only {
                    assert_four_parent_coin_list_state(
                        &receipt.contract_state,
                        &plan,
                        &selected_owner,
                        &selected_group,
                        &other_group,
                        &[],
                    )?;
                } else {
                    assert_nested_qualified_coin_owners_empty(
                        &receipt.contract_state,
                        &plan,
                        &selected_owner,
                        &other_owner,
                        deep_map.then_some((&selected_group, &other_group, map_parent_count)),
                    )?;
                }
                before_funded_call = receipt.contract_state.clone();
                current = Some(
                    proved
                        .contract_binding()
                        .context("initializer proof omitted its contract binding")?
                        .admit_committed_state(
                            &receipt.contract_state,
                            bound.expected_state(),
                            &receipt.finalized_hash,
                            false,
                        )?,
                );
                let mut observation = json!({
                    "height": receipt.height,
                    "blockHash": receipt.finalized_hash,
                    "transactionId": receipt.transaction_id,
                    "stateSha256": artifacts::digest(&receipt.contract_state),
                    "selectedOwner": hex::encode(selected_owner)
                });
                if deep_list_only || deep_fourteen_set {
                    observation["singleOwnerInitialized"] = json!(true);
                } else {
                    observation["otherOwner"] = json!(hex::encode(other_owner));
                    observation["bothOwnersInitialized"] = json!(true);
                }
                if overwrite {
                    observation["finalizedHeight"] = json!(receipt.finalized_height);
                }
                if deep_map || deep_set_only || deep_list_only {
                    observation["selectedGroup"] = json!(hex::encode(selected_group));
                    observation["otherGroup"] = json!(hex::encode(other_group));
                    if deep_list_only {
                        observation["fourParentListPathsInitialized"] = json!(true);
                    } else if deep_fourteen_set {
                        observation["twelveRepeatedGroupMapsInitialized"] = json!(true);
                        observation["selectedAndSiblingSetLeavesInitialized"] = json!(true);
                    } else {
                        observation["bothGroupsInitializedForBothOwners"] = json!(true);
                    }
                }
                Some(observation)
            } else {
                None
            };
            let address = ContractAddress(HashOutput(
                hex::decode(target.contract_address())?
                    .try_into()
                    .map_err(|_| anyhow::anyhow!("wrong contract address size"))?,
            ));
            let domain = HashOutput([3; 32]);
            let public_key = [4u8; 32];
            let requires_public_key = has_state("rootCoinMap") || has_state("coinMaps");
            let coin = Info::new(&mut OsRng, 5, address.custom_shielded_token_type(domain));
            let snapshot = node.sync()?;
            let expected_index = snapshot.state.zswap.first_free;
            let commitment = coin.commitment(&Recipient::Contract(address));
            let inputs = |coin: &Info| {
                let mut values = BTreeMap::from([
                    ("domain".into(), json!({"kind":"bytes", "values":domain.0})),
                    (
                        "nonce".into(),
                        json!({"kind":"bytes", "values":coin.nonce.0.0}),
                    ),
                    (
                        "color".into(),
                        json!({"kind":"bytes", "values":coin.type_.0.0}),
                    ),
                ]);
                if nested {
                    values.insert(
                        "owner".into(),
                        json!({"kind":"bytes", "values":selected_owner}),
                    );
                    if deep_map || deep_set_only || deep_list_only {
                        values.insert(
                            "group".into(),
                            json!({"kind":"bytes", "values":selected_group}),
                        );
                    }
                    if requires_public_key {
                        values.insert(
                            "key".into(),
                            json!({"kind":"bytes", "values":public_key}),
                        );
                    }
                }
                values
            };
            let mut absent = current;
            ensure!(
                operation
                    .prepare_call(&mut absent, &parameters, inputs(&coin), &mut OsRng)
                    .is_err(),
                "receive without offer prepared"
            );
            let mut current = absent.context("missing offer consumed the current state")?;
            let other_coin = Info::new(&mut OsRng, coin.value, coin.type_);
            let signer = ExplicitSeal::new(approve, StdRng::from_entropy());
            ensure!(
                make_funding()
                    .bind_minted_shielded_receive(
                        &operation,
                        &current,
                        inputs(&coin),
                        &other_coin,
                        &parameters,
                        &cache,
                        &signer,
                        StdRng::from_entropy(),
                    )
                    .await
                    .is_err(),
                "mismatched offer bound a transaction"
            );
            ensure!(
                node.finalized_contract_state(target.contract_address())?
                    .bytes
                    == before_funded_call,
                "invalid offer changed contract state"
            );
            let (bound, call_binding) = make_funding()
                .bind_minted_shielded_receive_with_binding(
                    &operation,
                    &current,
                    inputs(&coin),
                    &coin,
                    &parameters,
                    &cache,
                    &signer,
                    StdRng::from_entropy(),
                )
                .await
                .context("fund the shielded mint and write")?;
            let (receipt, first_journal) =
                replay_journal::finalize(&node, &bound, "tip", replay_directory.as_deref())
                    .await
                    .context("finalize the shielded mint and write")?;
            if let Some(directory) = replay_directory.as_ref().filter(|_| !deep_list_only) {
                retained_receipt_steps.push(retain_receipt_step(
                    directory,
                    "first-call",
                    &bound,
                    &before_funded_call,
                    &receipt,
                    &node,
                    first_journal.as_ref(),
                )?);
            }
            if deep_list_only {
                reject_altered_receipts(&node, &bound, &receipt)?;
            }
            if overwrite || deep_list_only {
                current = call_binding.admit_committed_state(
                    &receipt.contract_state,
                    bound.expected_state(),
                    &receipt.finalized_hash,
                    false,
                )?;
            }
            let finalized = if overwrite || deep_list_only {
                let snapshot = node.replay_to(
                    &receipt.finalized_hash,
                    &mut node.cache.borrow_mut(),
                    None,
                )?;
                ensure!(
                    snapshot.height == receipt.finalized_height,
                    "first call Zswap snapshot height differs from its receipt"
                );
                snapshot
            } else {
                node.sync()?
            };
            let finalized_output = finalized
                .state
                .zswap
                .coin_coms
                .index(expected_index)
                .context("finalized minted output leaf missing")?;
            ensure!(
                finalized_output.0 == commitment.0
                    && finalized_output.1.as_deref() == Some(&address),
                "finalized Zswap leaf does not match the contract-owned mint"
            );
            let finalized_index = expected_index;
            let finalized_contract = node.finalized_contract_state(target.contract_address())?;
            ensure!(
                finalized_contract.bytes == receipt.contract_state,
                "finalized contract state differs from the call receipt"
            );
            let state: ContractState<Db> = native_decode(&finalized_contract.bytes)?;
            let StateValue::Array(slots) = state.data.get_ref() else {
                anyhow::bail!("expected native state array");
            };
            let slot = |name: &str| {
                plan.state
                    .iter()
                    .position(|declaration| declaration.name == name)
                    .with_context(|| format!("{name} state slot missing from plan"))
            };
            let map_slot = slot("pot")?;
            let Some(StateValue::Map(coins)) = slots.get(map_slot) else {
                anyhow::bail!("expected coin Map");
            };
            let qualified = AlignedValue::from(coin.qualify(finalized_index));
            ensure!(
                qualified.alignment.fits(&qualified.value),
                "qualified coin does not fit the Set key alignment"
            );
            ensure!(
                coins.get(&AlignedValue::from(coin.nonce)).as_deref()
                    == Some(&StateValue::Cell(Sp::new(AlignedValue::from(
                        coin.qualify(finalized_index)
                    )))),
                "finalized Map does not contain the Ledger-assigned qualified coin"
            );
            if nested {
                if deep_fourteen_set {
                    assert_fourteen_parent_coin_set_state(
                        &receipt.contract_state,
                        &plan,
                        &selected_owner,
                        &selected_group,
                        &other_group,
                        &[qualified.clone()],
                    )?;
                } else if deep_set_only {
                    assert_five_parent_coin_set_state(
                        &receipt.contract_state,
                        &plan,
                        &selected_owner,
                        &other_owner,
                        &selected_group,
                        &other_group,
                        &[qualified.clone()],
                    )?;
                } else if deep_list_only {
                    assert_four_parent_coin_list_state(
                        &receipt.contract_state,
                        &plan,
                        &selected_owner,
                        &selected_group,
                        &other_group,
                        &[qualified.clone()],
                    )?;
                } else {
                    assert_nested_qualified_coin_collections(
                        &receipt.contract_state,
                        &plan,
                        &selected_owner,
                        &other_owner,
                        &public_key,
                        deep_map.then_some((&selected_group, &other_group, map_parent_count)),
                        &[(&coin, finalized_index)],
                    )?;
                }
            } else {
                let cell_slot = slot("held")?;
                let set_slot = slot("registry")?;
                let list_slot = slot("coinList")?;
                let Some(StateValue::Cell(stored_cell)) = slots.get(cell_slot) else {
                    anyhow::bail!("expected qualified coin Cell");
                };
                ensure!(
                    &**stored_cell == &qualified,
                    "finalized Cell does not contain the Ledger-assigned qualified coin"
                );
                let Some(StateValue::Map(coin_set)) = slots.get(set_slot) else {
                    anyhow::bail!("expected qualified coin Set");
                };
                ensure!(
                    matches!(coin_set.get(&qualified), Some(marker) if matches!(*marker, StateValue::Null)),
                    "finalized Set does not contain the Ledger-assigned qualified coin"
                );
                let Some(StateValue::Array(coin_list)) = slots.get(list_slot) else {
                    anyhow::bail!("expected qualified coin List");
                };
                ensure!(coin_list.len() == 3, "invalid qualified coin List node");
                let Some(StateValue::Cell(list_head)) = coin_list.get(0) else {
                    anyhow::bail!("expected qualified coin List head");
                };
                ensure!(
                    **list_head == qualified,
                    "finalized List head does not contain the Ledger-assigned qualified coin"
                );
                let Some(StateValue::Array(list_tail)) = coin_list.get(1) else {
                    anyhow::bail!("expected qualified coin List tail");
                };
                ensure!(
                    list_tail.len() == 3
                        && matches!(list_tail.get(0), Some(StateValue::Null))
                        && matches!(list_tail.get(1), Some(StateValue::Null))
                        && matches!(list_tail.get(2), Some(StateValue::Cell(length)) if **length == AlignedValue::from(0u64)),
                    "qualified coin List contains unexpected tail entries"
                );
                let Some(StateValue::Cell(list_length)) = coin_list.get(2) else {
                    anyhow::bail!("expected qualified coin List length");
                };
                ensure!(
                    **list_length == AlignedValue::from(1u64),
                    "qualified coin List does not contain exactly one value"
                );
            }
            ensure!(
                finalized
                    .state
                    .zswap
                    .coin_coms_set
                    .contains_key(&commitment)
            );
            let mut replacement_inclusion = None;
            let mut rejected_changes = BTreeMap::new();
            let mut last_deep_list_call: Option<(BoundTransaction, FinalizedReceipt, Vec<u8>)> = None;
            if deep_list_only {
                last_deep_list_call = Some((bound.clone(), receipt.clone(), before_funded_call.clone()));
            }
            let mut replacement_leaf: Option<(u64, [u8; 32])> = None;
            let overwrite_evidence = if overwrite || deep_list_only {
                let replacement = Info::new(&mut OsRng, coin.value, coin.type_);
                ensure!(
                    replacement.nonce.0.0 != coin.nonce.0.0,
                    "replacement coin nonce must differ from original nonce"
                );
                let replacement_commitment =
                    replacement.commitment(&Recipient::Contract(address));
                ensure!(
                    replacement.type_ == coin.type_,
                    "replacement coin color differs from original color"
                );
                let replacement_index = node.sync()?.state.zswap.first_free;
                let replacement_signer = ExplicitSeal::new(approve, StdRng::from_entropy());
                let (replacement_bound, replacement_binding) = make_funding()
                    .bind_minted_shielded_receive_with_binding(
                        &operation,
                        &current,
                        inputs(&replacement),
                        &replacement,
                        &parameters,
                        &cache,
                        &replacement_signer,
                        StdRng::from_entropy(),
                    )
                    .await
                    .context("fund the replacement shielded mint and write")?;
                let (replacement_receipt, second_journal) = replay_journal::finalize(
                    &node,
                    &replacement_bound,
                    "tip",
                    replay_directory.as_deref(),
                )
                .await
                .context("finalize the replacement shielded mint and write")?;
                if deep_list_only {
                    let later_receipt = replay_journal::reobserve_first_call(
                        &node,
                        &bound,
                        replay_directory.as_deref(),
                    )
                    .await?;
                    ensure!(
                        later_receipt.height == receipt.height
                            && later_receipt.block_hash == receipt.block_hash
                            && later_receipt.extrinsic_hash == receipt.extrinsic_hash
                            && later_receipt.extrinsic_index == receipt.extrinsic_index,
                        "later first-call receipt changed its inclusion identity"
                    );
                    ensure!(
                        later_receipt.finalized_height > later_receipt.height,
                        "later first-call receipt does not have a finalization head beyond inclusion"
                    );
                    rejected_changes.insert("firstCall",
                        reject_altered_receipts(&node, &bound, &later_receipt)?);
                    if let Some(directory) = &replay_directory {
                        retained_receipt_steps.push(retain_receipt_step(
                            directory,
                            "first-call",
                            &bound,
                            &before_funded_call,
                            &later_receipt,
                            &node,
                            first_journal.as_ref(),
                        )?);
                    }
                }
                if let Some(directory) = &replay_directory {
                    retained_receipt_steps.push(retain_receipt_step(
                        directory,
                        "second-call",
                        &replacement_bound,
                        &receipt.contract_state,
                        &replacement_receipt,
                        &node,
                        second_journal.as_ref(),
                    )?);
                }
                if deep_list_only {
                    rejected_changes.insert("secondCall",
                        reject_altered_receipts(&node, &replacement_bound, &replacement_receipt)?);
                    last_deep_list_call = Some((
                        replacement_bound.clone(),
                        replacement_receipt.clone(),
                        receipt.contract_state.clone(),
                    ));
                    replacement_leaf = Some((replacement_index, replacement_commitment.0.0));
                }
                let replacement_contract =
                    node.finalized_contract_state(target.contract_address())?;
                ensure!(
                    replacement_contract.bytes == replacement_receipt.contract_state,
                    "finalized contract state differs from the second mint receipt"
                );
                if deep_map || deep_list_only {
                    replacement_inclusion = Some(json!({
                        "height": replacement_receipt.height,
                        "blockHash": replacement_receipt.block_hash,
                        "finalizedHeight": replacement_receipt.finalized_height,
                        "finalizedBlockHash": replacement_receipt.finalized_hash,
                        "transactionId": replacement_receipt.transaction_id,
                        "stateSha256": artifacts::digest(&replacement_receipt.contract_state)
                    }));
                }
                let _replacement_current = replacement_binding.admit_committed_state(
                    &replacement_receipt.contract_state,
                    replacement_bound.expected_state(),
                    &replacement_receipt.finalized_hash,
                    false,
                )?;
                let replacement_finalized = node.replay_to(
                    &replacement_receipt.finalized_hash,
                    &mut node.cache.borrow_mut(),
                    None,
                )?;
                ensure!(
                    replacement_finalized.height == replacement_receipt.finalized_height,
                    "replacement Zswap snapshot height differs from its receipt"
                );
                ensure!(
                    replacement_index != finalized_index,
                    "replacement mint reused the original Ledger index"
                );
                let original_output = replacement_finalized
                    .state
                    .zswap
                    .coin_coms
                    .index(finalized_index)
                    .context("original finalized minted output leaf missing")?;
                let replacement_output = replacement_finalized
                    .state
                    .zswap
                    .coin_coms
                    .index(replacement_index)
                    .context("replacement finalized minted output leaf missing")?;
                ensure!(
                    original_output.0 == commitment.0
                        && original_output.1.as_deref() == Some(&address)
                        && replacement_output.0 == replacement_commitment.0
                        && replacement_output.1.as_deref() == Some(&address),
                    "finalized Zswap leaves do not match both contract-owned mints"
                );
                assert_zswap_leaf(
                    &replacement_finalized,
                    finalized_index,
                    &commitment.0.0,
                    &address,
                )?;
                assert_zswap_leaf(
                    &replacement_finalized,
                    replacement_index,
                    &replacement_commitment.0.0,
                    &address,
                )?;
                if deep_list_only {
                    let mut wrong_leaf = replacement_commitment.0.0;
                    wrong_leaf[0] ^= 1;
                    ensure!(
                        assert_zswap_leaf(
                            &replacement_finalized,
                            replacement_index,
                            &wrong_leaf,
                            &address,
                        )
                        .is_err(),
                        "replay accepted an altered Zswap leaf commitment"
                    );
                    rejected_changes.insert("replay", json!(["zswapLeafCommitment"]));
                }
                ensure!(
                    replacement_finalized
                        .state
                        .zswap
                        .coin_coms_set
                        .contains_key(&commitment)
                        && replacement_finalized
                            .state
                            .zswap
                            .coin_coms_set
                            .contains_key(&replacement_commitment),
                    "finalized Zswap state does not retain both minted commitments"
                );
                if deep_list_only {
                    assert_four_parent_coin_list_state(
                        &replacement_receipt.contract_state,
                        &plan,
                        &selected_owner,
                        &selected_group,
                        &other_group,
                        &[
                            AlignedValue::from(replacement.qualify(replacement_index)),
                            AlignedValue::from(coin.qualify(finalized_index)),
                        ],
                    )?;
                } else {
                    assert_nested_qualified_coin_collections(
                        &replacement_receipt.contract_state,
                        &plan,
                        &selected_owner,
                        &other_owner,
                        &public_key,
                        deep_map.then_some((&selected_group, &other_group, map_parent_count)),
                        &[(&replacement, replacement_index), (&coin, finalized_index)],
                    )?;
                }
                let mut replacement_evidence = if deep_list_only {
                    json!({
                        "height": replacement_receipt.height,
                        "blockHash": replacement_receipt.block_hash,
                        "finalizedHeight": replacement_receipt.finalized_height,
                        "finalizedBlockHash": replacement_receipt.finalized_hash,
                        "transactionId": replacement_receipt.transaction_id,
                        "commitment": hex::encode(replacement_commitment.0.0),
                        "nonce": hex::encode(replacement.nonce.0.0),
                        "color": hex::encode(replacement.type_.0.0),
                        "domain": hex::encode(domain.0),
                        "owner": hex::encode(selected_owner),
                        "group": hex::encode(selected_group),
                        "value": replacement.value.to_string(),
                        "mtIndex": replacement_index,
                        "stateSha256": artifacts::digest(&replacement_receipt.contract_state),
                        "receiptFinalizedHeights": {
                            "deployment": deployed.finalized_height,
                            "initialization": initialization_observation
                                .as_ref()
                                .and_then(|value| value.get("finalizedHeight"))
                                .and_then(Value::as_u64),
                            "firstCall": receipt.finalized_height,
                            "secondCall": replacement_receipt.finalized_height
                        },
                        "deepCoinListNewestFirst": true,
                        "allThreeSiblingListsEmpty": true
                    })
                } else {
                    json!({
                        "height": replacement_receipt.height,
                        "blockHash": replacement_receipt.block_hash,
                        "finalizedBlockHash": replacement_receipt.finalized_hash,
                        "transactionId": replacement_receipt.transaction_id,
                        "commitment": hex::encode(replacement_commitment.0.0),
                        "nonce": hex::encode(replacement.nonce.0.0),
                        "color": hex::encode(replacement.type_.0.0),
                        "domain": hex::encode(domain.0),
                        "owner": hex::encode(selected_owner),
                        "mapKey": hex::encode(public_key),
                        "value": replacement.value.to_string(),
                        "mtIndex": replacement_index,
                        "stateSha256": artifacts::digest(&replacement_receipt.contract_state),
                        "receiptFinalizedHeights": {
                            "deployment": deployed.finalized_height,
                            "initialization": initialization_observation
                                .as_ref()
                                .and_then(|value| value.get("finalizedHeight"))
                                .and_then(Value::as_u64),
                            "initialCall": receipt.finalized_height,
                            "replacementCall": replacement_receipt.finalized_height
                        },
                        "rootCoinMapContainsReplacementOnly": true,
                        "nestedCoinMapContainsReplacementOnly": true,
                        "originalNonceRemainsInPot": true,
                        "selectedSetContainsBothCoins": true,
                        "selectedListNewestFirst": true,
                        "otherOwnerCollectionsEmpty": true
                    })
                };
                if deep_map {
                    replacement_evidence["selectedGroup"] = json!(hex::encode(selected_group));
                    replacement_evidence["siblingGroup"] = json!(hex::encode(other_group));
                    replacement_evidence["deepCoinMapContainsReplacementOnly"] = json!(true);
                    replacement_evidence["siblingGroupsRemainEmpty"] = json!(true);
                    replacement_evidence["otherOwnerGroupsRemainEmpty"] = json!(true);
                }
                Some(replacement_evidence)
            } else {
                None
            };
            let fresh_replay_evidence = if deep_list_only {
                let (last_bound, last_receipt, pre_state) = last_deep_list_call
                    .as_ref()
                    .context("deep List final call replay material missing")?;
                ensure!(
                    pre_state == &receipt.contract_state,
                    "second call replay pre-state differs from the first receipt"
                );
                last_bound.check_receipt(last_receipt)?;
                let fresh_node = Node::connect(
                    &setting("NOCTIUM_RECEIVE_NODE")?,
                    policy.clone(),
                    Duration::from_secs(15),
                    64 * 1024 * 1024,
                    100_000,
                )?;
                ensure!(
                    fresh_node.cache.borrow().is_none(),
                    "fresh replay node unexpectedly has a warm cache"
                );
                let replayed = fresh_node.replay_to(
                    &last_receipt.finalized_hash,
                    &mut fresh_node.cache.borrow_mut(),
                    None,
                )?;
                ensure!(
                    replayed.finalized_hash == last_receipt.finalized_hash
                        && replayed.height == last_receipt.finalized_height,
                    "cold replay did not stop at the receipt's finalized block"
                );
                let replayed_contract = replayed
                    .state
                    .contract
                    .get(&address)
                    .context("cold replay is missing the receipt contract")?;
                let mut replayed_contract_bytes = Vec::new();
                serialize::tagged_serialize(replayed_contract, &mut replayed_contract_bytes)?;
                ensure!(
                    replayed_contract_bytes == last_receipt.contract_state,
                    "cold replay charged contract state differs from the receipt"
                );
                let (second_index, second_commitment) = replacement_leaf
                    .as_ref()
                    .context("deep List second Zswap leaf identity missing")?;
                assert_zswap_leaf(&replayed, finalized_index, &commitment.0.0, &address)?;
                assert_zswap_leaf(&replayed, *second_index, second_commitment, &address)?;
                let mut ledger_state_bytes = Vec::new();
                serialize::tagged_serialize(&replayed.state, &mut ledger_state_bytes)?;
                let encoded_root = fresh_node.rpc.call(
                    "state_call",
                    json!([
                        "MidnightRuntimeApi_get_ledger_state_root",
                        "0x",
                        format!("0x{}", replayed.finalized_hash)
                    ]),
                )?;
                let encoded_root = encoded_root
                    .as_str()
                    .context("ledger state root RPC did not return hex")?;
                let encoded_root =
                    hex::decode(encoded_root.strip_prefix("0x").unwrap_or(encoded_root))?;
                let mut root_reader = encoded_root.as_slice();
                ensure!(
                    u8::decode(&mut root_reader)? == 0,
                    "ledger state root RPC returned an error"
                );
                let node_ledger_root = Vec::<u8>::decode(&mut root_reader)?;
                ensure!(
                    root_reader.is_empty(),
                    "ledger state root RPC has trailing bytes"
                );
                let native_key = storage::storage::default_storage::<Db>()
                    .arena
                    .alloc(replayed.state.clone());
                let replayed_ledger_root =
                    crate::localnet::native_bytes(&native_key.as_typed_key())?;
                ensure!(
                    replayed_ledger_root == node_ledger_root,
                    "cold replay charged ledger root differs from the finalized node root"
                );
                let (runtime_code_hash, metadata_sha256) = fresh_node.runtime_fingerprint();
                let software_version = replay_directory.as_ref().and_then(|_| {
                    let result = fresh_node.rpc.call("system_version", json!([])).ok()?;
                    let version = result.as_str()?;
                    (!version.is_empty() && version.len() <= 128 && !version.contains(char::is_control))
                        .then(|| version.to_owned())
                });
                let replay_evidence = serde_json::json!({
                    "freshNodeConnection": true,
                    "nodeSoftwareVersion": software_version,
                    "rejectedChanges": rejected_changes,
                    "cacheWasEmptyAtReplayStart": true,
                    "replayedFromGenesis": true,
                    "chain": replayed.chain,
                    "runtimeCodeHash": runtime_code_hash,
                    "metadataSha256": metadata_sha256,
                    "finalizedHeight": replayed.height,
                    "finalizedBlockHash": replayed.finalized_hash,
                    "receiptFinalizedHeight": last_receipt.finalized_height,
                    "receiptFinalizedBlockHash": last_receipt.finalized_hash,
                    "contractAddress": last_receipt.contract_address,
                    "receiptStateSha256": artifacts::digest(&last_receipt.contract_state),
                    "replayedChargedContractStateSha256": artifacts::digest(&replayed_contract_bytes),
                    "fullChargedLedgerStateSha256": artifacts::digest(&ledger_state_bytes),
                    "nodeLedgerStateRootSha256": artifacts::digest(&node_ledger_root),
                    "replayedLedgerStateRootSha256": artifacts::digest(&replayed_ledger_root),
                    "nativeStoredLedgerRootMatchedRuntime": true,
                    "firstOutputIndex": finalized_index,
                    "firstOutputCommitment": hex::encode(commitment.0.0),
                    "secondOutputIndex": second_index,
                    "secondOutputCommitment": hex::encode(second_commitment),
                    "bothZswapLeavesBelongToContract": true
                });
                if let Some(directory) = &replay_directory {
                    write_private_artifact(
                        directory,
                        "fresh-replay.json",
                        &serde_json::to_vec_pretty(&replay_evidence)?,
                    )?;
                    write_private_artifact(
                        directory,
                        "run-manifest.json",
                        &replay_manifest_bytes(&policy, &retained_receipt_steps, &replay_evidence)?,
                    )?;
                }
                Some(replay_evidence)
            } else {
                None
            };
            let mut evidence = json!({
                "deploymentHeight": deployed.height,
                "deploymentBlockHash": deployed.finalized_hash,
                "deploymentTransaction": deployed.transaction_id,
                "callHeight": receipt.height,
                "callTransaction": receipt.transaction_id,
                "finalizedBlockHash": receipt.finalized_hash,
                "contractAddress": receipt.contract_address,
                "commitment": hex::encode(commitment.0.0),
                "nonce": hex::encode(coin.nonce.0.0),
                "color": hex::encode(coin.type_.0.0),
                "value": coin.value.to_string(),
                "mtIndex": finalized_index,
                "mapCoinMatchesFinalizedOutput": true,
                "stateSha256": artifacts::digest(&finalized_contract.bytes),
                "initialization": initialization_observation,
                "k": circuit.k(),
                "rejected": ["missingOffer", "mismatchedOffer"]
            });
            if nested {
                evidence["selectedOwner"] = json!(hex::encode(selected_owner));
                if !deep_list_only && !deep_fourteen_set {
                    evidence["otherOwner"] = json!(hex::encode(other_owner));
                }
                if deep_list_only {
                    evidence["selectedGroup"] = json!(hex::encode(selected_group));
                    evidence["siblingGroup"] = json!(hex::encode(other_group));
                    evidence["coinListParentCount"] = json!(4);
                    evidence["deepCoinListMatchesFinalizedOutputsNewestFirst"] = json!(true);
                    evidence["allThreeSiblingListsEmpty"] = json!(true);
                    evidence["twoFinalizedSelfMints"] = json!(true);
                    evidence["receiptInclusions"] = json!({
                        "deployment": {
                            "height": deployed.height,
                            "blockHash": deployed.block_hash,
                            "finalizedHeight": deployed.finalized_height,
                            "finalizedBlockHash": deployed.finalized_hash,
                            "transactionId": deployed.transaction_id,
                            "stateSha256": artifacts::digest(&deployed.contract_state)
                        },
                        "initialization": initialization_inclusion
                            .as_ref()
                            .context("four-parent List initializer receipt evidence missing")?,
                        "firstCall": {
                            "height": receipt.height,
                            "blockHash": receipt.block_hash,
                            "finalizedHeight": receipt.finalized_height,
                            "finalizedBlockHash": receipt.finalized_hash,
                            "transactionId": receipt.transaction_id,
                            "stateSha256": artifacts::digest(&receipt.contract_state)
                        },
                        "secondCall": replacement_inclusion
                            .as_ref()
                            .context("second List mint receipt evidence missing")?
                    });
                } else if deep_fourteen_set {
                    evidence["selectedGroup"] = json!(hex::encode(selected_group));
                    evidence["siblingGroup"] = json!(hex::encode(other_group));
                    evidence["coinSetParentCount"] = json!(14);
                    evidence["oneOwnerInitialized"] = json!(true);
                    evidence["twelveRepeatedGroupMapsInitialized"] = json!(true);
                    evidence["deepCoinSetMatchesFinalizedOutput"] = json!(true);
                    evidence["deepCoinSetSiblingPathsEmpty"] = json!(true);
                    evidence["receiptInclusions"] = json!({
                        "deployment": {
                            "height": deployed.height,
                            "blockHash": deployed.block_hash,
                            "finalizedHeight": deployed.finalized_height,
                            "finalizedBlockHash": deployed.finalized_hash,
                            "transactionId": deployed.transaction_id
                        },
                        "initialization": initialization_inclusion
                            .as_ref()
                            .context("fourteen-parent Set initializer receipt evidence missing")?,
                        "firstCall": {
                            "height": receipt.height,
                            "blockHash": receipt.block_hash,
                            "finalizedHeight": receipt.finalized_height,
                            "finalizedBlockHash": receipt.finalized_hash,
                            "transactionId": receipt.transaction_id
                        }
                    });
                } else if deep_set_only {
                    evidence["selectedGroup"] = json!(hex::encode(selected_group));
                    evidence["siblingGroup"] = json!(hex::encode(other_group));
                    evidence["coinSetParentCount"] = json!(5);
                    evidence["deepCoinSetMatchesFinalizedOutput"] = json!(true);
                    evidence["deepCoinSetSiblingPathsEmpty"] = json!(true);
                    evidence["receiptInclusions"] = json!({
                        "deployment": {
                            "height": deployed.height,
                            "blockHash": deployed.block_hash,
                            "finalizedHeight": deployed.finalized_height,
                            "finalizedBlockHash": deployed.finalized_hash,
                            "transactionId": deployed.transaction_id
                        },
                        "initialization": initialization_inclusion
                            .as_ref()
                            .context("five-parent Set initializer receipt evidence missing")?,
                        "firstCall": {
                            "height": receipt.height,
                            "blockHash": receipt.block_hash,
                            "finalizedHeight": receipt.finalized_height,
                            "finalizedBlockHash": receipt.finalized_hash,
                            "transactionId": receipt.transaction_id
                        }
                    });
                } else {
                    evidence["nestedSetMatchesFinalizedOutput"] = json!(true);
                    evidence["nestedListHeadMatchesFinalizedOutput"] = json!(true);
                    evidence["otherOwnerSetEmpty"] = json!(true);
                    evidence["otherOwnerListEmpty"] = json!(true);
                    evidence["rootCoinMapMatchesFinalizedOutput"] = json!(true);
                    evidence["nestedCoinMapMatchesFinalizedOutput"] = json!(true);
                    evidence["otherOwnerCoinMapEmpty"] = json!(true);
                    evidence["mapKey"] = json!(hex::encode(public_key));
                    if deep_map {
                        evidence["selectedGroup"] = json!(hex::encode(selected_group));
                        evidence["siblingGroup"] = json!(hex::encode(other_group));
                        evidence["mapParentCount"] = json!(map_parent_count);
                        evidence["deepCoinMapMatchesFinalizedOutput"] = json!(true);
                        evidence["siblingGroupsUnchanged"] = json!(true);
                        evidence["otherOwnerGroupsUnchanged"] = json!(true);
                        evidence["receiptInclusions"] = json!({
                            "deployment": {
                                "height": deployed.height,
                                "blockHash": deployed.block_hash,
                                "finalizedHeight": deployed.finalized_height,
                                "finalizedBlockHash": deployed.finalized_hash,
                                "transactionId": deployed.transaction_id
                            },
                            "initialization": initialization_inclusion
                                .as_ref()
                                .context("deep Map initializer receipt evidence missing")?,
                            "firstCall": {
                                "height": receipt.height,
                                "blockHash": receipt.block_hash,
                                "finalizedHeight": receipt.finalized_height,
                                "finalizedBlockHash": receipt.finalized_hash,
                                "transactionId": receipt.transaction_id
                            },
                            "replacementCall": replacement_inclusion
                                .as_ref()
                                .context("deep Map replacement receipt evidence missing")?
                        });
                    }
                }
            } else {
                evidence["cellCoinMatchesFinalizedOutput"] = json!(true);
                evidence["setCoinMatchesFinalizedOutput"] = json!(true);
                evidence["listCoinHeadMatchesFinalizedOutput"] = json!(true);
            }
            if let Some(overwrite) = overwrite_evidence {
                if deep_list_only {
                    evidence["secondMint"] = overwrite;
                } else {
                    evidence["overwrite"] = overwrite;
                }
            }
            if let Some(replay) = fresh_replay_evidence {
                evidence["freshChargedStateReplay"] = replay;
            }
            println!("{evidence}");
            Ok(())
        })
    }

    #[test]
    #[ignore = "requires one generated wallet-mint bundle and an isolated development node"]
    fn funded_shielded_wallet_mint_localnet() -> Result<()> {
        run_funded_shielded_wallet_mint_localnet(false)
    }

    #[test]
    #[ignore = "requires a funded wallet-booked roots bundle and an isolated development node"]
    fn funded_wallet_booked_coin_roots_localnet() -> Result<()> {
        run_funded_shielded_wallet_mint_localnet(true)
    }

    fn run_funded_shielded_wallet_mint_localnet(book_all_roots: bool) -> Result<()> {
        futures::executor::block_on(async {
            let setting = |name| env::var(name).with_context(|| format!("missing {name}"));
            let (bundle_env, manifest_env, parameters_env, node_env) = if book_all_roots {
                (
                    "NOCTIUM_WALLET_BOOKED_ROOTS_BUNDLE",
                    "NOCTIUM_WALLET_BOOKED_ROOTS_MANIFEST_SHA256",
                    "NOCTIUM_WALLET_BOOKED_ROOTS_PARAMETER_CACHE",
                    "NOCTIUM_WALLET_BOOKED_ROOTS_NODE",
                )
            } else {
                (
                    "NOCTIUM_WALLET_MINT_BUNDLE",
                    "NOCTIUM_WALLET_MINT_MANIFEST_SHA256",
                    "NOCTIUM_WALLET_MINT_PARAMETER_CACHE",
                    "NOCTIUM_WALLET_MINT_NODE",
                )
            };
            let bundle = artifacts::verify(
                Path::new(&setting(bundle_env)?),
                Some(&setting(manifest_env)?),
            )?;
            let bundle_manifest_sha256 = bundle
                .authenticated_manifest_sha256()
                .unwrap_or_default()
                .to_owned();
            let circuit = IrSource::load(bundle.file(Role::Circuit)?)?;
            let cache = ProofCache::new(
                setting(parameters_env)?.into(),
                "https://srs.midnight.network/".parse()?,
            )?;
            let policy = NetworkPolicy {
                network_id: "undeployed".into(),
                genesis: DEVELOPMENT_GENESIS.into(),
                spec_version: 2_001_100,
                transaction_version: 4,
                profile: crate::profile::NAME.into(),
                max_dust: 10u128.pow(22),
            };
            let node = Node::connect(
                &setting(node_env)?,
                policy.clone(),
                Duration::from_secs(15),
                64 * 1024 * 1024,
                100_000,
            )?;
            let mut seed = [0; 32];
            seed[31] = 1;
            node.attach_dust_seed(&seed)?;
            let dust = cache.dust().await?;
            let dust_parameters = cache.parameters(dust.k()).await?;
            let parameters = cache.parameters(circuit.k()).await?;
            let ttl = node.sync()?.block.tblock.to_secs() + 1800;
            let zero_bytes = json!({"kind": "bytes", "values": vec![0; 32]});
            let initial_coin = json!({
                "nonce": zero_bytes.clone(),
                "color": zero_bytes,
                "value": "0",
                "mtIndex": "0"
            });
            let state_config = if book_all_roots {
                serde_json::to_vec(&json!({"state": {
                    "coinSlot": initial_coin,
                    "coinSet": [],
                    "coinList": []
                }}))?
            } else {
                serde_json::to_vec(&json!({"state": {"minted": initial_coin}}))?
            };
            let target = WitnessContractTarget::from_state_config(
                ContractBundleSet::new(vec![bundle])?,
                &state_config,
                ttl,
                &mut OsRng,
            )?;
            let operation = target.operation("mintToWallet", &parameters, ttl)?;
            let make_funding = || {
                DevelopmentFunding::new(
                    &node,
                    &dust,
                    &dust_parameters,
                    FeePolicy {
                        max_dust: policy.max_dust,
                        margin_blocks: 3,
                        max_spends: 8,
                    },
                    StdRng::from_entropy(),
                )
            };
            let approve = |_: &UnsealedTransaction, candidate: &NetworkPolicy| *candidate == policy;
            let make_signer = || ExplicitSeal::new(approve, StdRng::from_entropy());
            let (_, deploy) = target
                .deployment_intent()
                .prove(
                    CONTRACT_SEGMENT,
                    builtin_zkir::LocalProvingProvider {
                        rng: StdRng::from_entropy(),
                        resolver: &dust,
                        params: &dust_parameters,
                    },
                    &node.sync()?.state.parameters.cost_model.runtime_cost_model,
                )
                .await
                .map_err(|error| anyhow::anyhow!("{error:?}"))?;
            let deploy = BoundTransaction::prepare(
                &deploy,
                policy.clone(),
                &node,
                &make_funding(),
                &make_signer(),
            )
            .await?;
            let deployed = finalize(&node, &deploy).await?;
            let current = target
                .deployment_binding("mintToWallet")?
                .admit_committed_state(
                    &deployed.contract_state,
                    deploy.expected_state(),
                    &deployed.finalized_hash,
                    true,
                )?;
            let address_bytes = hex::decode(
                target
                    .contract_address()
                    .strip_prefix("0x")
                    .unwrap_or(target.contract_address()),
            )?;
            let address = ContractAddress(HashOutput(
                address_bytes
                    .try_into()
                    .map_err(|_| anyhow::anyhow!("wrong contract address size"))?,
            ));
            let mut rng = StdRng::from_entropy();
            let domain = HashOutput([0x3d; 32]);
            let coin = Info::new(&mut rng, 5, address.custom_shielded_token_type(domain));
            let wallet_keys = SecretKeys::from_rng_seed(&mut rng);
            let recipient = wallet_keys.coin_public_key();
            let encryption_key = wallet_keys.enc_public_key();
            let before_call = node.sync()?;
            let expected_index = before_call.state.zswap.first_free;
            let mut wallet_state = WalletState::<Db>::new();
            if expected_index > 0 {
                let update = MerkleTreeCollapsedUpdate::new(
                    &before_call.state.zswap.coin_coms,
                    0,
                    expected_index - 1,
                )
                .context("build initial wallet Merkle sync")?;
                wallet_state = wallet_state
                    .apply_collapsed_update(&update)
                    .context("apply initial wallet Merkle sync")?;
            }
            let inputs = || {
                BTreeMap::from([
                    (
                        "domain".into(),
                        json!({"kind": "bytes", "values": domain.0}),
                    ),
                    (
                        "nonce".into(),
                        json!({"kind": "bytes", "values": coin.nonce.0.0}),
                    ),
                    ("amount".into(), json!(coin.value.to_string())),
                    (
                        "recipient".into(),
                        json!({"kind": "bytes", "values": recipient.0.0}),
                    ),
                ])
            };

            if book_all_roots {
                ensure!(
                    PreparedProof::from_contract_witness_inputs_with_com_indices(
                        &operation,
                        &current,
                        inputs(),
                        Map::new(),
                        &mut StdRng::from_entropy(),
                    )
                    .is_err(),
                    "wallet-root storage accepted a missing booking"
                );
                let wrong_tag = coin.commitment(&Recipient::Contract(ContractAddress(HashOutput(
                    recipient.0.0,
                ))));
                ensure!(
                    PreparedProof::from_contract_witness_inputs_with_com_indices(
                        &operation,
                        &current,
                        inputs(),
                        Map::new().insert(wrong_tag, expected_index),
                        &mut StdRng::from_entropy(),
                    )
                    .is_err(),
                    "wallet-root storage accepted a contract tag with the same bytes"
                );
            }

            let current_state_before = node
                .finalized_contract_state(target.contract_address())?
                .bytes;
            let changed_recipient = PublicKey(HashOutput([0xa7; 32]));
            ensure!(
                make_funding()
                    .bind_minted_shielded_wallet(
                        &operation,
                        &current,
                        inputs(),
                        &coin,
                        changed_recipient,
                        encryption_key,
                        &parameters,
                        &cache,
                        &make_signer(),
                        StdRng::from_entropy(),
                    )
                    .await
                    .is_err(),
                "changed recipient bound a wallet mint"
            );
            ensure!(
                node.finalized_contract_state(target.contract_address())?
                    .bytes
                    == current_state_before,
                "recipient mismatch changed contract state"
            );

            let (bound, binding) = make_funding()
                .bind_minted_shielded_wallet_with_binding(
                    &operation,
                    &current,
                    inputs(),
                    &coin,
                    recipient,
                    encryption_key,
                    &parameters,
                    &cache,
                    &make_signer(),
                    StdRng::from_entropy(),
                )
                .await
                .context("bind shielded wallet mint")?;
            let receipt = finalize(&node, &bound)
                .await
                .context("finalize shielded wallet mint")?;
            let offer = offer_from_bound(&bound)?;
            ensure!(
                offer.inputs.is_empty() && offer.outputs.len() == 1 && offer.transient.is_empty(),
                "wallet mint offer has unexpected inputs, outputs or transients"
            );
            let commitment = coin.commitment(&Recipient::User(recipient));
            let Some(offer_output) = offer.outputs.get(0) else {
                anyhow::bail!("minted wallet output is missing")
            };
            ensure!(
                offer_output.coin_com == commitment
                    && offer_output.contract_address.is_none()
                    && offer_output.ciphertext.is_some(),
                "minted offer differs from the proof-bound wallet coin"
            );
            let final_snapshot = node.sync()?;
            let (leaf, owner) = final_snapshot
                .state
                .zswap
                .coin_coms
                .index(expected_index)
                .context("finalized user output leaf missing")?;
            ensure!(
                leaf == commitment.0 && owner.is_none(),
                "finalized output commitment or user ownership mismatch"
            );
            ensure!(
                final_snapshot
                    .state
                    .zswap
                    .coin_coms_set
                    .contains_key(&commitment),
                "finalized user output commitment is missing"
            );

            let finalized_contract = node.finalized_contract_state(target.contract_address())?;
            ensure!(
                finalized_contract.bytes == receipt.contract_state,
                "finalized contract state differs from the mint receipt"
            );
            let state: ContractState<Db> = native_decode(&finalized_contract.bytes)?;
            let StateValue::Array(slots) = state.data.get_ref() else {
                anyhow::bail!("expected root state array")
            };
            let Some(StateValue::Cell(stored)) = slots.get(0) else {
                anyhow::bail!("expected minted coin Cell")
            };
            let qualified = AlignedValue::from(coin.qualify(expected_index));
            ensure!(
                &**stored == &qualified,
                "finalized Cell differs from the wallet output index"
            );
            if book_all_roots {
                let Some(StateValue::Map(coin_set)) = slots.get(1) else {
                    anyhow::bail!("expected wallet coin Set")
                };
                ensure!(
                    matches!(coin_set.get(&qualified), Some(marker) if matches!(*marker, StateValue::Null)),
                    "finalized Set differs from the wallet output"
                );
                let Some(StateValue::Array(coin_list)) = slots.get(2) else {
                    anyhow::bail!("expected wallet coin List")
                };
                let Some(StateValue::Cell(head)) = coin_list.get(0) else {
                    anyhow::bail!("expected wallet coin List head")
                };
                let Some(StateValue::Array(tail)) = coin_list.get(1) else {
                    anyhow::bail!("expected wallet coin List tail")
                };
                ensure!(
                    **head == qualified
                        && tail.len() == 3
                        && matches!(tail.get(0), Some(StateValue::Null))
                        && matches!(tail.get(1), Some(StateValue::Null))
                        && matches!(tail.get(2), Some(StateValue::Cell(length)) if **length == AlignedValue::from(0u64))
                        && matches!(coin_list.get(2), Some(StateValue::Cell(length)) if **length == AlignedValue::from(1u64)),
                    "finalized List differs from one wallet output"
                );
            }

            wallet_state = wallet_state
                .apply(&wallet_keys, &offer)
                .context("apply minted user output to wallet state")?;
            let nullifier = coin.nullifier(&SenderEvidence::User(Cow::Borrowed(
                &wallet_keys.coin_secret_key,
            )));
            let wallet_coin = wallet_state
                .coins
                .get(&nullifier)
                .map(|coin| *coin)
                .context("minted coin is missing from wallet state")?;
            ensure!(
                wallet_coin == coin.qualify(expected_index),
                "wallet state returned the wrong coin or index"
            );

            let current_after_mint = binding.admit_committed_state(
                &receipt.contract_state,
                bound.expected_state(),
                &receipt.finalized_hash,
                false,
            )?;
            ensure!(
                make_funding()
                    .bind_minted_shielded_wallet(
                        &operation,
                        &current_after_mint,
                        inputs(),
                        &coin,
                        recipient,
                        encryption_key,
                        &parameters,
                        &cache,
                        &make_signer(),
                        StdRng::from_entropy(),
                    )
                    .await
                    .is_err(),
                "replayed wallet mint was accepted"
            );
            ensure!(
                node.finalized_contract_state(target.contract_address())?
                    .bytes
                    == receipt.contract_state,
                "replayed wallet mint changed contract state"
            );

            let mut evidence = json!({
                    "entrypoint": if book_all_roots {
                        "FundedWalletBookedCoinRoots.mintToWallet"
                    } else {
                        "mintToWallet"
                    },
                    "deploymentHeight": deployed.height,
                    "deploymentBlockHash": deployed.block_hash,
                    "deploymentTransaction": deployed.transaction_id,
                    "callHeight": receipt.height,
                    "callBlockHash": receipt.block_hash,
                    "callFinalizedHeight": receipt.finalized_height,
                    "callFinalizedHash": receipt.finalized_hash,
                    "callTransaction": receipt.transaction_id,
                    "finalizedStateSha256": artifacts::digest(&receipt.contract_state),
                    "contractAddress": receipt.contract_address,
                    "domain": hex::encode(domain.0),
                    "nonce": hex::encode(coin.nonce.0.0),
                    "color": hex::encode(coin.type_.0.0),
                    "value": coin.value.to_string(),
                    "recipient": hex::encode(recipient.0.0),
                    "commitment": hex::encode(commitment.0.0),
                    "mtIndex": expected_index,
                    "finalizedOutputMatchesWalletCoin": true,
                    "walletStateMatchesMintedCoin": true,
                    "cellMatchesFinalizedOutput": true,
                    "changedRecipientRejectedBeforeSubmit": true,
                    "replayRejectedBeforeSubmit": true,
                    "k": circuit.k(),
                    "bundleManifestSha256": bundle_manifest_sha256,
                    "rejected": ["changedRecipient", "replay"]
                });
            if book_all_roots {
                evidence["setMatchesFinalizedOutput"] = json!(true);
                evidence["listMatchesFinalizedOutput"] = json!(true);
                evidence["missingBookingRejectedBeforeSubmit"] = json!(true);
                evidence["oppositeRecipientTagRejectedBeforeSubmit"] = json!(true);
                evidence["rejected"] = json!([
                    "missingBooking", "oppositeRecipientTag", "changedRecipient", "replay"
                ]);
            }
            println!("{evidence}");
            Ok(())
        })
    }

    #[derive(Clone, Copy)]
    enum FundedWalletReceiveCase {
        Map,
        RawHelper,
    }

    fn run_funded_wallet_shielded_receive_localnet(case: FundedWalletReceiveCase) -> Result<()> {
        futures::executor::block_on(async {
            let setting = |name| env::var(name).with_context(|| format!("missing {name}"));
            let (receive_bundle_env, receive_manifest_env, receive_entrypoint, receive_state) =
                match case {
                    FundedWalletReceiveCase::Map => (
                        "NOCTIUM_WALLET_RECEIVE_DEPOSIT_BUNDLE",
                        "NOCTIUM_WALLET_RECEIVE_DEPOSIT_MANIFEST_SHA256",
                        "tip",
                        &br#"{"state":{"pot":[]}}"#[..],
                    ),
                    FundedWalletReceiveCase::RawHelper => (
                        "NOCTIUM_RAW_SHIELDED_CLAIMS_HELPER_RECEIVE_BUNDLE",
                        "NOCTIUM_RAW_SHIELDED_CLAIMS_HELPER_RECEIVE_MANIFEST_SHA256",
                        "helperClaimReceive",
                        &br#"{"state":{}}"#[..],
                    ),
                };
            let deposit_bundle = artifacts::verify(
                Path::new(&setting(receive_bundle_env)?),
                Some(&setting(receive_manifest_env)?),
            )?;
            let seed_tip_bundle = artifacts::verify(
                Path::new(&setting("NOCTIUM_WALLET_RECEIVE_SEED_TIP_BUNDLE")?),
                Some(&setting("NOCTIUM_WALLET_RECEIVE_SEED_TIP_MANIFEST_SHA256")?),
            )?;
            let seed_spend_bundle = artifacts::verify(
                Path::new(&setting("NOCTIUM_WALLET_RECEIVE_SEED_SPEND_BUNDLE")?),
                Some(&setting(
                    "NOCTIUM_WALLET_RECEIVE_SEED_SPEND_MANIFEST_SHA256",
                )?),
            )?;
            let deposit_circuit = IrSource::load(deposit_bundle.file(Role::Circuit)?)?;
            let seed_tip_circuit = IrSource::load(seed_tip_bundle.file(Role::Circuit)?)?;
            let seed_spend_circuit = IrSource::load(seed_spend_bundle.file(Role::Circuit)?)?;
            let cache = ProofCache::new(
                setting("NOCTIUM_WALLET_RECEIVE_PARAMETER_CACHE")?.into(),
                "https://srs.midnight.network/".parse()?,
            )?;
            let policy = NetworkPolicy {
                network_id: "undeployed".into(),
                genesis: DEVELOPMENT_GENESIS.into(),
                spec_version: 2_001_100,
                transaction_version: 4,
                profile: crate::profile::NAME.into(),
                max_dust: 10u128.pow(22),
            };
            let node = Node::connect(
                &setting("NOCTIUM_WALLET_RECEIVE_NODE")?,
                policy.clone(),
                Duration::from_secs(15),
                64 * 1024 * 1024,
                10_000,
            )?;
            let mut dust_seed = [0; 32];
            dust_seed[31] = 1;
            node.attach_dust_seed(&dust_seed)?;
            let dust = cache.dust().await?;
            let dust_parameters = cache.parameters(dust.k()).await?;
            let deposit_parameters = cache.parameters(deposit_circuit.k()).await?;
            let seed_tip_parameters = cache.parameters(seed_tip_circuit.k()).await?;
            let seed_spend_parameters = cache.parameters(seed_spend_circuit.k()).await?;
            let ttl = node.sync()?.block.tblock.to_secs() + 1800;
            let deposit_target = WitnessContractTarget::from_state_config(
                ContractBundleSet::new(vec![deposit_bundle])?,
                receive_state,
                ttl,
                &mut OsRng,
            )?;
            let seed_target = WitnessContractTarget::from_state_config(
                ContractBundleSet::new(vec![seed_tip_bundle, seed_spend_bundle])?,
                br#"{"state":{"pot":[]}}"#,
                ttl,
                &mut OsRng,
            )?;
            let deposit = deposit_target.operation(receive_entrypoint, &deposit_parameters, ttl)?;
            let seed_tip = seed_target.operation("tip", &seed_tip_parameters, ttl)?;
            let seed_spend = seed_target.operation("spend", &seed_spend_parameters, ttl)?;
            let make_funding = || {
                DevelopmentFunding::new(
                    &node,
                    &dust,
                    &dust_parameters,
                    FeePolicy {
                        max_dust: policy.max_dust,
                        margin_blocks: 3,
                        max_spends: 8,
                    },
                    StdRng::from_entropy(),
                )
            };
            let approve = |_: &UnsealedTransaction, candidate: &NetworkPolicy| *candidate == policy;
            let make_signer = || ExplicitSeal::new(approve, StdRng::from_entropy());

            let seed_snapshot = node.sync()?;
            let (_, seed_deploy_intent) = seed_target
                .deployment_intent()
                .prove(
                    CONTRACT_SEGMENT,
                    builtin_zkir::LocalProvingProvider {
                        rng: StdRng::from_entropy(),
                        resolver: &dust,
                        params: &dust_parameters,
                    },
                    &seed_snapshot.state.parameters.cost_model.runtime_cost_model,
                )
                .await
                .map_err(|error| anyhow::anyhow!("seed deployment proof: {error:?}"))?;
            let seed_deploy = BoundTransaction::prepare(
                &seed_deploy_intent,
                policy.clone(),
                &node,
                &make_funding(),
                &make_signer(),
            )
            .await?;
            let seed_deployed = finalize(&node, &seed_deploy)
                .await
                .context("finalize seed contract")?;
            let mut seed_current = seed_target
                .deployment_binding("tip")?
                .admit_committed_state(
                    &seed_deployed.contract_state,
                    seed_deploy.expected_state(),
                    &seed_deployed.finalized_hash,
                    true,
                )?;

            let deposit_snapshot = node.sync()?;
            let (_, deposit_deploy_intent) = deposit_target
                .deployment_intent()
                .prove(
                    CONTRACT_SEGMENT,
                    builtin_zkir::LocalProvingProvider {
                        rng: StdRng::from_entropy(),
                        resolver: &dust,
                        params: &dust_parameters,
                    },
                    &deposit_snapshot
                        .state
                        .parameters
                        .cost_model
                        .runtime_cost_model,
                )
                .await
                .map_err(|error| anyhow::anyhow!("deposit deployment proof: {error:?}"))?;
            let deposit_deploy = BoundTransaction::prepare(
                &deposit_deploy_intent,
                policy.clone(),
                &node,
                &make_funding(),
                &make_signer(),
            )
            .await?;
            let deposit_deployed = finalize(&node, &deposit_deploy)
                .await
                .context("finalize deposit contract")?;
            let deposit_current = deposit_target
                .deployment_binding(receive_entrypoint)?
                .admit_committed_state(
                    &deposit_deployed.contract_state,
                    deposit_deploy.expected_state(),
                    &deposit_deployed.finalized_hash,
                    true,
                )?;
            let seed_address = ContractAddress(HashOutput(
                hex::decode(
                    seed_target
                        .contract_address()
                        .strip_prefix("0x")
                        .unwrap_or(seed_target.contract_address()),
                )?
                .try_into()
                .map_err(|_| anyhow::anyhow!("wrong seed contract address size"))?,
            ));
            let deposit_address = ContractAddress(HashOutput(
                hex::decode(
                    deposit_target
                        .contract_address()
                        .strip_prefix("0x")
                        .unwrap_or(deposit_target.contract_address()),
                )?
                .try_into()
                .map_err(|_| anyhow::anyhow!("wrong deposit contract address size"))?,
            ));

            let mut shielded_rng = StdRng::from_entropy();
            let domain = HashOutput([0x42; 32]);
            let seed_coin = Info::new(
                &mut shielded_rng,
                5,
                seed_address.custom_shielded_token_type(domain),
            );
            let pre_seed_snapshot = node.sync()?;
            let seed_index = pre_seed_snapshot.state.zswap.first_free;
            let mut wallet_state = WalletState::<Db>::new();
            if seed_index > 0 {
                let update = MerkleTreeCollapsedUpdate::new(
                    &pre_seed_snapshot.state.zswap.coin_coms,
                    0,
                    seed_index - 1,
                )
                .context("build initial wallet Merkle sync")?;
                wallet_state = wallet_state
                    .apply_collapsed_update(&update)
                    .context("apply initial wallet Merkle sync")?;
            }
            let seed_tip_inputs = || {
                BTreeMap::from([
                    ("domain".into(), json!({"kind":"bytes", "values":domain.0})),
                    (
                        "nonce".into(),
                        json!({"kind":"bytes", "values":seed_coin.nonce.0.0}),
                    ),
                    (
                        "color".into(),
                        json!({"kind":"bytes", "values":seed_coin.type_.0.0}),
                    ),
                ])
            };
            let (seed_tip_bound, seed_tip_binding) = make_funding()
                .bind_minted_shielded_receive_with_binding(
                    &seed_tip,
                    &seed_current,
                    seed_tip_inputs(),
                    &seed_coin,
                    &seed_tip_parameters,
                    &cache,
                    &make_signer(),
                    StdRng::from_entropy(),
                )
                .await
                .context("bind whole-spend seed coin")?;
            let seed_tip_receipt = finalize(&node, &seed_tip_bound)
                .await
                .context("finalize whole-spend seed coin")?;
            seed_current = seed_tip_binding.admit_committed_state(
                &seed_tip_receipt.contract_state,
                seed_tip_bound.expected_state(),
                &seed_tip_receipt.finalized_hash,
                false,
            )?;

            let wallet_keys = SecretKeys::from_rng_seed(&mut shielded_rng);
            let wallet_public_key = wallet_keys.coin_public_key();
            let wallet_encryption_key = wallet_keys.enc_public_key();
            let wallet_output_index = node.sync()?.state.zswap.first_free;
            let spend_inputs = BTreeMap::from([
                (
                    "nonce".into(),
                    json!({"kind":"bytes", "values":seed_coin.nonce.0.0}),
                ),
                (
                    "recipient".into(),
                    json!({"kind":"bytes", "values":wallet_public_key.0.0}),
                ),
            ]);
            let seed_spend_bound = make_funding()
                .bind_shielded_map_spend(
                    &seed_spend,
                    &seed_current,
                    spend_inputs,
                    wallet_encryption_key,
                    &seed_spend_parameters,
                    &cache,
                    &make_signer(),
                    StdRng::from_entropy(),
                )
                .await
                .context("spend seed coin to ephemeral wallet")?;
            finalize(&node, &seed_spend_bound)
                .await
                .context("finalize seed spend")?;

            let seed_info = Info::from(&seed_coin.qualify(seed_index));
            let wallet_coin = seed_info.evolve_from(
                b"midnight:kernel:nonce_evolve",
                seed_coin.value,
                seed_coin.type_,
            );
            let tip_offer = offer_from_bound(&seed_tip_bound)?;
            let spend_offer = offer_from_bound(&seed_spend_bound)?;
            let wallet_state = wallet_state
                .apply(&wallet_keys, &tip_offer)
                .context("apply seed receive to ephemeral wallet state")?
                .apply(&wallet_keys, &spend_offer)
                .context("apply whole spend to ephemeral wallet state")?;
            let wallet_nullifier = wallet_coin.nullifier(&SenderEvidence::User(Cow::Borrowed(
                &wallet_keys.coin_secret_key,
            )));
            let wallet_qualified = wallet_state
                .coins
                .get(&wallet_nullifier)
                .map(|qualified| *qualified)
                .context("whole spend output missing from ephemeral wallet state")?;
            ensure!(
                wallet_qualified == wallet_coin.qualify(wallet_output_index),
                "wallet state assigned the wrong output index"
            );
            if matches!(case, FundedWalletReceiveCase::RawHelper) {
                let receive_index = node.sync()?.state.zswap.first_free;
                let receive_commitment =
                    wallet_coin.commitment(&Recipient::Contract(deposit_address));
                let raw_inputs = |digest| {
                    BTreeMap::from([
                        ("enabled".into(), json!(true)),
                        ("digest".into(), json!({"kind":"bytes", "values":digest})),
                    ])
                };
                let state_before_receive = node
                    .finalized_contract_state(deposit_target.contract_address())?
                    .bytes;
                ensure!(
                    state_before_receive == deposit_deployed.contract_state,
                    "raw receive contract state changed before the wallet claim"
                );

                let (_, mismatched_input) = wallet_state
                    .spend(
                        &mut shielded_rng,
                        &wallet_keys,
                        &wallet_qualified,
                        Some(GUARANTEED_SEGMENT),
                    )
                    .context("prepare raw receive digest mismatch input")?;
                let mut mismatched_digest = receive_commitment.0.0;
                mismatched_digest[0] ^= 1;
                ensure!(
                    mismatched_digest != receive_commitment.0.0,
                    "raw receive mismatch digest equals the output commitment"
                );
                let mismatch = make_funding()
                    .bind_wallet_shielded_receive(
                        &deposit,
                        &deposit_current,
                        raw_inputs(mismatched_digest),
                        &wallet_coin,
                        mismatched_input,
                        &deposit_parameters,
                        &cache,
                        &make_signer(),
                        StdRng::from_entropy(),
                    )
                    .await;
                ensure!(
                    matches!(mismatch, Err(Error::State)),
                    "one-byte raw receive digest mismatch did not fail with localnet State before submission"
                );
                ensure!(
                    node.finalized_contract_state(deposit_target.contract_address())?
                        .bytes
                        == state_before_receive,
                    "rejected raw receive digest changed contract state"
                );

                let (_, input) = wallet_state
                    .spend(
                        &mut shielded_rng,
                        &wallet_keys,
                        &wallet_qualified,
                        Some(GUARANTEED_SEGMENT),
                    )
                    .context("prepare raw receive wallet input")?;
                let input_nullifier = input.nullifier;
                let bound = make_funding()
                    .bind_wallet_shielded_receive(
                        &deposit,
                        &deposit_current,
                        raw_inputs(receive_commitment.0.0),
                        &wallet_coin,
                        input,
                        &deposit_parameters,
                        &cache,
                        &make_signer(),
                        StdRng::from_entropy(),
                    )
                    .await
                    .context("bind wallet-funded raw shielded receive claim")?;
                let receipt = finalize(&node, &bound)
                    .await
                    .context("finalize wallet-funded raw shielded receive claim")?;
                ensure!(
                    receipt.contract_state == state_before_receive,
                    "raw receive helper changed contract state"
                );

                let final_snapshot = node.sync()?;
                let (leaf, owner) = final_snapshot
                    .state
                    .zswap
                    .coin_coms
                    .index(receive_index)
                    .context("raw receive output leaf missing")?;
                ensure!(
                    leaf == receive_commitment.0 && owner.as_deref() == Some(&deposit_address),
                    "raw receive output commitment has the wrong owner or index"
                );
                ensure!(
                    final_snapshot
                        .state
                        .zswap
                        .coin_coms_set
                        .contains_key(&receive_commitment),
                    "raw receive output commitment is missing from finalized state"
                );
                ensure!(
                    final_snapshot
                        .state
                        .zswap
                        .nullifiers
                        .contains_key(&input_nullifier),
                    "raw receive input nullifier missing after finalization"
                );
                ensure!(
                    node.finalized_contract_state(deposit_target.contract_address())?
                        .bytes
                        == state_before_receive,
                    "finalized raw receive helper state differs from deployment"
                );
                println!(
                    "{}",
                    json!({
                        "entrypoint": "helperClaimReceive",
                        "seedTipHeight": seed_tip_receipt.height,
                        "receiveHeight": receipt.height,
                        "receiveTransaction": receipt.transaction_id,
                        "inputNullifier": hex::encode(input_nullifier.0.0),
                        "outputCommitment": hex::encode(receive_commitment.0.0),
                        "outputIndex": receive_index,
                        "changedDigestRejectedBeforeSubmit": true,
                        "contractStateUnchanged": true
                    })
                );
                return Ok(());
            }

            let (_, mismatched_input) = wallet_state
                .spend(
                    &mut shielded_rng,
                    &wallet_keys,
                    &wallet_qualified,
                    Some(GUARANTEED_SEGMENT),
                )
                .context("prepare mismatch input from ephemeral wallet")?;
            let mut mismatched_coin = wallet_coin;
            mismatched_coin.value += 1;
            ensure!(
                make_funding()
                    .bind_wallet_shielded_receive(
                        &deposit,
                        &deposit_current,
                        BTreeMap::from([
                            (
                                "nonce".into(),
                                json!({"kind":"bytes", "values":wallet_coin.nonce.0.0}),
                            ),
                            (
                                "color".into(),
                                json!({"kind":"bytes", "values":wallet_coin.type_.0.0}),
                            ),
                            ("amount".into(), json!(wallet_coin.value.to_string()),),
                        ]),
                        &mismatched_coin,
                        mismatched_input,
                        &deposit_parameters,
                        &cache,
                        &make_signer(),
                        StdRng::from_entropy(),
                    )
                    .await
                    .is_err(),
                "unequal-value wallet offer bound a receive"
            );
            ensure!(
                node.finalized_contract_state(deposit_target.contract_address())?
                    .bytes
                    == deposit_deployed.contract_state,
                "mismatched wallet offer changed the receive Map"
            );

            let (_, input) = wallet_state
                .spend(
                    &mut shielded_rng,
                    &wallet_keys,
                    &wallet_qualified,
                    Some(GUARANTEED_SEGMENT),
                )
                .context("prepare wallet input")?;
            let input_nullifier = input.nullifier;
            let receive_index = node.sync()?.state.zswap.first_free;
            let receive_commitment = wallet_coin.commitment(&Recipient::Contract(deposit_address));
            let inputs = || {
                BTreeMap::from([
                    (
                        "nonce".into(),
                        json!({"kind":"bytes", "values":wallet_coin.nonce.0.0}),
                    ),
                    (
                        "color".into(),
                        json!({"kind":"bytes", "values":wallet_coin.type_.0.0}),
                    ),
                    ("amount".into(), json!(wallet_coin.value.to_string())),
                ])
            };
            let bound = make_funding()
                .bind_wallet_shielded_receive(
                    &deposit,
                    &deposit_current,
                    inputs(),
                    &wallet_coin,
                    input,
                    &deposit_parameters,
                    &cache,
                    &make_signer(),
                    StdRng::from_entropy(),
                )
                .await
                .context("bind wallet-funded shielded receive")?;
            let receipt = finalize(&node, &bound)
                .await
                .context("finalize wallet-funded shielded receive")?;
            let state: ContractState<Db> = native_decode(&receipt.contract_state)?;
            let StateValue::Array(slots) = state.data.get_ref() else {
                anyhow::bail!("expected native receive state array")
            };
            let Some(StateValue::Map(coins)) = slots.get(0) else {
                anyhow::bail!("expected receive coin Map in slot 0")
            };
            ensure!(
                coins.get(&AlignedValue::from(wallet_coin.nonce)).as_deref()
                    == Some(&StateValue::Cell(Sp::new(AlignedValue::from(
                        wallet_coin.qualify(receive_index)
                    )))),
                "wallet receive Map entry lacks the Ledger-assigned output index"
            );
            let final_snapshot = node.sync()?;
            let (leaf, owner) = final_snapshot
                .state
                .zswap
                .coin_coms
                .index(receive_index)
                .context("wallet receive output leaf missing")?;
            ensure!(
                leaf == receive_commitment.0 && owner.as_deref() == Some(&deposit_address),
                "wallet receive output commitment has the wrong owner"
            );
            ensure!(
                final_snapshot
                    .state
                    .zswap
                    .nullifiers
                    .contains_key(&input_nullifier),
                "wallet input nullifier missing after finalization"
            );

            let (_, replayed_input) = wallet_state
                .spend(
                    &mut shielded_rng,
                    &wallet_keys,
                    &wallet_qualified,
                    Some(GUARANTEED_SEGMENT),
                )
                .context("prepare replay input")?;
            ensure!(
                make_funding()
                    .bind_wallet_shielded_receive(
                        &deposit,
                        &deposit_current,
                        inputs(),
                        &wallet_coin,
                        replayed_input,
                        &deposit_parameters,
                        &cache,
                        &make_signer(),
                        StdRng::from_entropy(),
                    )
                    .await
                    .is_err(),
                "spent wallet input replay bound another receive"
            );
            ensure!(
                node.finalized_contract_state(deposit_target.contract_address())?
                    .bytes
                    == receipt.contract_state,
                "replayed wallet input changed the receive Map"
            );
            println!(
                "{}",
                json!({
                    "seedTipHeight": seed_tip_receipt.height,
                    "depositHeight": receipt.height,
                    "depositTransaction": receipt.transaction_id,
                    "inputNullifier": hex::encode(input_nullifier.0.0),
                    "outputCommitment": hex::encode(receive_commitment.0.0),
                    "outputIndex": receive_index,
                    "value": wallet_coin.value.to_string(),
                    "rejected": ["unequalValue", "replayedInput"]
                })
            );
            Ok(())
        })
    }

    #[test]
    #[ignore = "requires generated receive and whole-spend bundles and an isolated development node"]
    fn funded_wallet_shielded_receive_localnet() -> Result<()> {
        run_funded_wallet_shielded_receive_localnet(FundedWalletReceiveCase::Map)
    }

    #[test]
    #[ignore = "requires RawShieldedClaims.helperClaimReceive and ShieldedSpend bundles on an isolated development node"]
    fn funded_wallet_raw_shielded_receive_helper_localnet() -> Result<()> {
        run_funded_wallet_shielded_receive_localnet(FundedWalletReceiveCase::RawHelper)
    }
}
