use super::*;

impl Deployed {
    pub(super) fn new(seed: u64) -> (Self, CurrentStateContext) {
        Self::of(versions, seed)
    }

    pub(super) fn of(
        contract: fn(VerifyingKey, &mut StdRng) -> LayoutMigration,
        seed: u64,
    ) -> (Self, CurrentStateContext) {
        let mut rng = StdRng::seed_from_u64(seed);
        let owner = SigningKey::sample(&mut rng);
        Self::owned(contract, owner, rng)
    }

    pub(super) fn owned(
        contract: fn(VerifyingKey, &mut StdRng) -> LayoutMigration,
        owner: SigningKey,
        mut rng: StdRng,
    ) -> (Self, CurrentStateContext) {
        let migration = contract(owner.verifying_key(), &mut rng);
        let k9 = parameters();
        for target in [migration.prior(), migration.migration(), migration.next()] {
            target.check_keys(&k9).unwrap();
        }
        let ledger = apply(
            &LedgerState::<Db>::new("local-test"),
            &transaction(migration.prior().deployment_intent().unwrap().clone()),
        );
        let deployed = Self {
            migration,
            ledger,
            owner,
            k9,
            rng,
        };
        let raw = deployed.state_bytes();
        let binding = deployed.migration.prior().deployment_binding("store");
        let current = binding
            .unwrap()
            .admit_committed_state(&raw, &raw, &artifacts::digest(&raw), true)
            .unwrap();
        (deployed, current)
    }

    pub(super) fn state_bytes(&self) -> Vec<u8> {
        let address = parse_contract_address(self.migration.contract_address()).unwrap();
        encode(&self.ledger.index(address).unwrap()).unwrap()
    }

    pub(super) fn admitted(&self, binding: &ContractStateBinding) -> CurrentStateContext {
        let raw = self.state_bytes();
        binding
            .admit_committed_state(
                &raw,
                binding.expected_state(),
                &artifacts::digest(&raw),
                false,
            )
            .unwrap()
    }

    pub(super) fn target(
        &self,
        version: &WitnessContractTarget,
        name: &str,
    ) -> ContractOperationTarget {
        version.operation(name, &self.k9, TTL).unwrap()
    }

    pub(super) fn prepare(
        &mut self,
        target: &ContractOperationTarget,
        current: &mut Option<CurrentStateContext>,
        values: &[(&str, &str)],
    ) -> Result<PreparedProof> {
        let mut rng = StdRng::from_rng(&mut self.rng).unwrap();
        self.migration.prepare_call(
            target,
            current,
            &self.k9,
            inputs(values),
            &ledger::structure::INITIAL_PARAMETERS,
            &mut rng,
        )
    }

    pub(super) fn prove(&mut self, prepared: &PreparedProof) -> ProvedIntent {
        let prover = LocalProver::new(StdRng::from_rng(&mut self.rng).unwrap());
        block_on(prepared.prove(&prover, &self.k9, MAX_RESPONSE, pending())).unwrap()
    }
}
