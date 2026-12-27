use super::*;
use crate::bundles::{Fixture, emitted_recipe};

const UPDATE: &str = "update";
const CONTRACTS: [&str; 6] = [
    "Layout15",
    "Layout16",
    "Layout17",
    "Layout225",
    "Layout226",
    "LayoutOpaque",
];

fn published_parameters() -> TrustedParameters {
    let file = env::var_os("NOCTIUM_STAGED_LAYOUTS_PROOF_PARAMETERS").unwrap();
    TrustedParameters::from_bytes(
        &std::fs::read(file).unwrap(),
        9,
        "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
    )
    .unwrap()
}

fn assembled(contract: &str, parameters: &TrustedParameters) -> Fixture {
    let emitted = PathBuf::from(env::var_os("NOCTIUM_STAGED_LAYOUTS_DIR").unwrap());
    let bundles = Fixture::new();
    for version in ["prior", "replacement"] {
        let recipe = emitted_recipe(
            &format!("tests/staged-layouts/{version}/StagedLayouts.lean"),
            &emitted.join(version),
            &format!("{contract}.{UPDATE}"),
        );
        artifacts::assemble(recipe, parameters, &bundles.path(version)).unwrap();
    }
    bundles
}

fn values(plan: &Plan, written: &str) -> BTreeMap<String, Json> {
    let note = serde_json::json!({"kind": "opaqueBytes", "values": [0, 255, 0]});
    let mut values = BTreeMap::new();
    let mut numbers = Vec::new();
    for declaration in &plan.state {
        if declaration.kind["cell"] == "OpaqueBytes" {
            values.insert(declaration.name.clone(), note.clone());
        } else {
            values.insert(declaration.name.clone(), Json::from("0"));
            numbers.push(declaration.name.clone());
        }
    }
    for name in [0, numbers.len() / 2, numbers.len() - 1].map(|index| &numbers[index]) {
        values.insert(name.clone(), written.into());
    }
    values
}

struct Upgrade {
    target: WitnessContractTarget,
    ledger: LedgerState<Db>,
    current: CurrentStateContext,
    owner: SigningKey,
    parameters: TrustedParameters,
    rng: StdRng,
}

impl Upgrade {
    fn deployed(bundles: &Fixture, plan: &Plan, parameters: TrustedParameters) -> Self {
        let mut rng = StdRng::seed_from_u64(2701);
        let owner = SigningKey::sample(&mut rng);
        let arguments = match values(plan, "0").remove("note") {
            Some(note) => serde_json::json!({"memo":note}),
            None => serde_json::json!({}),
        };
        let config = serde_json::json!({"state": arguments});
        let prior = bundles.verified("prior");
        prior.check_keys(&parameters).unwrap();
        let target = WitnessContractTarget::from_staged_verifier_replacement_config(
            ContractBundleSet::new(vec![bundles.verified("replacement")]).unwrap(),
            &prior,
            &serde_json::to_vec(&config).unwrap(),
            owner.verifying_key(),
            TTL,
            &mut rng,
        )
        .unwrap();
        target.check_keys(&parameters).unwrap();
        let ledger = apply(
            &LedgerState::<Db>::new("local-test"),
            &transaction(target.deployment_intent().unwrap().clone()),
        );
        let address = parse_contract_address(target.contract_address()).unwrap();
        let raw = encode(&ledger.index(address).unwrap()).unwrap();
        let current = target
            .deployment_binding(UPDATE)
            .unwrap()
            .admit_committed_state(&raw, &raw, &artifacts::digest(&raw), true)
            .unwrap();
        Self {
            target,
            ledger,
            current,
            owner,
            parameters,
            rng,
        }
    }

    fn call(&mut self, bundle: &VerifiedBundle, value: &str) {
        let call = proved_call(
            &self.target,
            &self.current,
            bundle,
            &self.parameters,
            value,
            &mut self.rng,
        );
        let verified = call
            .well_formed(&self.ledger, strictness(), Timestamp::from_secs(0))
            .unwrap();
        let context = TransactionContext {
            ref_state: self.ledger.clone(),
            block_context: BlockContext::default(),
            whitelist: None,
        };
        let (after, result) = self.ledger.apply(&verified, &context);
        assert!(
            matches!(result, TransactionResult::Success(_)),
            "{result:?}"
        );
        self.ledger = after;
        let address = parse_contract_address(self.target.contract_address()).unwrap();
        self.current.state = self.ledger.index(address).unwrap();
        self.current.state_bytes = encode(&self.current.state).unwrap();
    }

    fn maintain(&mut self, action: Json) -> Result<()> {
        let proposal = self
            .target
            .propose_maintenance(&self.current, &request(action))?;
        let (intent, binding) = proposal.sign(&self.owner, &mut self.rng)?;
        let data = self.current.state.data.clone();
        self.ledger = apply(&self.ledger, &transaction(intent));
        let address = parse_contract_address(self.target.contract_address()).unwrap();
        let raw = encode(&self.ledger.index(address).unwrap()).unwrap();
        self.current = binding
            .admit_committed_state(&raw, &raw, &artifacts::digest(&raw), false)
            .unwrap();
        assert_eq!(
            self.current.state.data, data,
            "maintenance never writes data"
        );
        assert!(
            self.target
                .inner
                .admits_maintenance_successor(&self.current.state)
        );
        Ok(())
    }
}

fn upgrade_after_a_call(contract: &str) -> Result<()> {
    let parameters = published_parameters();
    let bundles = assembled(contract, &parameters);
    let plan: Plan =
        serde_json::from_slice(bundles.verified("prior").file(Role::Plan).unwrap()).unwrap();
    let mut upgrade = Upgrade::deployed(&bundles, &plan, parameters);
    for (version, value, action) in [
        (
            "prior",
            "14",
            serde_json::json!({"kind": "replaceVerifier", "operation": UPDATE}),
        ),
        ("replacement", "15", serde_json::json!({"kind": "lock"})),
    ] {
        upgrade.call(&bundles.verified(version), value);
        let expected = crate::create_state(&plan, &values(&plan, value)).unwrap();
        assert_eq!(upgrade.current.state.data, expected, "{contract}");
        upgrade.maintain(action)?;
    }
    let authority = &upgrade.current.state.maintenance_authority;
    assert!(authority.committee.is_empty() && authority.counter == 2);
    let operation = upgrade
        .target
        .operation(UPDATE, &upgrade.parameters, TTL)
        .unwrap();
    assert!(operation.context_matches(&upgrade.current));
    Ok(())
}

#[test]
#[ignore = "requires the emitted StagedLayouts circuits and the K9 parameters"]
fn a_contract_of_every_root_layout_is_upgraded_and_locked_after_a_call() {
    let results = CONTRACTS.map(|contract| (contract, upgrade_after_a_call(contract)));
    assert_eq!(results, CONTRACTS.map(|contract| (contract, Ok(()))));
}
