use anyhow::{Context, Result, ensure};
use ledger::structure::{ContractAction, PedersenDowngradeable, ProofVersioned, Transaction};
use noctium_runtime::{
    Db, Plan,
    artifacts::{Role, VerifiedBundle},
    client::{BoundTransaction, ContractEvent},
    deployment_audit::{decode, encode, hash},
    funding::{CONTRACT_SEGMENT, SealedTransaction},
    ledger_fields,
    localnet::Node,
    replay_state,
};
use onchain_runtime::state::{
    ContractMaintenanceVerifyingKey, ContractOperation, ContractState, EntryPointBuf,
};
use serde_json::{Value as Json, json};
use transient_crypto::{commitment::PureGeneratorPedersen, proofs::PARAMS_VERIFIER};

pub struct Audit {
    plan: Plan,
    expected: Json,
    initial: ContractState<Db>,
    manifest: Json,
    circuit: Json,
}

fn stop() -> EntryPointBuf {
    EntryPointBuf(b"stop".to_vec())
}

fn matches(expected: &Json, actual: &Json) -> Result<()> {
    ensure!(expected == actual, "EitherKey expectation mismatch");
    Ok(())
}

impl Audit {
    pub fn new(expected: &Json, bundle: &VerifiedBundle) -> Result<Self> {
        let plan: Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
        ensure!(
            plan.state
                .iter()
                .map(|d| d.name.as_str())
                .eq(["A", "B", "stopped"]),
            "wrong slot order"
        );
        let key = bundle.file(Role::VerifierKey)?;
        let mut initial = ContractState::<Db>::default();
        initial.data = replay_state(&plan, &serde_json::from_value(expected["cells"].clone())?)?;
        initial.operations = initial
            .operations
            .insert(stop(), ContractOperation::new(Some(decode(key)?), None));
        let audit = Self {
            plan,
            expected: expected.clone(),
            initial,
            manifest: json!(hash(&noctium_runtime::artifacts::manifest_bytes(
                bundle.manifest()
            )?)),
            circuit: json!(hash(bundle.file(Role::Circuit)?)),
        };
        let identity = audit.identity(&audit.initial)?;
        ensure!(
            identity["cells"]["stopped"] == false,
            "expected running state"
        );
        audit.check_observations(None)?;
        audit.check_state(&audit.initial, false)?;
        Ok(audit)
    }

    fn check_observations(&self, fields: Option<&Json>) -> Result<()> {
        matches(&self.expected["manifestSha256"], &self.manifest)?;
        matches(&self.expected["circuitSha256"], &self.circuit)?;
        if let Some(observed) = fields {
            matches(&self.expected["fields"], observed)?;
        }
        Ok(())
    }

    fn identity(&self, state: &ContractState<Db>) -> Result<Json> {
        let mut operations = vec![];
        for entry in state.operations.iter() {
            let key = entry.1.v4_vk().context("missing v4 key")?;
            operations.push(json!({"name":std::str::from_utf8(&entry.0.0)?, "verifierSha256":hash(&encode(key)?)}));
        }
        let authority = &state.maintenance_authority;
        Ok(
            json!({"operations":operations,"cells":ledger_fields(&self.plan,&state.data)?,
            "authority":{"committee":authority.committee,"threshold":authority.threshold,"counter":authority.counter}}),
        )
    }

    pub fn observe(&self, node: &Node, tx: &BoundTransaction) -> Result<()> {
        let receipt = node
            .finalized_receipt(tx)?
            .context("missing finalized transaction")?;
        tx.check_receipt(&receipt)?;
        let head = node.finalized_contract_state(tx.contract_address())?;
        ensure!(
            head.height >= receipt.height && head.bytes == receipt.contract_state,
            "head and inclusion state differ"
        );
        let actual: ContractState<Db> = decode(&head.bytes)?;
        let parts = match tx.event() {
            ContractEvent::Deploy => Json::Null,
            ContractEvent::Call => self.verify(tx, &actual)?,
            _ => anyhow::bail!("unexpected maintenance"),
        };
        self.check_state(&actual, tx.event() == ContractEvent::Call)?;
        if tx.event() == ContractEvent::Deploy {
            ensure!(
                encode(&self.initial)? == head.bytes,
                "initial state bytes differ"
            );
        }
        let report = json!({"audit":format!("{:?}",tx.event()),"address":tx.contract_address(),
            "height":head.height,"head":head.block_hash,"state":hash(&head.bytes),"parts":parts,
            "transaction":receipt.transaction_id,"block":receipt.block_hash,"index":receipt.extrinsic_index});
        println!("{report}");
        eprintln!("{report}");
        Ok(())
    }

    fn check_state(&self, actual: &ContractState<Db>, stopped: bool) -> Result<()> {
        let mut expected = self.initial.clone();
        let mut identity = self.expected.clone();
        let object = identity.as_object_mut().context("missing record")?;
        for key in ["manifestSha256", "circuitSha256", "fields"] {
            object.remove(key);
        }
        if stopped {
            identity["cells"]["stopped"] = json!(true);
            expected.data = replay_state(
                &self.plan,
                &serde_json::from_value(identity["cells"].clone())?,
            )?;
        }
        matches(&identity, &self.identity(actual)?)?;
        ensure!(
            expected.operations == actual.operations
                && expected.maintenance_authority == actual.maintenance_authority,
            "operation revision mismatch"
        );
        ensure!(
            expected.data.get_ref() == actual.data.get_ref() && actual.balance.is_empty(),
            "wrong cells or balance"
        );
        Ok(())
    }

    fn verify(&self, tx: &BoundTransaction, state: &ContractState<Db>) -> Result<Json> {
        let native: SealedTransaction = decode(tx.bytes())?;
        let Transaction::Standard(stx) = native else {
            anyhow::bail!("expected standard transaction")
        };
        let intent = stx
            .intents
            .get(&CONTRACT_SEGMENT)
            .context("missing intent")?;
        ensure!(intent.actions.len() == 1, "expected one action");
        let Some(ContractAction::Call(call)) = intent.actions.iter_deref().next() else {
            anyhow::bail!("missing call")
        };
        ensure!(
            call.entry_point == stop() && hex::encode(call.address.0.0) == tx.contract_address(),
            "wrong operation or address"
        );
        let ProofVersioned::V4(proof) = &call.proof else {
            anyhow::bail!("expected V4 proof")
        };
        let inputs = call.public_inputs(
            <PureGeneratorPedersen as PedersenDowngradeable<Db>>::downgrade(
                &intent.binding_commitment,
            ),
        )?;
        let operation = state.operations.get(&stop()).context("missing stop")?;
        let key = operation.v4_vk().context("missing stop verifier")?;
        key.verify(&PARAMS_VERIFIER, proof, inputs.iter().copied())?;
        ensure!(inputs.len() > 2, "missing public instructions");
        let mut changed = inputs.clone();
        changed[2] = changed[2] + transient_crypto::curve::Fr::from(1u64);
        ensure!(
            matches!(key.verify(&PARAMS_VERIFIER, proof, changed.into_iter()), Err(reason) if reason.to_string().contains("Invalid outer proof")),
            "proof accepted a changed instruction"
        );
        let fields: Vec<_> = inputs[2..]
            .iter()
            .map(|f| num_bigint::BigUint::from_bytes_le(&f.as_le_bytes()).to_str_radix(16))
            .collect();
        self.check_observations(Some(&json!(fields)))?;
        let mut offset = 0;
        let mut parts = json!({});
        for (name, transcript) in [
            ("guaranteed", &call.guaranteed_transcript),
            ("fallible", &call.fallible_transcript),
        ] {
            parts[name] = if let Some(t) = transcript {
                let end = offset + t.public_inputs_len();
                let part = json!({"operations":t.program.len(),"fields":fields.get(offset..end).context("invalid partition")?});
                offset = end;
                part
            } else {
                Json::Null
            };
        }
        ensure!(offset == fields.len(), "incomplete instruction partition");
        Ok(parts)
    }
}

pub(super) fn check(work: &std::path::Path) -> Result<()> {
    challenges::every_expectation_is_required(work)?;
    challenges::a_deployment_with_one_key_is_refused(work)
}

mod challenges {
    use super::*;

    fn faults(value: &Json) -> Vec<Json> {
        let mut variants = vec![];
        match value {
            Json::Object(map) => {
                let mut extra = value.clone();
                extra["extra"] = json!(true);
                variants.push(extra);
                for (key, child) in map {
                    let mut missing = map.clone();
                    missing.remove(key);
                    variants.push(Json::Object(missing));
                    for replacement in faults(child) {
                        let mut changed = value.clone();
                        changed[key] = replacement;
                        variants.push(changed);
                    }
                }
            }
            Json::Array(items) => {
                for i in 0..=items.len() {
                    let mut extra = items.clone();
                    extra.insert(i, json!({"name":"other"}));
                    variants.push(Json::Array(extra));
                    if i == items.len() {
                        break;
                    }
                    let mut missing = items.clone();
                    missing.remove(i);
                    variants.push(Json::Array(missing));
                    for replacement in faults(&items[i]) {
                        let mut changed = items.clone();
                        changed[i] = replacement;
                        variants.push(Json::Array(changed));
                    }
                }
            }
            Json::Bool(b) => variants.push(json!(!b)),
            Json::Number(n) => variants.push(json!(n.as_u64().unwrap() ^ 1)),
            Json::String(s) => variants.push(json!(if s == "stop" {
                "start".to_owned()
            } else {
                format!("{}{}", if s.starts_with('0') { "1" } else { "0" }, &s[1..])
            })),
            Json::Null => variants.push(json!(false)),
        }
        variants.push(Json::Null);
        variants
    }

    fn offline(work: &std::path::Path) -> Result<(Json, Audit)> {
        let record: Json = serde_json::from_slice(&std::fs::read(work.join("expected.json"))?)?;
        let manifest = record["manifestSha256"]
            .as_str()
            .context("missing digest")?;
        let bundle = noctium_runtime::artifacts::verify(&work.join("bundle"), Some(manifest))?;
        let audit = Audit::new(&record, &bundle)?;
        Ok((record, audit))
    }

    pub(super) fn a_deployment_with_one_key_is_refused(work: &std::path::Path) -> Result<()> {
        let (_, audit) = offline(work)?;
        let mut deployed = audit.initial.clone();
        audit.check_state(&deployed, false)?;
        let key = base_crypto::schnorr::SigningKey::sample(rand::rngs::OsRng).verifying_key();
        deployed.maintenance_authority.committee =
            vec![ContractMaintenanceVerifyingKey::Schnorr(key)];
        let reason = audit
            .check_state(&deployed, false)
            .err()
            .context("accepted a deployment that one key can replace")?;
        ensure!(
            reason.to_string() == "EitherKey expectation mismatch",
            "unexpected refusal: {reason}"
        );
        println!("refused a deployment with one maintenance key");
        Ok(())
    }

    pub(super) fn every_expectation_is_required(work: &std::path::Path) -> Result<()> {
        let (record, mut audit) = offline(work)?;
        let lean: Json = serde_json::from_slice(&std::fs::read(work.join("lean.json"))?)?;
        audit.check_observations(Some(&lean["fields"]))?;
        let observed = audit.initial.clone();
        audit.check_state(&observed, false)?;
        let changed = faults(&record);
        for fault in &changed {
            audit.expected = fault.clone();
            let result = audit
                .check_state(&observed, false)
                .and_then(|_| audit.check_observations(Some(&lean["fields"])));
            let reason = result.err().context("accepted changed expectation")?;
            ensure!(
                matches!(
                    reason.to_string().as_str(),
                    "EitherKey expectation mismatch" | "missing record"
                ),
                "unexpected refusal: {reason}"
            );
        }
        println!(
            "refused {} changes to the deployment and instruction expectations",
            changed.len()
        );
        Ok(())
    }
}
