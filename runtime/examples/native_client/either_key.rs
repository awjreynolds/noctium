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
use std::io::Write;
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

fn matches(part: &str, expected: &Json, actual: &Json) -> Result<()> {
    ensure!(
        expected == actual,
        "EitherKey: {part} differs from the offline expectation"
    );
    Ok(())
}

fn names(operations: &Json) -> Json {
    match operations.as_array() {
        Some(items) => items.iter().map(|item| item["name"].clone()).collect(),
        None => Json::Null,
    }
}

const PARTS: [&str; 6] = [
    "authority",
    "cells",
    "circuitSha256",
    "fields",
    "manifestSha256",
    "operations",
];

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
        audit.check_state(&audit.expected, &audit.initial, false)?;
        Ok(audit)
    }

    fn check_observations(&self, fields: Option<&Json>) -> Result<()> {
        matches(
            "the bundle manifest",
            &self.expected["manifestSha256"],
            &self.manifest,
        )?;
        matches(
            "the circuit file",
            &self.expected["circuitSha256"],
            &self.circuit,
        )?;
        if let Some(observed) = fields {
            matches(
                "the list of public instructions",
                &self.expected["fields"],
                observed,
            )?;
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
        self.check_state(&self.expected, &actual, tx.event() == ContractEvent::Call)?;
        let refused = if tx.event() == ContractEvent::Deploy {
            ensure!(
                encode(&self.initial)? == head.bytes,
                "initial state bytes differ"
            );
            self.refusals(&actual)?
        } else {
            Json::Null
        };
        let report = json!({"audit":format!("{:?}",tx.event()),"address":tx.contract_address(),
            "height":head.height,"head":head.block_hash,"state":hash(&head.bytes),"parts":parts,"refused":refused,
            "verifier":self.identity(&actual)?["operations"][0]["verifierSha256"],
            "transaction":receipt.transaction_id,"block":receipt.block_hash,"included":receipt.height,"index":receipt.extrinsic_index});
        println!("{report}");
        eprintln!("{report}");
        Ok(())
    }

    fn check_state(
        &self,
        expected: &Json,
        actual: &ContractState<Db>,
        stopped: bool,
    ) -> Result<()> {
        let mut found = expected.as_object().context("missing record")?.clone();
        let mut parts: Vec<_> = found.keys().map(String::as_str).collect();
        parts.sort_unstable();
        ensure!(parts == PARTS, "EitherKey: another list of expectations");
        let mut data = self.initial.data.clone();
        if stopped {
            found["cells"]["stopped"] = json!(true);
            data = replay_state(&self.plan, &serde_json::from_value(found["cells"].clone())?)?;
        }
        let identity = self.identity(actual)?;
        let state = if stopped {
            "the state after the stop"
        } else {
            "the first state"
        };
        matches(
            "the list of installed operations",
            &names(&found["operations"]),
            &names(&identity["operations"]),
        )?;
        for (part, key) in [
            ("the installed verifier key", "operations"),
            (state, "cells"),
            ("the maintenance authority", "authority"),
        ] {
            matches(part, &found[key], &identity[key])?;
        }
        ensure!(
            self.initial.operations == actual.operations
                && self.initial.maintenance_authority == actual.maintenance_authority,
            "operation revision mismatch"
        );
        ensure!(
            data.get_ref() == actual.data.get_ref() && actual.balance.is_empty(),
            "wrong cells or balance"
        );
        Ok(())
    }

    fn refusals(&self, actual: &ContractState<Db>) -> Result<Json> {
        let mut refused = json!({});
        for (name, place, part) in [
            (
                "verifierKey",
                "/operations/0/verifierSha256",
                "the installed verifier key",
            ),
            ("stopped", "/cells/stopped", "the first state"),
            ("fingerprintA", "/cells/A/values/0", "the first state"),
            ("fingerprintB", "/cells/B/values/0", "the first state"),
        ] {
            let mut changed = self.expected.clone();
            let value = changed
                .pointer_mut(place)
                .context("missing expected value")?;
            *value = match value {
                Json::Bool(bit) => json!(!*bit),
                Json::Number(byte) => json!(byte.as_u64().context("expected a byte")? ^ 1),
                _ => json!("0".repeat(64)),
            };
            let reason = self
                .check_state(&changed, actual, false)
                .err()
                .with_context(|| format!("accepted another {name}"))?
                .to_string();
            ensure!(
                reason == format!("EitherKey: {part} differs from the offline expectation"),
                "another refusal of a changed {name}: {reason}"
            );
            refused[name] = json!(reason);
        }
        Ok(refused)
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
    challenges::another_deployment_is_refused(work)?;
    challenges::write_expected_readback(work)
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

    pub(super) fn write_expected_readback(work: &std::path::Path) -> Result<()> {
        let (record, audit) = offline(work)?;
        let readback = json!({"verifier":record["operations"][0]["verifierSha256"],
            "state":hash(&encode(&audit.initial)?)});
        std::fs::File::create_new(work.join("readback.json"))?
            .write_all(&serde_json::to_vec(&readback)?)?;
        println!("expected readback {readback}");
        Ok(())
    }

    pub(super) fn another_deployment_is_refused(work: &std::path::Path) -> Result<()> {
        let (record, audit) = offline(work)?;
        audit.check_state(&record, &audit.initial, false)?;
        audit.refusals(&audit.initial)?;
        let changed = |change: &dyn Fn(&mut ContractState<Db>)| {
            let mut deployed = audit.initial.clone();
            change(&mut deployed);
            deployed
        };
        let mut stopped = record["cells"].clone();
        stopped["stopped"] = json!(true);
        let stopped = replay_state(&audit.plan, &serde_json::from_value(stopped)?)?;
        let key = base_crypto::schnorr::SigningKey::sample(rand::rngs::OsRng).verifying_key();
        for (deployed, reason) in [
            (
                changed(&|state| state.operations = Default::default()),
                "EitherKey: the list of installed operations differs from the offline expectation",
            ),
            (
                changed(&|state| {
                    state.operations = state
                        .operations
                        .insert(stop(), ContractOperation::new(None, None));
                }),
                "missing v4 key",
            ),
            (
                changed(&|state| state.data = stopped.clone()),
                "EitherKey: the first state differs from the offline expectation",
            ),
            (
                changed(&|state| {
                    state.maintenance_authority.committee =
                        vec![ContractMaintenanceVerifyingKey::Schnorr(key.clone())];
                }),
                "EitherKey: the maintenance authority differs from the offline expectation",
            ),
        ] {
            let found = audit
                .check_state(&record, &deployed, false)
                .err()
                .with_context(|| format!("accepted a deployment, expected: {reason}"))?;
            ensure!(found.to_string() == reason, "unexpected refusal: {found}");
            println!("refused a deployment: {reason}");
        }
        Ok(())
    }

    pub(super) fn every_expectation_is_required(work: &std::path::Path) -> Result<()> {
        let (record, mut audit) = offline(work)?;
        let lean: Json = serde_json::from_slice(&std::fs::read(work.join("lean.json"))?)?;
        audit.check_observations(Some(&lean["fields"]))?;
        let observed = audit.initial.clone();
        let mut count = 0;
        for fault in faults(&record) {
            let part = match PARTS
                .iter()
                .find(|part| fault.get(part).is_some() && fault.get(part) != record.get(part))
            {
                None => vec!["missing record", "EitherKey: another list of expectations"],
                Some(&"operations") => vec![
                    "the list of installed operations",
                    "the installed verifier key",
                ],
                Some(&"cells") => vec!["the first state"],
                Some(&"authority") => vec!["the maintenance authority"],
                Some(&"circuitSha256") => vec!["the circuit file"],
                Some(&"manifestSha256") => vec!["the bundle manifest"],
                Some(_) => vec!["the list of public instructions"],
            };
            audit.expected = fault.clone();
            let reason = audit
                .check_state(&fault, &observed, false)
                .and_then(|_| audit.check_observations(Some(&lean["fields"])))
                .err()
                .context("accepted changed expectation")?
                .to_string();
            ensure!(
                part.iter().any(|part| reason == *part
                    || reason == format!("EitherKey: {part} differs from the offline expectation")),
                "expected {part:?}, unexpected refusal: {reason}"
            );
            count += 1;
        }
        println!("refused {count} changes to the deployment and instruction expectations");
        Ok(())
    }
}
