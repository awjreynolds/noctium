//! Recheck the public record without the live chain or any private input. The contract
//! states, calls, proofs and refusal reasons all come from the recorded bytes.
use crate::common::*;
use anyhow::{Context, Result, ensure};
use base_crypto::time::Timestamp;
use coin_structure::contract::ContractAddress;
use futures::executor::block_on;
use ledger::{
    structure::{LedgerState, PedersenDowngradeable, ProofVersioned, Transaction},
    verify::WellFormedStrictness,
};
use noctium_runtime::{
    Db, Plan,
    funding::{CONTRACT_SEGMENT, SealedTransaction},
    proof::TrustedParameters,
    zkir::IrSource,
};
use onchain_runtime::{
    context::BlockContext,
    state::{ChargedState, ContractOperation, ContractState, StateValue},
};
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs};
use transient_crypto::{
    commitment::{Pedersen, PureGeneratorPedersen},
    curve::Fr,
    proofs::{ParamsVerifier, VerifierKey, Zkir},
};

/// One compiled operation with a verifier key generated again from its circuit.
struct Operation {
    name: &'static str,
    plan: Plan,
    verifier: Vec<u8>,
    key: VerifierKey,
    parameters: ParamsVerifier,
}

impl Operation {
    fn load(name: &'static str, stem: &str) -> Result<Self> {
        let pins = &pins()?["parameters"];
        let read = |suffix| {
            fs::read(root()?.join("emitted").join(format!("{stem}.{suffix}")))
                .with_context(|| format!("read {stem}.{suffix}"))
        };
        let circuit = IrSource::load(read("zkir")?.as_slice())?;
        let k = circuit.k();
        let srs = fs::read(root()?.join(format!("params/bls_midnight_2p{k}")))?;
        let trusted = TrustedParameters::from_bytes(&srs, k, text(pins, &k.to_string())?)?;
        let (_, key) = block_on(circuit.keygen(&trusted))?;
        Ok(Self {
            name,
            plan: serde_json::from_slice(&read("impact.json")?)?,
            verifier: encode(&key)?,
            key,
            parameters: ParamsVerifier::read(srs.as_slice())?,
        })
    }
}

/// Decode the numbers of a booth or quota cell, then require the exact encoding.
fn cells(data: &ChargedState<Db>) -> Result<Vec<Vec<u8>>> {
    let StateValue::Array(slots) = data.get_ref() else {
        anyhow::bail!("unexpected state root");
    };
    slots
        .iter_deref()
        .map(|slot| {
            let StateValue::Cell(cell) = slot else {
                anyhow::bail!("unexpected state slot");
            };
            Ok(cell
                .value
                .0
                .iter()
                .flat_map(|atom| atom.0.clone())
                .collect())
        })
        .collect()
}

fn total(cell: &[u8]) -> Result<u64> {
    ensure!(cell.len() <= 8, "total is too large");
    let mut bytes = [0u8; 8];
    bytes[..cell.len()].copy_from_slice(cell);
    Ok(u64::from_le_bytes(bytes))
}

struct Audit {
    operations: [Operation; 3],
    addresses: BTreeMap<String, String>,
    states: BTreeMap<String, ContractState<Db>>,
}

impl Audit {
    fn operation(&self, name: &str) -> &Operation {
        self.operations
            .iter()
            .find(|operation| operation.name == name)
            .expect("known operation")
    }

    fn total(&self, role: &str) -> Result<u64> {
        let slots = cells(&self.states[&self.addresses[role]].data)?;
        total(slots.last().context("empty state")?)
    }

    /// Rebuild the expected state of a role from its own total and require equality.
    fn check_state(&self, role: &str) -> Result<()> {
        let (name, quota) = match role {
            "booth" => ("booth", Some("quota")),
            "strayBooth" => ("booth", Some("looseQuota")),
            "looseQuota" => ("loose", None),
            _ => ("quota", None),
        };
        let operation = self.operation(name);
        let value = self.total(role)?;
        let data = match quota {
            Some(quota) => booth_data(&operation.plan, &address(&self.addresses[quota])?, value)?,
            None => quota_data(&operation.plan, value)?,
        };
        let expected = contract_state(
            data,
            &operation.plan.entrypoint,
            ContractOperation::new(Some(decode(&operation.verifier)?), None),
        )?;
        ensure!(
            self.states[&self.addresses[role]] == expected,
            "{role} state differs from its artifact"
        );
        Ok(())
    }

    /// Name the operation whose verifier accepts each call's proof for its public statement.
    fn provers(&self, transaction: &SealedTransaction) -> Result<Vec<Option<&'static str>>> {
        let Transaction::Standard(standard) = transaction else {
            anyhow::bail!("expected a standard transaction");
        };
        let intent = standard
            .intents
            .get(&CONTRACT_SEGMENT)
            .context("missing contract intent")?;
        let binding: Pedersen = <PureGeneratorPedersen as PedersenDowngradeable<Db>>::downgrade(
            &intent.binding_commitment,
        );
        calls(transaction)?
            .iter()
            .map(|call| {
                let ProofVersioned::V4(proof) = &call.proof else {
                    anyhow::bail!("unexpected proof version");
                };
                let statement: Vec<Fr> = call.public_inputs(binding)?;
                Ok(self
                    .operations
                    .iter()
                    .find(|operation| {
                        operation
                            .key
                            .verify(&operation.parameters, proof, statement.iter().copied())
                            .is_ok()
                    })
                    .map(|operation| operation.name))
            })
            .collect()
    }

    /// A ledger which holds only the recorded contracts. It has no DUST history, so the
    /// check below skips fee proofs and the balance.
    fn ledger(&self) -> Result<LedgerState<Db>> {
        let mut ledger = LedgerState::new("undeployed");
        for (contract, state) in &self.states {
            ledger.contract = ledger.contract.insert(address(contract)?, state.clone());
        }
        Ok(ledger)
    }

    fn refusal(&self, transaction: &SealedTransaction, time: u64) -> Result<String> {
        let ledger = self.ledger()?;
        let mut current = self.states.clone();
        // A valid intent can only fail when its transcripts meet the current state.
        if self.provers(transaction)?.iter().all(Option::is_some) {
            for call in calls(transaction)? {
                let state = current
                    .get_mut(&hex::encode(call.address.0.0))
                    .context("unknown contract")?;
                match run_transcripts(&call, &state.data, &ledger) {
                    Ok(data) => state.data = data,
                    Err(reason) => return Ok(reason),
                }
            }
        }
        let mut strictness = WellFormedStrictness::default();
        strictness.enforce_balancing = false;
        strictness.verify_native_proofs = false;
        let block = BlockContext {
            tblock: Timestamp::from_secs(time),
            ..Default::default()
        };
        verdict(transaction, &ledger, &block, strictness)
            .err()
            .context("the ledger rules accept a refused transaction")
    }

    /// Replay an accepted intent from the previous recorded states to the next ones.
    fn settle(&mut self, row: &Json) -> Result<Json> {
        let transaction: SealedTransaction = decode(&payload(row, "transaction")?)?;
        let provers = self.provers(&transaction)?;
        let before = self.totals(&transaction)?;
        let ledger = self.ledger()?;
        for call in calls(&transaction)? {
            let contract = hex::encode(call.address.0.0);
            let state = self.states.get_mut(&contract).context("unknown contract")?;
            state.data = run_transcripts(&call, &state.data, &ledger)
                .map_err(|reason| anyhow::anyhow!("accepted call fails: {reason}"))?;
            ensure!(
                encode(state)? == payload(&row["receipt"]["states"], &contract)?,
                "replayed state differs from the receipt"
            );
        }
        Ok(
            json!({"provedBy":provers, "before":before, "after":self.totals(&transaction)?,
            "calls":calls(&transaction)?.iter().map(describe).collect::<Vec<_>>()}),
        )
    }

    /// Tickets sold and left in the pair which the first call belongs to.
    fn totals(&self, transaction: &SealedTransaction) -> Result<[u64; 2]> {
        let first = calls(transaction)?
            .first()
            .map(|call| hex::encode(call.address.0.0))
            .context("empty intent")?;
        let (booth, quota) = if first == self.addresses["strayBooth"] {
            ("strayBooth", "looseQuota")
        } else {
            ("booth", "quota")
        };
        Ok([self.total(booth)?, self.total(quota)?])
    }

    fn admission(&self, booth: &str, quota: &str) -> Result<Option<&'static str>> {
        let at: ContractAddress = address(&self.addresses[quota])?;
        let (sell, take) = (self.operation("booth"), self.operation("quota"));
        admit(
            &self.states[&self.addresses[booth]],
            (&at, &self.states[&self.addresses[quota]]),
            (&sell.plan, &take.plan),
            (self.total(booth)?, self.total(quota)?),
            (&sell.verifier, &take.verifier),
        )
    }
}

pub fn replay() -> Result<()> {
    let record: Json = serde_json::from_slice(&fs::read(root()?.join("record.json"))?)?;
    let mut audit = Audit {
        operations: [
            Operation::load("booth", "Booth/Booth.sell")?,
            Operation::load("quota", "Quota/Quota.take")?,
            Operation::load("loose", "LooseQuota/LooseQuota.take")?,
        ],
        addresses: serde_json::from_value(record["addresses"].clone())?,
        states: BTreeMap::new(),
    };
    let mut found = serde_json::Map::new();
    let mut admissions = serde_json::Map::new();
    for row in record["steps"].as_array().context("missing steps")? {
        let step = text(row, "step")?;
        if step == "deploy" {
            let contract = &audit.addresses[text(row, "role")?];
            let state: ContractState<Db> = decode(&payload(&row["receipt"]["states"], contract)?)?;
            let transaction: SealedTransaction = decode(&payload(row, "transaction")?)?;
            ensure!(
                deployed(&transaction)? == (contract.clone(), state.clone()),
                "deployment transaction differs from its receipt"
            );
            audit.states.insert(contract.clone(), state);
            continue;
        }
        if admissions.is_empty() {
            for role in ["quota", "twinQuota", "looseQuota", "booth", "strayBooth"] {
                audit.check_state(role)?;
            }
            for (booth, quota) in [
                ("booth", "quota"),
                ("booth", "twinQuota"),
                ("booth", "looseQuota"),
                ("strayBooth", "looseQuota"),
            ] {
                let result = audit.admission(booth, quota)?;
                admissions.insert(format!("{booth}+{quota}"), json!(result));
            }
        }
        if row["outcome"] == "accepted" {
            found.insert(step.into(), audit.settle(row)?);
        } else if row["transaction"].is_string() {
            let transaction: SealedTransaction = decode(&payload(row, "transaction")?)?;
            found.insert(
                step.into(),
                json!({"provedBy":audit.provers(&transaction)?,
                    "ledgerReason":audit.refusal(&transaction, number(row, "blockTime")?)?,
                    "calls":calls(&transaction)?.iter().map(describe).collect::<Vec<_>>()}),
            );
        }
    }
    for role in ["quota", "twinQuota", "looseQuota", "booth", "strayBooth"] {
        audit.check_state(role)?;
    }
    let verifiers = audit
        .operations
        .iter()
        .map(|operation| (operation.name.to_owned(), json!(sha(&operation.verifier))));
    let report = json!({"steps":found, "admissions":admissions,
        "verifiers":serde_json::Map::from_iter(verifiers)});
    fs::write(
        root()?.join("audit.json"),
        serde_json::to_vec_pretty(&report)?,
    )?;
    Ok(())
}
