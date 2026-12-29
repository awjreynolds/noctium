use super::{Call, Failure, Fields};
use anyhow::{Context, Result, bail, ensure};
use noctium_runtime::{
    control::{InvocationTarget, Session},
    host,
};
use serde_json::Value as Json;
use serde_json::json;
use sha2::{Digest, Sha256};

#[derive(Debug)]
pub(super) struct WitnessStep(pub usize);

impl std::fmt::Display for WitnessStep {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "witness step {}", self.0)
    }
}

pub(super) struct Hosted {
    control: Json,
    binding: Json,
    relation: Json,
    digest: String,
}

fn label<'a>(row: &'a Json, key: &str) -> Result<&'a str> {
    row[key].as_str().context("missing witness field")
}

fn rows<'a>(row: &'a Json, key: &str) -> Result<&'a [Json]> {
    Ok(row[key].as_array().context("missing witness rows")?)
}

impl Hosted {
    pub(super) fn new(control: Json, name: &str, op: &str, circuit: &[u8]) -> Result<Self> {
        let text = label(&control, "binding")?;
        let digest = hex::encode(Sha256::digest(text.as_bytes()));
        let binding: Json = serde_json::from_str(text)?;
        let relation: Json = serde_json::from_slice(circuit)?;
        ensure!(
            binding["target"]["contractName"] == name
                && binding["target"]["entrypoint"] == op
                && binding["nativeRelation"] == relation,
            "witness relation mismatch"
        );
        Ok(Self {
            control,
            binding,
            relation,
            digest,
        })
    }

    pub(super) fn check(&self, call: &Call, index: usize, address: &str) -> Result<Json> {
        let attempt = format!("{index:064x}");
        let mut inputs = Fields::new();
        for row in rows(&self.control, "inputs")? {
            let key = label(row, "name")?;
            inputs.insert(
                key.into(),
                call.inputs.get(key).context(Failure::WitnessInput)?.clone(),
            );
        }
        let mut session = Session::from_json_with_invocation_target(
            self.control.clone(),
            inputs,
            host::Context::for_control_plan(&self.control, "replay", "r0", &attempt)?,
            Some(&self.digest),
            Some(InvocationTarget {
                contract_address: address.to_owned(),
                entrypoint: call.operation.clone(),
            }),
        )?;
        for (step, row) in rows(&self.binding, "calls")?.iter().enumerate() {
            (|| -> Result<()> {
                let status = session.advance().context(Failure::WitnessRequest)?;
                let req = &status["request"];
                ensure!(
                    status["status"] == "need_host" && req["name"] == row["name"],
                    Failure::WitnessRequest
                );
                let [slot] = rows(row, "inputs")? else {
                    bail!(Failure::WitnessResult)
                };
                let value = if req["operation"] == host::READ {
                    let private = session.private_request().context(Failure::WalletRead)?;
                    call.wallet
                        .get(label(&private["arguments"], "key")?)
                        .context(Failure::WalletRead)?
                } else {
                    call.inputs
                        .get(slot.as_str().context("witness slot")?)
                        .context(Failure::WitnessInput)?
                };
                session.resume_typed(serde_json::from_value(json!({
                    "protocolVersion":2,"requestId":req["requestId"],"attemptId":attempt,"outcome":"value",
                    "operation":req["operation"],"capability":req["capability"],"schema":req["schema"],"value":value
                }))?).context(Failure::WitnessResult)?;
                Ok(())
            })().context(WitnessStep(step + 1))?;
        }
        ensure!(
            session.advance()?["status"] == "completed",
            Failure::WitnessCompletion
        );
        let completion = session.private_completion(&self.relation)?;
        ensure!(
            completion["inputs"] == json!(call.inputs),
            Failure::WitnessCompletion
        );
        let mut wallet = call.wallet.clone();
        if !call.refused {
            for (key, write) in completion["hostWrites"]
                .as_object()
                .context("private writes")?
            {
                wallet.insert(
                    key.clone(),
                    write.get("value").context("staged value")?.clone(),
                );
            }
        }
        ensure!(wallet == call.wallet_after, Failure::WalletJournal);
        Ok(completion["hostWrites"].clone())
    }
}
