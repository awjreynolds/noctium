#[path = "hosted/values.rs"]
mod values;
use super::Fields;
use anyhow::{Context, Result, ensure};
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum WitnessFailure {
    WitnessInput,
    WitnessRequest,
    WitnessResult,
    WalletRead,
    WitnessCompletion,
    WalletJournal,
}

impl std::fmt::Display for WitnessFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let message = match self {
            Self::WitnessInput => "Missing witness input. Supply each declared argument.",
            Self::WitnessRequest => "Witness request failed. Check the order of witness calls.",
            Self::WitnessResult => "Invalid witness result. Check the declared return type.",
            Self::WalletRead => "Wallet read failed. Set up the required private state.",
            Self::WitnessCompletion => {
                "Witness completion failed. Check the witness inputs and steps."
            }
            Self::WalletJournal => "Private state differs. Check the wallet writes in this test.",
        };
        write!(f, "[{self:?}] {message}")
    }
}

impl std::error::Error for WitnessFailure {}

pub(super) struct WalletCall<'a> {
    pub operation: &'a str,
    pub inputs: &'a Fields,
    pub wallet: &'a Fields,
    pub wallet_after: &'a Fields,
    pub requests: &'a [Json],
    pub rule: Option<&'a str>,
    pub refused: bool,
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

    pub(super) fn check(&self, call: &WalletCall, index: usize, address: &str) -> Result<Json> {
        let attempt = format!("{index:064x}");
        let registry = values::registry(&self.binding)?;
        let mut inputs = Fields::new();
        for row in rows(&self.binding, "inputBindings")? {
            let key = label(row, "name")?;
            let value = values::assemble(&registry, row, label(row, "type")?, call.inputs)
                .context(WitnessFailure::WitnessInput)?;
            ensure!(
                inputs.insert(key.into(), value).is_none(),
                "duplicate witness input"
            );
        }
        let mut session = Session::from_json_with_invocation_target(
            self.control.clone(),
            inputs,
            host::Context::for_control_plan(&self.control, "replay", "r0", &attempt)?,
            Some(&self.digest),
            Some(InvocationTarget {
                contract_address: address.to_owned(),
                entrypoint: call.operation.to_owned(),
            }),
        )?;
        let calls = rows(&self.binding, "calls")?;
        let mut recorded = call.requests.iter();
        let mut next = 0;
        loop {
            let status = session
                .advance()
                .context(WitnessFailure::WitnessRequest)
                .context(WitnessStep(next + 1))?;
            if status["status"] == "failed" {
                let rule = call.rule.context("unexpected wallet failure")?;
                ensure!(
                    status["error"]["code"] == "execution_rejected"
                        && status["error"]["message"].as_str() == Some(rule)
                        && recorded.next().is_none(),
                    "wallet assertion mismatch"
                );
                return Ok(json!({}));
            }
            if status["status"] == "completed" {
                ensure!(
                    recorded.next().is_none() && call.rule.is_none(),
                    "wallet trace mismatch"
                );
                break;
            }
            ensure!(status["status"] == "need_host", "private control execution");
            let ordinal = session.pending_native_ordinal()?;
            ensure!(ordinal >= next, "witness order");
            next = ordinal + 1;
            (|| -> Result<()> {
                let row = calls.get(ordinal).context("missing witness binding")?;
                let req = &status["request"];
                ensure!(req["name"] == row["name"], WitnessFailure::WitnessRequest);
                let private = session.private_request().context(WitnessFailure::WalletRead)?;
                let expected = recorded.next().context(WitnessFailure::WitnessRequest)?;
                ensure!(
                    expected
                        == &json!({"name":req["name"],"ordinal":ordinal,"arguments":private["arguments"]}),
                    WitnessFailure::WitnessRequest
                );
                let value = if req["operation"] == host::READ {
                    let key = label(&private["arguments"], "key")?;
                    private["invocationWrites"]
                        .get(key)
                        .and_then(|write| write.get("value"))
                        .or_else(|| call.wallet.get(key))
                        .context(WitnessFailure::WalletRead)?
                        .clone()
                } else {
                    values::assemble(&registry, row, label(row, "resultType")?, call.inputs).context(WitnessFailure::WitnessResult)?
                };
                session.resume_typed(serde_json::from_value(json!({
                    "protocolVersion":2,"requestId":req["requestId"],"attemptId":attempt,"outcome":"value",
                    "operation":req["operation"],"capability":req["capability"],"schema":req["schema"],"value":value
                }))?).context(WitnessFailure::WitnessResult)?;
                Ok(())
            })().context(WitnessStep(ordinal + 1))?;
        }
        committed(call, &session.private_completion(&self.relation)?)
    }
}

fn committed(call: &WalletCall, completion: &Json) -> Result<Json> {
    ensure!(
        completion["inputs"] == json!(call.inputs),
        WitnessFailure::WitnessCompletion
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
    ensure!(&wallet == call.wallet_after, WitnessFailure::WalletJournal);
    Ok(completion["hostWrites"].clone())
}
