#[path = "hosted/values.rs"]
mod values;
use super::Fields;
use anyhow::{Context, Result, ensure};
use noctium_runtime::{
    control::{InvocationTarget, Session},
    host, witness,
};
use serde_json::Value as Json;
use serde_json::json;
use sha2::{Digest, Sha256};

#[derive(Debug)]
pub(super) struct Stopped {
    step: Option<usize>,
    failure: WitnessFailure,
}

impl From<WitnessFailure> for Stopped {
    fn from(failure: WitnessFailure) -> Self {
        Self {
            step: None,
            failure,
        }
    }
}

impl std::fmt::Display for Stopped {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some(step) = self.step {
            write!(f, "witness step {step}: ")?;
        }
        write!(f, "{}", self.failure)
    }
}

impl std::error::Error for Stopped {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum WitnessFailure {
    WitnessFiles,
    WitnessPlan,
    WitnessInput,
    WitnessRequest,
    WitnessResult,
    WalletRead,
    WitnessStopped,
    WitnessLimit,
    WitnessCompletion,
    WalletJournal,
}

impl std::fmt::Display for WitnessFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let message = match self {
            Self::WitnessFiles => "Witness files do not match. Rebuild into a new directory.",
            Self::WitnessPlan => {
                "Witness plan refused before its first step. Rebuild and report a repeated refusal."
            }
            Self::WitnessInput => {
                "Witness input missing or outside its type. Check each declared argument."
            }
            Self::WitnessRequest => "Witness request failed. Check the order of witness calls.",
            Self::WitnessResult => "Invalid witness result. Check the declared return type.",
            Self::WalletRead => "Wallet read failed. Set up the required private state.",
            Self::WitnessStopped => {
                "Private steps stopped. Check the ranges and the asserts without a text."
            }
            Self::WitnessLimit => "Private steps reached a limit. Use fewer steps in this call.",
            Self::WitnessCompletion => {
                "Witness completion failed. Check the witness inputs and steps."
            }
            Self::WalletJournal => "Private state differs. Check the wallet writes in this test.",
        };
        write!(f, "[{self:?}] {message}")
    }
}

/// Refuses with the given name when the condition is false.
fn require(condition: bool, failure: WitnessFailure) -> Result<(), WitnessFailure> {
    if condition { Ok(()) } else { Err(failure) }
}

/// Returns whether the host names the same cause as the recorded reason of the source.
pub(super) fn same_cause(recorded: &str, host: &str) -> bool {
    let equal: &[&str] = match recorded {
        "scalar conversion exceeds unsigned bound" => &[
            "unsigned value outside declared type",
            "aggregate vector index out of bounds",
        ],
        "inverse of zero is undefined" => &["cannot invert zero"],
        _ => return recorded == host,
    };
    equal.contains(&host)
}

/// Refuses a stop without an assertion text, unless the source stopped for the same cause.
fn unnamed_stop(cause: Option<&str>, recorded: Option<&str>) -> Result<(), WitnessFailure> {
    let cause = cause.unwrap_or_default();
    if recorded.is_some_and(|recorded| same_cause(recorded, cause)) {
        return Ok(());
    }
    Err(if cause.contains("limit") {
        WitnessFailure::WitnessLimit
    } else {
        WitnessFailure::WitnessStopped
    })
}

pub(super) struct WalletCall<'a> {
    pub operation: &'a str,
    pub inputs: &'a Fields,
    pub wallet: &'a Fields,
    pub wallet_after: &'a Fields,
    pub requests: &'a [Json],
    pub rule: Option<&'a str>,
    pub reason: Option<&'a str>,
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

    /// Returns the private writes of one recorded call, or the name of the step that stopped.
    pub(super) fn check(
        &self,
        call: &WalletCall,
        index: usize,
        address: &str,
    ) -> Result<Json, Stopped> {
        let attempt = format!("{index:064x}");
        let registry = values::registry(&self.binding).map_err(|_| WitnessFailure::WitnessFiles)?;
        let inputs = self.inputs(call, &registry)?;
        let context = host::Context::for_control_plan(&self.control, "replay", "r0", &attempt)
            .map_err(|_| WitnessFailure::WitnessFiles)?;
        let mut session = Session::from_json_with_invocation_target(
            self.control.clone(),
            inputs,
            context,
            Some(&self.digest),
            Some(InvocationTarget {
                contract_address: address.to_owned(),
                entrypoint: call.operation.to_owned(),
            }),
        )
        .map_err(|_| WitnessFailure::WitnessPlan)?;
        let calls = rows(&self.binding, "calls").map_err(|_| WitnessFailure::WitnessFiles)?;
        let mut recorded = call.requests.iter();
        let mut next = 0;
        loop {
            let at_step = |step: usize| {
                move |failure| Stopped {
                    step: Some(step),
                    failure,
                }
            };
            let status = session
                .advance()
                .map_err(|_| at_step(next + 1)(WitnessFailure::WitnessRequest))?;
            if status["status"] == "failed" {
                let Some(message) = status["error"]["message"].as_str() else {
                    unnamed_stop(session.stop_cause(), call.reason).map_err(at_step(next + 1))?;
                    require(recorded.next().is_none(), WitnessFailure::WitnessCompletion)?;
                    return Ok(json!({}));
                };
                require(
                    status["error"]["code"] == "execution_rejected"
                        && call.rule == Some(message)
                        && recorded.next().is_none(),
                    WitnessFailure::WitnessCompletion,
                )?;
                return Ok(json!({}));
            }
            if status["status"] == "completed" {
                require(
                    recorded.next().is_none() && call.rule.is_none(),
                    WitnessFailure::WitnessCompletion,
                )?;
                break;
            }
            require(
                status["status"] == "need_host",
                WitnessFailure::WitnessRequest,
            )?;
            let ordinal = session
                .pending_native_ordinal()
                .map_err(|_| WitnessFailure::WitnessRequest)?;
            require(ordinal >= next, WitnessFailure::WitnessRequest)?;
            next = ordinal + 1;
            let answer = Answer {
                row: calls
                    .get(ordinal)
                    .ok_or(at_step(next)(WitnessFailure::WitnessFiles))?,
                expected: recorded.next(),
                request: &status["request"],
                ordinal,
                attempt: &attempt,
            };
            answer
                .give(&mut session, call, &registry)
                .map_err(at_step(next))?;
        }
        let completion = session
            .private_completion(&self.relation)
            .map_err(|_| WitnessFailure::WitnessCompletion)?;
        Ok(committed(call, &completion)?)
    }

    /// Returns the typed inputs of a call, or refuses a missing or repeated one.
    fn inputs(
        &self,
        call: &WalletCall,
        registry: &witness::Registry,
    ) -> Result<Fields, WitnessFailure> {
        let mut inputs = Fields::new();
        for row in rows(&self.binding, "inputBindings").map_err(|_| WitnessFailure::WitnessFiles)? {
            let key = label(row, "name").map_err(|_| WitnessFailure::WitnessFiles)?;
            let token = label(row, "type").map_err(|_| WitnessFailure::WitnessFiles)?;
            let value = values::assemble(registry, row, token, call.inputs)
                .map_err(|_| WitnessFailure::WitnessInput)?;
            registry
                .validate(token, &value)
                .map_err(|_| WitnessFailure::WitnessInput)?;
            require(
                inputs.insert(key.into(), value).is_none(),
                WitnessFailure::WitnessFiles,
            )?;
        }
        Ok(inputs)
    }
}

struct Answer<'a> {
    row: &'a Json,
    expected: Option<&'a Json>,
    request: &'a Json,
    ordinal: usize,
    attempt: &'a str,
}

impl Answer<'_> {
    /// Compares one request with the recorded one and resumes the session with its value.
    fn give(
        &self,
        session: &mut Session,
        call: &WalletCall,
        registry: &witness::Registry,
    ) -> Result<(), WitnessFailure> {
        let Self {
            row,
            expected,
            request: req,
            ordinal,
            attempt,
        } = self;
        require(req["name"] == row["name"], WitnessFailure::WitnessRequest)?;
        let private = session
            .private_request()
            .map_err(|_| WitnessFailure::WalletRead)?;
        let asked = json!({"name":req["name"],"ordinal":ordinal,"arguments":private["arguments"]});
        require(*expected == Some(&asked), WitnessFailure::WitnessRequest)?;
        let value = if req["operation"] == host::READ {
            let key =
                label(&private["arguments"], "key").map_err(|_| WitnessFailure::WitnessRequest)?;
            private["invocationWrites"]
                .get(key)
                .and_then(|write| write.get("value"))
                .or_else(|| call.wallet.get(key))
                .ok_or(WitnessFailure::WalletRead)?
                .clone()
        } else {
            let token = label(row, "resultType").map_err(|_| WitnessFailure::WitnessFiles)?;
            values::assemble(registry, row, token, call.inputs)
                .map_err(|_| WitnessFailure::WitnessResult)?
        };
        let response = serde_json::from_value(json!({
            "protocolVersion":2,"requestId":req["requestId"],"attemptId":attempt,"outcome":"value",
            "operation":req["operation"],"capability":req["capability"],"schema":req["schema"],"value":value
        }))
        .map_err(|_| WitnessFailure::WitnessResult)?;
        session
            .resume_typed(response)
            .map_err(|_| WitnessFailure::WitnessResult)?;
        Ok(())
    }
}

/// Returns the private writes of a completed call, or refuses another wallet than the recorded one.
fn committed(call: &WalletCall, completion: &Json) -> Result<Json, WitnessFailure> {
    require(
        completion["inputs"] == json!(call.inputs),
        WitnessFailure::WitnessCompletion,
    )?;
    let mut wallet = call.wallet.clone();
    if !call.refused {
        for (key, write) in completion["hostWrites"]
            .as_object()
            .ok_or(WitnessFailure::WalletJournal)?
        {
            let value = write.get("value").ok_or(WitnessFailure::WalletJournal)?;
            wallet.insert(key.clone(), value.clone());
        }
    }
    require(&wallet == call.wallet_after, WitnessFailure::WalletJournal)?;
    Ok(completion["hostWrites"].clone())
}

#[cfg(test)]
mod tests {
    use super::{WitnessFailure, unnamed_stop};

    #[test]
    fn a_stop_without_a_text_needs_the_recorded_cause() {
        for (recorded, host) in [
            (
                "unsigned subtraction underflow",
                "unsigned subtraction underflow",
            ),
            (
                "scalar conversion exceeds unsigned bound",
                "unsigned value outside declared type",
            ),
            (
                "scalar conversion exceeds unsigned bound",
                "aggregate vector index out of bounds",
            ),
            ("inverse of zero is undefined", "cannot invert zero"),
        ] {
            assert_eq!(unnamed_stop(Some(host), Some(recorded)), Ok(()));
            for other in [None, Some("helper assertion failed")] {
                assert_eq!(
                    unnamed_stop(Some(host), other),
                    Err(WitnessFailure::WitnessStopped)
                );
            }
            for limit in ["control step limit", "host limit exceeded"] {
                assert_eq!(
                    unnamed_stop(Some(limit), Some(recorded)),
                    Err(WitnessFailure::WitnessLimit)
                );
            }
            assert_eq!(
                unnamed_stop(None, Some(recorded)),
                Err(WitnessFailure::WitnessStopped)
            );
        }
    }
}
