use super::*;
use noctium_runtime::{
    control::{InvocationTarget, Session},
    host,
};
use serde_json::json;
use sha2::{Digest, Sha256};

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
    pub(super) fn load(
        dir: &Path,
        metadata: &Json,
        name: &str,
        op: &str,
        circuit: &[u8],
    ) -> Result<Option<Self>> {
        let Some(plans) = metadata.get("hostWitnessPlans") else {
            return Ok(None);
        };
        let mut matches = plans
            .as_array()
            .context("witness plans")?
            .iter()
            .filter(|row| {
                row["target"] == "entrypoint" && row["contract"] == name && row["entrypoint"] == op
            });
        let Some(row) = matches.next() else {
            return Ok(None);
        };
        ensure!(matches.next().is_none(), "duplicate witness plan");
        let file = label(row, "controlFile")?;
        ensure!(
            Path::new(file).file_name() == Some(file.as_ref())
                && rows(metadata, "artifacts")?
                    .iter()
                    .any(|a| a["role"] == "witness" && a["file"] == file),
            "witness inventory"
        );
        let control: Json = serde_json::from_slice(&fs::read(dir.join(file))?)?;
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
        Ok(Some(Self {
            control,
            binding,
            relation,
            digest,
        }))
    }

    fn context(&self, attempt: &str) -> Result<host::Context> {
        let mut operations = BTreeMap::new();
        let mut providers = vec![];
        let mut grants = BTreeMap::<String, BTreeSet<String>>::new();
        for sig in rows(&self.control, "witnesses")? {
            let operation = label(sig, "operation")?.to_owned();
            let capability = label(sig, "capability")?.to_owned();
            let mut args = BTreeMap::new();
            let mut schema = BTreeMap::new();
            for param in rows(sig, "parameters")? {
                schema.insert(label(param, "name")?.into(), label(param, "type")?.into());
            }
            let grant = grants.entry(capability.clone()).or_default();
            grant.insert(operation.clone());
            if operation == host::READ {
                schema.insert("key".into(), "Key".into());
                args.insert("key".into(), json!(label(sig, "privateKey")?));
                grant.insert(host::STAGE.into());
            }
            operations.insert(
                operation.clone(),
                host::Operation {
                    operation: operation.clone(),
                    argument_schema: schema,
                    result_schema: label(sig, "resultType")?.into(),
                },
            );
            providers.push(host::Provider {
                input: label(sig, "name")?.into(),
                operation,
                capability,
                arguments: args,
            });
        }
        grants
            .entry("replay.commit".into())
            .or_default()
            .insert(host::CAS.into());
        let capabilities = grants
            .into_iter()
            .map(|(id, ops)| host::Capability {
                id,
                namespace: "replay".into(),
                key_prefix: "noctium/".into(),
                operations: ops.into_iter().collect(),
            })
            .collect();
        Ok(host::Context {
            protocol_version: 1,
            namespace: "replay".into(),
            base_revision: "r0".into(),
            attempt_id: attempt.into(),
            capabilities,
            operations: operations.into_values().collect(),
            providers,
            commit_capability: "replay.commit".into(),
            limits: host::Limits::default(),
        })
    }

    pub(super) fn check(&self, call: &Call, index: usize) -> Result<()> {
        let attempt = format!("{index:064x}");
        let mut inputs = Fields::new();
        for row in rows(&self.control, "inputs")? {
            let key = label(row, "name")?;
            inputs.insert(
                key.into(),
                call.inputs.get(key).context("witness input")?.clone(),
            );
        }
        let mut session = Session::from_json_with_invocation_target(
            self.control.clone(),
            inputs,
            self.context(&attempt)?,
            Some(&self.digest),
            Some(InvocationTarget {
                contract_address: "0".repeat(64),
                entrypoint: call.operation.clone(),
            }),
        )?;
        for row in rows(&self.binding, "calls")? {
            let status = session.advance()?;
            let req = &status["request"];
            ensure!(
                status["status"] == "need_host" && req["name"] == row["name"],
                "unexpected witness request"
            );
            let [slot] = rows(row, "inputs")? else {
                bail!("unsupported witness result")
            };
            let value = if req["operation"] == host::READ {
                let private = session.private_request()?;
                call.wallet
                    .get(label(&private["arguments"], "key")?)
                    .context("private read")?
            } else {
                call.inputs
                    .get(slot.as_str().context("witness slot")?)
                    .context("provider value")?
            };
            session.resume_typed(serde_json::from_value(json!({
                "protocolVersion":2,"requestId":req["requestId"],"attemptId":attempt,"outcome":"value",
                "operation":req["operation"],"capability":req["capability"],"schema":req["schema"],"value":value
            }))?)?;
        }
        ensure!(
            session.advance()?["status"] == "completed",
            "private control execution"
        );
        let completion = session.private_completion(&self.relation)?;
        ensure!(
            completion["inputs"] == json!(call.inputs),
            "private circuit inputs"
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
        ensure!(wallet == call.wallet_after, "private journal");
        Ok(())
    }
}
