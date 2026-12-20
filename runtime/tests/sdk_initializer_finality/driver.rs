use super::{call::InspectMaterial, channel::Client, read::snapshot};
use anyhow::{Context, Result, ensure};
use noctium_runtime::{
    Db,
    artifacts::digest,
    client::{ContractEvent, FinalizedReceipt},
    constructor::deployment_state,
};
use onchain_runtime::state::ContractState;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, HashSet},
    env,
    path::Path,
};

pub(super) struct Driver {
    client: Client,
    address: String,
    seen: HashSet<String>,
    pending: Option<(String, ContractEvent)>,
}

impl Driver {
    pub(super) fn deploy(
        host: super::channel::Host,
        seed: u64,
        address: &str,
        material: &InspectMaterial,
        initial: &ContractState<Db>,
    ) -> Result<Self> {
        ensure!(lower_hex(address), "invalid SDK inspect contract address");
        let script = env::var_os("NOCTIUM_INSPECT_CLIENT").context("missing SDK inspect driver")?;
        let mut driver = Self {
            client: Client::start(Path::new(&script), host)?,
            address: address.to_owned(),
            seen: HashSet::new(),
            pending: None,
        };
        let seed = seed.to_string();
        driver
            .client
            .send(&json!({"seedValue": seed, "contractAddress": address}))?;

        let request = driver.request(ContractEvent::Deploy)?;
        ensure!(
            request == json!({"deploy": {"seedValue": seed}}),
            "invalid SDK inspect deploy request"
        );
        let arguments = serde_json::from_value(request["deploy"].clone())?;
        ensure!(
            deployment_state(&material.plan, &arguments)? == initial.data,
            "SDK inspect constructor arguments differ from replay deployment"
        );
        Ok(driver)
    }

    pub(super) fn commit(
        &mut self,
        receipt: &FinalizedReceipt,
        plan: &[u8],
        result: Option<Value>,
    ) -> Result<()> {
        let (attempt_id, event) = self
            .pending
            .as_ref()
            .context("missing SDK inspect attempt")?;
        ensure!(
            *event == receipt.event && receipt.contract_address == self.address,
            "wrong finalized SDK inspect receipt"
        );
        ensure!(
            receipt.height > 0
                && lower_hex(&receipt.block_hash)
                && lower_hex(&receipt.transaction_id),
            "invalid finalized SDK inspect inclusion"
        );
        ensure!(
            result.is_some() == (*event == ContractEvent::Call),
            "wrong SDK inspect result presence"
        );
        let state = snapshot(receipt, plan)?;
        let mut reply = json!({
            "receipt": {
                "attemptId": attempt_id,
                "transactionId": receipt.transaction_id,
                "contractAddress": receipt.contract_address,
                "finalizedHeight": receipt.height.to_string(),
                "finalizedHash": receipt.block_hash,
                "contractStateSha256": digest(&receipt.contract_state),
            },
            "state": state,
        });
        if let Some(result) = result {
            reply["result"] = result;
        }
        self.client.send(&reply)?;
        self.pending = None;
        Ok(())
    }

    pub(super) fn refuse(&mut self, reason: &str) -> Result<()> {
        let (attempt_id, event) = self
            .pending
            .as_ref()
            .context("missing SDK inspect attempt")?;
        ensure!(
            *event == ContractEvent::Call && matches!(reason, "permission" | "spent"),
            "invalid SDK inspect refusal"
        );
        self.client
            .send(&json!({"refused": reason, "attemptId": attempt_id}))?;
        self.pending = None;
        Ok(())
    }

    pub(super) fn finish(mut self) -> Result<String> {
        ensure!(self.pending.is_none(), "unanswered SDK inspect attempt");
        let frame = self.client.receive()?;
        let hash = frame["transcriptSha256"]
            .as_str()
            .context("missing SDK inspect transcript")?;
        ensure!(
            self.seen.len() == 4
                && lower_hex(hash)
                && frame == json!({"checked":true,"transcriptSha256":hash}),
            "invalid SDK inspect completion"
        );
        self.client.finish()?;
        Ok(hash.to_owned())
    }

    fn request(&mut self, event: ContractEvent) -> Result<Value> {
        ensure!(self.pending.is_none(), "unanswered SDK inspect attempt");
        let mut frame = self.client.receive()?;
        let attempt = frame
            .as_object_mut()
            .and_then(|fields| fields.remove("attemptId"))
            .context("missing SDK inspect attempt ID")?;
        let id = attempt.as_str().context("invalid SDK inspect attempt ID")?;
        ensure!(lower_hex(id), "invalid SDK inspect attempt ID");
        ensure!(
            self.seen.insert(id.to_owned()),
            "reused SDK inspect attempt ID"
        );
        self.pending = Some((id.to_owned(), event));
        Ok(frame)
    }
}

pub(super) fn inputs(driver: &mut Option<Driver>, allow: bool) -> Result<BTreeMap<String, Value>> {
    if let Some(driver) = driver {
        let request = driver.request(ContractEvent::Call)?;
        ensure!(
            request == json!({"call": {"public": {"allowCall": allow}, "private": {}}}),
            "invalid SDK inspect call request"
        );
        Ok(serde_json::from_value(request["call"]["public"].clone())?)
    } else {
        Ok(BTreeMap::from([("allowCall".to_owned(), json!(allow))]))
    }
}

fn lower_hex(value: &str) -> bool {
    value.len() == 64
        && value
            .bytes()
            .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
}
