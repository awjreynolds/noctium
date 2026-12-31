use super::*;
use std::{
    io::{BufRead, BufReader, Write},
    process::{Child, ChildStdout, Command, Stdio},
};

pub(super) struct Client {
    child: Child,
    output: BufReader<ChildStdout>,
}

impl Client {
    pub(super) fn start(
        step: &mut Step,
        relation: &Relation,
        before: Option<&(ContractAddress, ContractState<Db>)>,
        live: bool,
    ) -> Result<Option<Self>> {
        if env::var_os("NOCTIUM_USUAL_CLIENT").is_none()
            || step.contract == "Pausable"
            || step.id.starts_with("R.")
        {
            return Ok(None);
        }
        let mut child = Command::new("node")
            .arg(root()?.join("usual-client.mjs"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let output = BufReader::new(child.stdout.take().context("client output")?);
        let mut client = Self { child, output };
        let address = before.map(|(address, _)| hex::encode(address.0.0));
        let operation = &relation.plan.entrypoint;
        let request = client.exchange(&json!({
            "contract":step.contract, "entry":step.entry, "operation":operation,
            "address":address, "inputs":step.inputs, "live":live
        }))?;
        let action = if before.is_some() { "submit" } else { "deploy" };
        ensure!(
            request["action"] == action
                && request["address"] == json!(address)
                && request["binding"]
                    == json!({"contract":step.contract,
                    "entrypoint":operation,"profile":crate::profile::NAME}),
            "wrong generated client request for {}",
            step.id
        );
        let inputs = serde_json::from_value(request["inputs"].clone())?;
        ensure!(
            step.inputs == inputs,
            "wrong generated inputs for {}",
            step.id
        );
        step.inputs = inputs;
        Ok(Some(client))
    }

    fn exchange(&mut self, message: &Json) -> Result<Json> {
        writeln!(
            self.child.stdin.as_mut().context("client input")?,
            "{message}"
        )?;
        let mut line = String::new();
        self.output.read_line(&mut line)?;
        Ok(serde_json::from_str(&line).context("expected generated client reply")?)
    }

    pub(super) fn finish(mut self, state: &Json) -> Result<Json> {
        let report = self.exchange(state)?;
        self.child.stdin.take();
        ensure!(self.child.wait()?.success(), "generated client failed");
        Ok(report)
    }
}

impl Drop for Client {
    fn drop(&mut self) {
        if self.child.stdin.take().is_some()
            && let Err(error) = self.child.wait()
        {
            eprintln!("failed to reap generated client: {error}");
        }
    }
}
