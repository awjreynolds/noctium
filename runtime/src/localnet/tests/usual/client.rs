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
        serde_json::from_str(&line).context("expected generated client reply")
    }

    pub(super) fn finish(
        mut self,
        receipt: &Json,
        step: &Step,
        relation: &Relation,
        state: &(ContractAddress, ContractState<Db>),
        parameters: &LedgerParameters,
    ) -> Result<Json> {
        let mut report = self.exchange(receipt)?;
        if step.id == "M.mint" {
            let refusal = refuse_mint(&report, step, relation, state, parameters)?;
            report = self.exchange(&refusal)?;
        }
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

fn refuse_mint(
    request: &Json,
    step: &Step,
    relation: &Relation,
    (address, state): &(ContractAddress, ContractState<Db>),
    parameters: &LedgerParameters,
) -> Result<Json> {
    let mut expected = step.inputs.clone();
    expected.insert(
        "secret".into(),
        json!({"kind":"bytes","values":vec![0u8; 32]}),
    );
    let inputs = serde_json::from_value(request["inputs"].clone())?;
    ensure!(
        request["action"] == "submit"
            && request["address"] == hex::encode(address.0.0)
            && request["binding"]
                == json!({"contract":step.contract,
                "entrypoint":step.entry,"profile":crate::profile::NAME})
            && inputs == expected
            && inputs != step.inputs,
        "wrong non-owner mint request"
    );
    let execution = crate::prepare(&relation.plan, &inputs, &state.data, parameters, *address)?;
    ensure!(
        execution.circuit_refused(&relation.circuit)?,
        "circuit accepted non-owner mint"
    );
    let message = execution
        .assertion_message()
        .context("missing mint assertion")?;
    Ok(json!({"code":"contract_refused", "message":message}))
}
