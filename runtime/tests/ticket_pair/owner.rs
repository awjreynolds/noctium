//! Witness owners. Each runs in its own process and sends only public offers and proofs.
//! The booth owner chooses the opening and passes it to the callee owners in private files.
use crate::common::*;
use anyhow::{Context, Result, ensure};
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    CheckedCircuit, Execution, Plan,
    artifacts::{self, Role, VerifiedBundle},
    assembly::CheckedNativeCall,
    check,
    circuit_keys::CircuitVerifier,
    client::Snapshot,
    load_circuit,
    localnet::Node,
    prepare,
    proof::{CompositionDraft, CompositionMaterial, TrustedParameters},
};
use onchain_runtime::{context::QueryContext, state::EntryPointBuf};
use rand::{Rng, rngs::OsRng};
use serde_json::{Value as Json, json};
use std::{
    collections::BTreeMap,
    env, fs,
    io::{BufRead, BufReader, Write},
    os::unix::fs::OpenOptionsExt,
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
};
use transient_crypto::{curve::Fr, proofs::Zkir};

pub const ROLE: &str = "NOCTIUM_PAIR_OWNER";
const FRAME: &str = "NOCTIUM_PAIR_OWNER ";

pub struct Material {
    pub bundle: VerifiedBundle,
    pub plan: Plan,
    pub checked: CircuitVerifier,
    circuit: CheckedCircuit,
    parameters: TrustedParameters,
}

impl Material {
    pub fn load(name: &str) -> Result<Self> {
        let pins = pins()?;
        let bundle = artifacts::verify(
            &root()?.join("bundles").join(name),
            Some(text(&pins["bundles"], name)?),
        )?;
        let circuit = load_circuit(bundle.file(Role::Circuit)?)?;
        let k = circuit.k();
        let srs = fs::read(root()?.join(format!("params/bls_midnight_2p{k}")))?;
        let parameters =
            TrustedParameters::from_bytes(&srs, k, text(&pins["parameters"], &k.to_string())?)?;
        Ok(Self {
            checked: bundle.check_keys(&parameters)?,
            plan: serde_json::from_slice(bundle.file(Role::Plan)?)?,
            parameters,
            circuit,
            bundle,
        })
    }

    pub fn verifier(&self) -> Result<&[u8]> {
        Ok(self.bundle.file(Role::VerifierKey)?)
    }
}

fn send(writer: &mut impl Write, value: &Json) -> Result<()> {
    writeln!(writer, "{FRAME}{value}")?;
    writer.flush()?;
    Ok(())
}

fn receive(reader: &mut impl BufRead) -> Result<Option<Json>> {
    loop {
        let mut line = String::new();
        if reader.read_line(&mut line)? == 0 {
            return Ok(None);
        }
        if let Some((_, payload)) = line.split_once(FRAME) {
            return Ok(Some(serde_json::from_str(payload)?));
        }
    }
}

/// The coordinator's end of one owner process.
pub struct Owner {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl Owner {
    pub fn spawn(role: &str) -> Result<Self> {
        let mut child = Command::new(env::current_exe()?)
            .args(["--exact", "live", "--ignored", "--nocapture"])
            .env(ROLE, role)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        Ok(Self {
            stdin: child.stdin.take().context("owner input")?,
            stdout: BufReader::new(child.stdout.take().context("owner output")?),
            child,
        })
    }

    pub fn ask(&mut self, request: &Json) -> Result<Json> {
        send(&mut self.stdin, request)?;
        receive(&mut self.stdout)?.context("owner closed its channel")
    }

    pub fn finish(mut self) -> Result<()> {
        send(&mut self.stdin, &json!({"kind":"finish"}))?;
        ensure!(self.child.wait()?.success(), "owner failed");
        Ok(())
    }
}

impl Drop for Owner {
    fn drop(&mut self) {
        if self.child.try_wait().ok().flatten().is_none() {
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
    }
}

struct Prepared {
    execution: Execution,
    snapshot: Snapshot,
    contract: ContractAddress,
    opening: Fr,
}

struct Server {
    role: String,
    material: Material,
    node: Node,
    prepared: BTreeMap<String, Prepared>,
    openings: BTreeMap<String, String>,
}

impl Server {
    /// Both owners need the same count and opening. The coordinator never sees the opening.
    fn opening(&mut self, sale: &str, count: u64) -> Result<String> {
        if let Some(opening) = self.openings.get(sale) {
            return Ok(opening.clone());
        }
        let exchange = root()?.join("exchange");
        let opening = if self.role == "booth" {
            let opening = OsRng.r#gen::<u128>().max(1).to_string();
            for reader in ["quota", "loose"] {
                let mut file = fs::OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .mode(0o600)
                    .open(exchange.join(format!("{sale}.{reader}")))?;
                write!(file, "{}", json!({"opening":opening, "count":count}))?;
            }
            opening
        } else {
            let path = exchange.join(format!("{sale}.{}", self.role));
            let message: Json = serde_json::from_slice(&fs::read(&path)?)?;
            fs::remove_file(path)?;
            text(&message, "opening")?.to_owned()
        };
        self.openings.insert(sale.into(), opening.clone());
        Ok(opening)
    }

    /// Execute this owner's operation against the finalized state of the named contract.
    fn prepare(&mut self, request: &Json) -> Result<Json> {
        let contract = address(text(request, "address")?)?;
        let count = number(request, "count")?;
        let opening = self.opening(text(request, "sale")?, count)?;
        let snapshot = self.node.sync()?;
        let state = snapshot
            .state
            .contract
            .get(&contract)
            .context("missing contract")?
            .clone();
        let mut inputs = BTreeMap::from([("count".to_owned(), json!(count.to_string()))]);
        // The callee commits to its arguments under the caller's opening. The caller's own
        // commitment has no reader, so it uses fresh randomness.
        let rand = if self.role == "booth" {
            inputs.insert("opening".into(), json!(opening));
            Fr::from(OsRng.r#gen::<u128>().max(1))
        } else {
            Fr::from(opening.parse::<u128>()?)
        };
        let checked = prepare(
            &self.material.plan,
            &inputs,
            &state.data,
            &snapshot.state.parameters,
            contract,
        )
        .and_then(|execution| {
            check(&execution, &self.material.circuit)?;
            Ok(execution)
        });
        let execution = match checked {
            Ok(execution) => execution,
            Err(error) => return Ok(json!({"kind":"refused","reason":error.to_string()})),
        };
        let mut after = state;
        after.data = execution.after.state.clone();
        let prepared = Prepared {
            execution,
            snapshot,
            contract,
            opening: rand,
        };
        let offer = self
            .call(&prepared)
            .composition_offer(&prepared.snapshot.state.parameters)?
            .public_bytes()?;
        self.prepared.insert(text(request, "id")?.into(), prepared);
        Ok(json!({"kind":"offer","offer":hex::encode(offer),"after":hex::encode(encode(&after)?)}))
    }

    fn call<'a>(&'a self, prepared: &'a Prepared) -> CheckedNativeCall<'a> {
        CheckedNativeCall {
            execution: &prepared.execution,
            circuit: &self.material.circuit,
            initial_context: QueryContext::new(
                prepared
                    .snapshot
                    .state
                    .contract
                    .get(&prepared.contract)
                    .unwrap()
                    .data
                    .clone(),
                prepared.contract,
            ),
            entry_point: EntryPointBuf(self.material.plan.entrypoint.as_bytes().to_vec()),
            communication_commitment_rand: prepared.opening,
        }
    }

    /// Prove one slot of a draft. `assumeInstalled` lets the owner of another operation
    /// prove against a ledger view in which that operation is installed.
    async fn prove(&self, request: &Json) -> Result<Json> {
        let prepared = self
            .prepared
            .get(text(request, "id")?)
            .context("unknown call")?;
        let mut ledger = prepared.snapshot.state.clone();
        if request["assumeInstalled"] == true {
            let deployed = ledger
                .contract
                .get(&prepared.contract)
                .context("missing contract")?
                .clone();
            let assumed = contract_state(
                deployed.data.clone(),
                &self.material.plan.entrypoint,
                self.material.checked.operation(),
            )?;
            ledger.contract = ledger.contract.insert(prepared.contract, assumed);
        }
        let draft = CompositionDraft::from_public_bytes(&payload(request, "draft")?, &ledger)?;
        let proof = draft
            .prove_call(
                usize::try_from(number(request, "slot")?)?,
                &self.call(prepared),
                &ledger,
                &CompositionMaterial {
                    bundle: &self.material.bundle,
                    parameters: &self.material.parameters,
                },
                OsRng,
            )
            .await;
        Ok(match proof {
            Ok(proof) => json!({"kind":"proof","proof":hex::encode(proof)}),
            Err(error) => json!({"kind":"refused","reason":format!("{error:?}")}),
        })
    }
}

/// Serve one owner until the coordinator finishes or closes the channel.
pub async fn serve(role: &str) -> Result<()> {
    let mut server = Server {
        role: role.into(),
        material: Material::load(role)?,
        node: crate::live::node()?,
        prepared: BTreeMap::new(),
        openings: BTreeMap::new(),
    };
    let mut stdin = BufReader::new(std::io::stdin());
    let mut stdout = std::io::stdout();
    while let Some(request) = receive(&mut stdin)? {
        let answer = match text(&request, "kind")? {
            "prepare" => server.prepare(&request)?,
            "prove" => server.prove(&request).await?,
            "finish" => return Ok(()),
            other => anyhow::bail!("unknown request {other}"),
        };
        send(&mut stdout, &answer)?;
    }
    Ok(())
}
