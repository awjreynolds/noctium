//! Generate keys for each operation in a release manifest, then verify one fresh proof per
//! operation and refuse the same proof under changed public statements or another key.
//! All inputs are synthetic. Nothing here funds, signs or submits a transaction.

#[path = "common/refusal.rs"]
mod refusal;

use anyhow::{Context, Result, ensure};
use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use futures::executor::block_on;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    Db, Plan, artifacts::digest, check, create_state, field_decimal, field_value, prepare, profile,
    proof::TrustedParameters, zkir::IrSource,
};
use onchain_runtime::state::{ChargedState, StateValue};
use rand::rngs::OsRng;
use refusal::refused_in;
use serde_json::{Value as Json, json};
use serialize::{Serializable, Tagged, tagged_serialize};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use storage::arena::Sp;
use transient_crypto::{
    curve::Fr,
    hash::transient_hash,
    proofs::{ParamsVerifier, Proof, VerifierKey, Zkir},
};

type Values = BTreeMap<String, Json>;

struct Proved {
    operation: String,
    k: u8,
    verifier: VerifierKey,
    proof: Proof,
    statement: Vec<Fr>,
    successor_state_checked: bool,
    fresh_proof_verified: bool,
}

fn poseidon(values: &[Fr]) -> Fr {
    transient_hash(values)
}

fn values<const N: usize>(entries: [(&str, Json); N]) -> Values {
    entries.map(|(name, value)| (name.into(), value)).into()
}

/// The state that an accepted call must leave.
enum Outcome {
    Successor(Values),
    SpentOnce(Fr),
}

const SPENT_SLOT: usize = 2;

fn with_spent(state: &ChargedState<Db>, nullifier: Fr) -> Result<ChargedState<Db>> {
    let StateValue::Array(slots) = state.get_ref() else {
        anyhow::bail!("the claim state is not an array")
    };
    let Some(StateValue::Map(spent)) = slots.get(SPENT_SLOT) else {
        anyhow::bail!("the claim state has no map of spent nullifiers")
    };
    let entry = StateValue::Cell(Sp::new(AlignedValue::from(true)));
    let spent = StateValue::Map(spent.insert(field_value(nullifier), entry));
    let slots = slots.insert(SPENT_SLOT, spent).context("spent slot")?;
    Ok(ChargedState::new(StateValue::Array(slots)))
}

/// Synthetic state and inputs that each operation accepts, with the expected outcome.
fn synthetic(operation: &str) -> Result<(Values, Values, Outcome)> {
    let text = |value: Fr| json!(field_decimal(value));
    let f = Fr::from;
    let tag = poseidon(&[f(17), f(9), f(7)]);
    Ok(match operation {
        "PrivateClaim.claim" => {
            let (secret, campaign, siblings) = (f(5), f(9), [f(21), f(22)]);
            let leaf = poseidon(&[f(1), secret, campaign]);
            let node = poseidon(&[f(2), leaf, siblings[0]]);
            let root = poseidon(&[f(2), siblings[1], node]);
            let nullifier = poseidon(&[f(3), secret, campaign]);
            (
                values([
                    ("acceptedRoot", text(root)),
                    ("campaignId", text(campaign)),
                    ("spent", json!([])),
                ]),
                values([
                    ("root", text(root)),
                    ("campaign", text(campaign)),
                    ("suppliedNullifier", text(nullifier)),
                    ("secret", text(secret)),
                    ("sibling0", text(siblings[0])),
                    ("sibling1", text(siblings[1])),
                    ("direction0", json!(false)),
                    ("direction1", json!(true)),
                ]),
                Outcome::SpentOnce(nullifier),
            )
        }
        "EscrowVault.release" => (
            values([
                (
                    "registry",
                    json!({"kind": "bytes", "values": vec![3u8; 32]}),
                ),
                ("locked", json!("42")),
                ("credited", json!("0")),
                ("payee", json!("0")),
            ]),
            values([
                ("opening", json!("11")),
                ("beneficiary", json!("7")),
                ("tag", text(tag)),
            ]),
            Outcome::Successor(values([
                (
                    "registry",
                    json!({"kind": "bytes", "values": vec![3u8; 32]}),
                ),
                ("locked", json!("0")),
                ("credited", json!("42")),
                ("payee", json!("7")),
            ])),
        ),
        "EligibilityRegistry.authorize" => (
            values([
                ("eligibleBeneficiary", json!("7")),
                ("eligibilityTag", text(tag)),
                ("used", json!(false)),
            ]),
            values([
                ("beneficiary", json!("7")),
                ("tag", text(tag)),
                ("credential", json!("9")),
            ]),
            Outcome::Successor(values([
                ("eligibleBeneficiary", json!("7")),
                ("eligibilityTag", text(tag)),
                ("used", json!(true)),
            ])),
        ),
        "ConstructorPreflight.inspect" => (
            values([("initialAmount", json!("19")), ("spent", json!(false))]),
            values([("allowCall", json!(true))]),
            Outcome::Successor(values([
                ("initialAmount", json!("19")),
                ("spent", json!(true)),
            ])),
        ),
        "NoctiumExamples.PrivateStateCounter.advance" => (
            values([("count", json!("4"))]),
            values([
                ("expected", json!("5")),
                ("$helper1", json!("4")),
                ("$helper4", json!("5")),
            ]),
            Outcome::Successor(values([("count", json!("5"))])),
        ),
        "TypedWitness.ScalarWitness.claim" => (
            values([("total", json!("0"))]),
            values([
                ("expected", json!("14")),
                ("seed", json!("7")),
                ("$helper3", json!("1")),
                ("$helper6", json!("1")),
                ("$helper9", json!("14")),
                ("$helper12", json!("1")),
                ("$helper15", json!("14")),
            ]),
            Outcome::Successor(values([("total", json!("14"))])),
        ),
        _ => anyhow::bail!("no synthetic inputs for {operation}"),
    })
}

fn encoded<T: Serializable + Tagged>(value: &T) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    tagged_serialize(value, &mut bytes)?;
    Ok(bytes)
}

fn text<'a>(row: &'a Json, name: &str) -> Result<&'a str> {
    row[name]
        .as_str()
        .with_context(|| format!("missing {name}"))
}

fn parameters(row: &Json, k: u8) -> Result<(TrustedParameters, ParamsVerifier)> {
    let bytes = fs::read(text(row, "parameters")?)?;
    let trusted = TrustedParameters::from_bytes(&bytes, k, text(row, "parametersSha256")?)?;
    Ok((trusted, ParamsVerifier::read(bytes.as_slice())?))
}

/// Regenerate both keys, require the ZKIR command's bytes, and prove one accepted call.
fn prove(row: &Json) -> Result<Proved> {
    let operation = text(row, "operation")?.to_owned();
    let plan: Plan = serde_json::from_slice(&fs::read(text(row, "plan")?)?)?;
    let circuit = IrSource::load(fs::read(text(row, "circuit")?)?.as_slice())?;
    ensure!(
        profile::validate_plan(plan.target.as_deref(), plan.target_profile.as_ref()),
        "{operation}: the plan names another profile"
    );
    let k = circuit.k();
    ensure!(row["k"] == k, "{operation}: unexpected circuit size {k}");
    let (params, verifier_params) = parameters(row, k)?;
    let (prover, verifier) = block_on(circuit.keygen(&params))?;
    for (role, bytes) in [
        ("proverKey", encoded(&prover)?),
        ("verifierKey", encoded(&verifier)?),
    ] {
        ensure!(
            digest(&bytes) == digest(&fs::read(text(row, role)?)?),
            "{operation}: {role} differs from the regenerated key"
        );
    }

    let (state, inputs, outcome) = synthetic(&operation)?;
    let call = |state: &ChargedState<Db>| {
        let address = ContractAddress::default();
        prepare(&plan, &inputs, state, &INITIAL_PARAMETERS, address)
    };
    let initial = create_state(&plan, &state)?;
    if matches!(
        operation.as_str(),
        "EscrowVault.release" | "EligibilityRegistry.authorize"
    ) {
        let mut arguments = state.clone();
        for name in ["used", "credited", "payee"] {
            arguments.remove(name);
        }
        ensure!(
            noctium_runtime::constructor::deployment_state(&plan, &arguments)? == initial,
            "{operation}: constructor differs from expected initial state"
        );
    }
    let (initial, expected) = match outcome {
        Outcome::Successor(expected) => (initial, create_state(&plan, &expected)?),
        Outcome::SpentOnce(nullifier) => {
            let initial = with_spent(&initial, nullifier + Fr::from(1u64))?;
            let expected = with_spent(&initial, nullifier)?;
            refused_in(
                &operation,
                call(&expected),
                "native state transcript rejected (spent nullifier or state mismatch)",
            );
            (initial, expected)
        }
    };
    let execution = call(&initial)?;
    let successor_state_checked = execution.after.state == expected;
    ensure!(
        successor_state_checked,
        "{operation}: unexpected successor state"
    );
    ensure!(check(&execution, &circuit)? == execution.activity_schedule);
    let (proof, statement, activity) =
        block_on(circuit.prove(OsRng, &params, prover, &execution.preimage))?;
    ensure!(activity == execution.activity_schedule);
    let fresh = verifier.verify(&verifier_params, &proof, statement.iter().copied());
    let fresh_proof_verified = fresh.is_ok();
    fresh.with_context(|| format!("{operation}: the fresh proof is not valid"))?;
    Ok(Proved {
        operation,
        k,
        verifier,
        proof,
        statement,
        successor_state_checked,
        fresh_proof_verified,
    })
}

/// Change every public field in turn and return the number of refusals. Field 0 binds the intent
/// and field 1 the call arguments.
fn refuse_changed_statements(proved: &Proved, params: &ParamsVerifier) -> usize {
    let mut refusals = 0;
    for slot in 0..proved.statement.len() {
        let mut changed = proved.statement.clone();
        changed[slot] = changed[slot] + Fr::from(1u64);
        refused_in(
            format_args!("{}: changed public field {slot}", proved.operation),
            proved
                .verifier
                .verify(params, &proved.proof, changed.into_iter()),
            "Invalid outer proof",
        );
        refusals += 1;
    }
    refusals
}

#[test]
#[ignore = "requires emitted artifacts, native keys and official parameters"]
fn release_keys_verify_and_refuse_wrong_bindings() -> Result<()> {
    let input: Json = serde_json::from_slice(&fs::read(env::var("NOCTIUM_RELEASE_PROOF_INPUT")?)?)?;
    let output = PathBuf::from(env::var("NOCTIUM_RELEASE_PROOF_REPORT")?);
    let rows = input["operations"]
        .as_array()
        .context("missing operations")?;
    ensure!(
        rows.len() > 1,
        "another operation's key is needed for the refusal"
    );
    let proved = rows.iter().map(prove).collect::<Result<Vec<_>>>()?;
    let mut report = Vec::new();
    for (index, (row, this)) in rows.iter().zip(&proved).enumerate() {
        let (_, params) = parameters(row, this.k)?;
        let changed_statement_fields_refused = refuse_changed_statements(this, &params);
        let other = &proved[(index + 1) % proved.len()];
        refused_in(
            format_args!("{} under the key of {}", this.operation, other.operation),
            other
                .verifier
                .verify(&params, &this.proof, this.statement.iter().copied()),
            "Invalid outer proof",
        );
        // Proof bytes are random, so the report omits them.
        report.push(json!({
            "operation": this.operation,
            "k": this.k,
            "statementFields": this.statement.len(),
            "successorStateChecked": this.successor_state_checked,
            "freshProofVerified": this.fresh_proof_verified,
            "changedStatementFieldsRefused": changed_statement_fields_refused,
            "otherOperationKeyRefused": other.operation,
        }));
    }
    fs::write(output, serde_json::to_vec(&json!({"operations": report}))?)?;
    Ok(())
}
