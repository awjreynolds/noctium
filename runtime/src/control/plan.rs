mod expressions;
mod loop_depth;
mod statements;

use super::descriptor::{field, host_identifier, host_key, list, name, raw_preflight, shape, text};
use super::limits::{MAX_ARGUMENTS, MAX_BYTES, MAX_FUNCTIONS, MAX_NODES, MAX_STEPS, MAX_WITNESSES};
use super::native::{LedgerCall, validate_native_binding, validate_native_ledger_calls};
use super::syntax::{Function, Signature};
use super::types::{Type, parse_type, subtype, validate_private_type};
use crate::{ScalarType, host, witness};
use anyhow::{Result, anyhow, bail, ensure};
use expressions::Parser;
use loop_depth::flat_witness_run_depth_discount;
use serde_json::Value as Json;
use sha2::{Digest, Sha256};
use statements::parse_parameters;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

pub(super) struct Plan {
    pub(super) schema_version: u32,
    pub(super) mode: Option<String>,
    pub(super) functions: BTreeMap<String, Arc<Function>>,
    pub(super) inputs: Vec<(String, String, bool)>,
    pub(super) witnesses: BTreeMap<String, String>,
    pub(super) signatures: BTreeMap<String, witness::WitnessSignature>,
    pub(super) registry: witness::Registry,
    pub(super) binding: Option<Json>,
    pub(super) native_relation: Option<Json>,
    pub(super) bound_calls: Vec<Json>,
    pub(super) ledger_calls: BTreeMap<usize, LedgerCall>,
    pub(super) native_input_types: BTreeMap<String, String>,
    pub(super) entry: String,
    pub(super) name: String,
    pub(super) max_steps: usize,
}

fn witness_signature(v: &Json, registry: &witness::Registry) -> Result<witness::WitnessSignature> {
    shape(
        v,
        &[
            "name",
            "operation",
            "capability",
            "privateKey",
            "parameters",
            "resultType",
        ],
        false,
    )?;
    let signature_name = name(text(v, "name")?)?;
    let operation = text(v, "operation")?.to_owned();
    let capability = text(v, "capability")?.to_owned();
    let private_key = if field(v, "privateKey")?.is_null() {
        None
    } else {
        let key = text(v, "privateKey")?.to_owned();
        ensure!(host_key(&key), "invalid typed witness private key");
        Some(key)
    };
    ensure!(
        host_identifier(&signature_name) && host_identifier(&capability),
        "invalid typed witness identity"
    );
    ensure!(
        host_identifier(&operation) && operation.ends_with(".v1"),
        "invalid typed witness operation"
    );
    ensure!(
        operation != host::STAGE && operation != host::CAS,
        "private state journal operations are reserved for source effects"
    );
    let mut parameter_names = BTreeSet::new();
    let mut parameters = Vec::new();
    for parameter in list(v, "parameters")? {
        shape(parameter, &["name", "type"], false)?;
        let parameter_name = name(text(parameter, "name")?)?;
        ensure!(
            host_identifier(&parameter_name) && parameter_names.insert(parameter_name.clone()),
            "invalid or duplicate typed witness parameter"
        );
        let type_token = text(parameter, "type")?.to_owned();
        let parameter_type = parse_type(&type_token, registry)?;
        validate_private_type(&parameter_type)?;
        parameters.push(witness::Parameter {
            name: parameter_name,
            type_token,
        });
    }
    ensure!(
        parameters.len() <= MAX_ARGUMENTS,
        "typed witness parameter limit"
    );
    if operation == host::READ {
        ensure!(
            private_key.is_some() && parameters.is_empty(),
            "private state witness requires a fixed source key"
        );
    } else {
        ensure!(
            private_key.is_none(),
            "private key is restricted to private state reads"
        );
    }
    let result_type = text(v, "resultType")?.to_owned();
    let result_type_value = parse_type(&result_type, registry)?;
    validate_private_type(&result_type_value)?;
    Ok(witness::WitnessSignature {
        name: signature_name,
        operation,
        capability,
        private_key,
        parameters,
        result_type,
    })
}

struct Declarations {
    registry: witness::Registry,
    type_declarations: Vec<Json>,
    registered_schemas: BTreeMap<String, Json>,
    inputs: Vec<(String, String, bool)>,
    witnesses: BTreeMap<String, String>,
    typed_witnesses: BTreeMap<String, witness::WitnessSignature>,
    signature_jsons: Vec<Json>,
    max_steps: usize,
}
fn control_schema(v: &Json, expected_binding_sha256: Option<&str>) -> Result<u32> {
    raw_preflight(v)?;
    ensure!(
        serde_json::to_vec(v)?.len() <= MAX_BYTES,
        "control plan byte limit"
    );
    let schema_version = field(v, "schemaVersion")?
        .as_u64()
        .and_then(|value| u32::try_from(value).ok())
        .ok_or_else(|| anyhow!("invalid control schema version"))?;
    match schema_version {
        1 => {
            shape(
                v,
                &[
                    "schemaVersion",
                    "kind",
                    "name",
                    "inputs",
                    "witnesses",
                    "functions",
                    "entry",
                    "limits",
                ],
                false,
            )?;
            ensure!(
                expected_binding_sha256.is_none(),
                "unexpected witness binding digest"
            );
        }
        2 => shape(
            v,
            &[
                "schemaVersion",
                "kind",
                "name",
                "types",
                "mode",
                "binding",
                "inputs",
                "witnesses",
                "functions",
                "entry",
                "limits",
            ],
            false,
        )?,
        _ => bail!("unsupported control schema"),
    }
    ensure!(
        text(v, "kind")? == "host-control",
        "unsupported control schema"
    );

    Ok(schema_version)
}
impl Declarations {
    fn parse(v: &Json, schema_version: u32) -> Result<Self> {
        let mut registry = witness::Registry::default();
        let type_declarations = if schema_version == 2 {
            list(v, "types")?.clone()
        } else {
            Vec::new()
        };
        if schema_version == 2 {
            ensure!(
                type_declarations.len() <= 256,
                "control aggregate type limit"
            );
            let mut type_names = BTreeSet::new();
            for declaration in &type_declarations {
                shape(declaration, &["id", "schema"], false)?;
                let id = name(text(declaration, "id")?)?;
                ensure!(
                    host_identifier(&id) && type_names.insert(id.clone()),
                    "invalid or duplicate aggregate type token"
                );
                let bytes = serde_json::to_vec(field(declaration, "schema")?)?;
                registry.register_json(&format!("Aggregate:{id}"), &bytes)?;
            }
        }
        let registered_schemas = registry
            .declarations()?
            .into_iter()
            .map(|declaration| {
                Ok((
                    text(&declaration, "id")?.to_owned(),
                    field(&declaration, "schema")?.clone(),
                ))
            })
            .collect::<Result<BTreeMap<_, _>>>()?;
        shape(field(v, "limits")?, &["maxSteps"], false)?;
        let max_steps = field(field(v, "limits")?, "maxSteps")?
            .as_u64()
            .ok_or_else(|| anyhow!("invalid control fuel"))?;
        ensure!(
            max_steps > 0 && max_steps <= MAX_STEPS as u64,
            "control execution policy limit"
        );
        let mut inputs = Vec::new();
        let mut names = BTreeSet::new();
        ensure!(
            list(v, "inputs")?.len() <= MAX_ARGUMENTS,
            "control input limit"
        );
        for input in list(v, "inputs")? {
            shape(input, &["name", "type", "visibility"], true)?;
            let n = name(text(input, "name")?)?;
            ensure!(names.insert(n.clone()), "duplicate control input");
            let t = text(input, "type")?.to_owned();
            let input_type = parse_type(&t, &registry)?;
            let visibility = text(input, "visibility")?;
            ensure!(
                ["public", "private"].contains(&visibility),
                "invalid control visibility"
            );
            if visibility == "private" {
                validate_private_type(&input_type)?;
            }
            inputs.push((n, t, visibility == "private"));
        }

        let WitnessDeclarations {
            witnesses,
            typed_witnesses,
            signature_jsons,
        } = witness_declarations(v, schema_version, &registry)?;
        Ok(Self {
            registry,
            type_declarations,
            registered_schemas,
            inputs,
            witnesses,
            typed_witnesses,
            signature_jsons,
            max_steps: max_steps as usize,
        })
    }
    fn functions(
        &self,
        v: &Json,
        schema_version: u32,
    ) -> Result<(String, BTreeMap<String, Arc<Function>>)> {
        let Self {
            registry,
            registered_schemas,
            inputs,
            witnesses,
            typed_witnesses,
            ..
        } = self;
        let raw = list(v, "functions")?;
        ensure!(
            !raw.is_empty() && raw.len() <= MAX_FUNCTIONS,
            "control function limit"
        );
        let mut signatures = BTreeMap::new();
        for f in raw {
            shape(f, &["id", "name", "parameters", "resultType", "body"], true)?;
            let id = name(text(f, "id")?)?;
            name(text(f, "name")?)?;
            let signature = Signature {
                parameters: parse_parameters(f, registry)?,
                result: parse_type(text(f, "resultType")?, registry)?,
            };
            ensure!(
                signatures.insert(id, signature).is_none(),
                "duplicate control function"
            );
        }
        let entry = text(v, "entry")?.to_owned();
        let sig = signatures
            .get(&entry)
            .ok_or_else(|| anyhow!("unknown control entry"))?;
        ensure!(sig.parameters.len() == inputs.len(), "control entry arity");
        for ((_, t, _), (_, expected)) in inputs.iter().zip(&sig.parameters) {
            ensure!(
                subtype(&parse_type(t, registry)?, expected),
                "control entry type"
            );
        }
        let mut functions = BTreeMap::new();
        let mut total = 0;
        for f in raw {
            let id = text(f, "id")?.to_owned();
            let signature = signatures[&id].clone();
            let env = signature.parameters.iter().cloned().collect();
            let mut parser = Parser {
                signatures: &signatures,
                witnesses,
                typed_witnesses,
                registry,
                registered_schemas,
                fab_layouts: BTreeMap::new(),
                aggregate_bytes_lengths: BTreeMap::new(),
                schema_version,
                nodes: 0,
                deepest: 0,
                calls: vec![],
                witness_sites: BTreeSet::new(),
            };
            let body = parser.block(list(f, "body")?, &env, &signature.result, 1)?;
            ensure!(
                signature.result == Type::Unit || body.must_return,
                "control fall-through returns unit"
            );
            total += parser.nodes;
            ensure!(total <= MAX_NODES, "control source node limit");
            let calls = parser.calls;
            let witness_sites = parser.witness_sites;
            let nodes = parser.nodes;
            let deepest = parser.deepest;
            let depth_statements = body
                .statements
                .len()
                .saturating_sub(flat_witness_run_depth_discount(&body.statements));
            functions.insert(
                id,
                Arc::new(Function {
                    nodes: 3 * (nodes + signature.parameters.len() + 2),
                    depth: 3 * (depth_statements + deepest + signature.parameters.len() + 2),
                    signature,
                    body,
                    calls,
                    witness_sites,
                }),
            );
        }
        Ok((entry, functions))
    }
}
struct WitnessDeclarations {
    witnesses: BTreeMap<String, String>,
    typed_witnesses: BTreeMap<String, witness::WitnessSignature>,
    signature_jsons: Vec<Json>,
}
fn witness_declarations(
    v: &Json,
    schema_version: u32,
    registry: &witness::Registry,
) -> Result<WitnessDeclarations> {
    let mut witnesses = BTreeMap::new();
    let mut typed_witnesses = BTreeMap::new();
    let mut signature_jsons = Vec::new();
    ensure!(
        list(v, "witnesses")?.len() <= MAX_WITNESSES,
        "control witness limit"
    );
    if schema_version == 1 {
        for witness in list(v, "witnesses")? {
            shape(witness, &["name", "type"], true)?;
            let n = name(text(witness, "name")?)?;
            ensure!(host_identifier(&n), "invalid control witness identifier");
            let t = text(witness, "type")?.to_owned();
            let witness_type = Type::Scalar(ScalarType::parse(&t)?);
            validate_private_type(&witness_type)?;
            ensure!(
                witnesses.insert(n, t).is_none(),
                "duplicate control witness"
            );
        }
    } else {
        for signature_json in list(v, "witnesses")? {
            let signature = witness_signature(signature_json, registry)?;
            ensure!(
                typed_witnesses
                    .insert(signature.name.clone(), signature)
                    .is_none(),
                "duplicate typed witness signature"
            );
            signature_jsons.push(signature_json.clone());
        }
    }

    Ok(WitnessDeclarations {
        witnesses,
        typed_witnesses,
        signature_jsons,
    })
}
fn call_graph_cost(
    id: &str,
    functions: &BTreeMap<String, Arc<Function>>,
    stack: &mut BTreeSet<String>,
    cache: &mut BTreeMap<String, (usize, usize, usize)>,
    visits: &mut usize,
) -> Result<(usize, usize, usize)> {
    *visits += 1;
    ensure!(*visits <= 65536, "control call analysis limit");
    ensure!(!stack.contains(id), "recursive control call");
    if let Some(c) = cache.get(id) {
        ensure!(stack.len() + c.2 <= 64, "control call depth limit");
        return Ok(*c);
    };
    ensure!(stack.len() < 64, "control call depth limit");
    stack.insert(id.into());
    let f = &functions[id];
    let mut nodes = f.nodes;
    let mut depth = 0;
    let mut calls = 0;
    for child in &f.calls {
        let (n, d, c) = call_graph_cost(child, functions, stack, cache, visits)?;
        nodes = nodes.saturating_add(n).min(65537);
        depth = depth.max(d);
        calls = calls.max(c);
        ensure!(nodes <= 65536, "control expanded node limit");
    }
    stack.remove(id);
    depth = f.depth.saturating_add(depth).min(257);
    ensure!(depth <= 256 && calls < 64, "control expanded depth limit");
    let answer = (nodes, depth, calls + 1);
    cache.insert(id.into(), answer);
    Ok(answer)
}
fn authenticated_binding(v: &Json, expected_binding_sha256: Option<&str>) -> Result<Json> {
    let raw_binding = field(v, "binding")?
        .as_str()
        .ok_or_else(|| anyhow!("native control plan requires witness binding"))?;
    let expected = expected_binding_sha256
        .ok_or_else(|| anyhow!("trusted witness binding digest required"))?;
    ensure!(
        expected.len() == 64
            && expected
                .bytes()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte)),
        "invalid trusted witness binding digest"
    );
    let actual = hex::encode(Sha256::digest(raw_binding.as_bytes()));
    ensure!(actual == expected, "witness binding digest mismatch");
    let parsed: Json =
        serde_json::from_str(raw_binding).map_err(|_| anyhow!("invalid native witness binding"))?;
    raw_preflight(&parsed)?;
    ensure!(
        serde_json::to_vec(&parsed)?.len() <= MAX_BYTES,
        "native witness binding byte limit"
    );
    Ok(parsed)
}
impl Plan {
    pub(super) fn parse(v: &Json, expected_binding_sha256: Option<&str>) -> Result<Self> {
        let schema_version = control_schema(v, expected_binding_sha256)?;
        let declarations = Declarations::parse(v, schema_version)?;
        let (entry, functions) = declarations.functions(v, schema_version)?;
        let Declarations {
            registry,
            type_declarations,
            inputs,
            witnesses,
            typed_witnesses,
            signature_jsons,
            max_steps,
            ..
        } = declarations;
        call_graph_cost(
            &entry,
            &functions,
            &mut BTreeSet::new(),
            &mut BTreeMap::new(),
            &mut 0,
        )?;
        let mode = if schema_version == 2 {
            Some(text(v, "mode")?.to_owned())
        } else {
            None
        };
        let (binding, native_relation, bound_calls, ledger_calls, native_input_types) =
            match (schema_version, mode.as_deref()) {
                (1, None) => (None, None, vec![], BTreeMap::new(), BTreeMap::new()),
                (2, Some("host")) => {
                    ensure!(
                        field(v, "binding")?.is_null() && expected_binding_sha256.is_none(),
                        "host control plan must not carry native bindings"
                    );
                    (None, None, vec![], BTreeMap::new(), BTreeMap::new())
                }
                (2, Some("native")) => {
                    let parsed = authenticated_binding(v, expected_binding_sha256)?;
                    let bound_calls = validate_native_binding(
                        &parsed,
                        text(v, "name")?,
                        &entry,
                        &typed_witnesses,
                        &signature_jsons,
                        &type_declarations,
                        &inputs,
                        &functions,
                        &registry,
                    )?;
                    let target_kind = text(field(&parsed, "target")?, "kind")?;
                    let ledger_calls = validate_native_ledger_calls(
                        &parsed,
                        target_kind,
                        &typed_witnesses,
                        &bound_calls,
                        &registry,
                    )?;
                    let native_input_types = list(&parsed, "circuitInputs")?
                        .iter()
                        .map(|input| {
                            Ok((
                                text(input, "name")?.to_owned(),
                                text(input, "type")?.to_owned(),
                            ))
                        })
                        .collect::<Result<BTreeMap<_, _>>>()?;
                    let native_relation = field(&parsed, "nativeRelation")?.clone();
                    (
                        Some(parsed),
                        Some(native_relation),
                        bound_calls,
                        ledger_calls,
                        native_input_types,
                    )
                }
                _ => bail!("invalid control execution mode"),
            };
        Ok(Self {
            schema_version,
            mode,
            functions,
            inputs,
            witnesses,
            signatures: typed_witnesses,
            registry,
            binding,
            native_relation,
            bound_calls,
            ledger_calls,
            native_input_types,
            entry,
            name: name(text(v, "name")?)?,
            max_steps,
        })
    }
}
