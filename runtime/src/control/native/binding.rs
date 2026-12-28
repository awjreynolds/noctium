use super::super::descriptor::{canonical_index, field, host_identifier, list, name, shape, text};
use super::super::limits::MAX_NODES;
use super::super::syntax::Function;
use super::super::types::{Type, parse_type, scalar_type, supported_ledger_read_type};
use super::guard::{guard_is_bool, guard_references, native_binding_version};
use super::relation::{matching_native_input_type, validate_relation_inputs};
use crate::{ScalarType, witness};
use anyhow::{Result, anyhow, bail, ensure};
use serde_json::Value as Json;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

struct NativeBindingHeader {
    version: u32,
    call_inputs: Vec<String>,
}

fn checked_native_binding_header(
    binding: &Json,
    plan_name: &str,
    signature_jsons: &[Json],
    type_declarations: &[Json],
) -> Result<NativeBindingHeader> {
    let has_ledger_inputs = binding.get("ledgerInputs").is_some();
    let has_ledger_calls = binding.get("ledgerCalls").is_some();
    let call_inputs = crate::call_inputs::call_input_names(binding)?;
    let binding_version = native_binding_version(binding)?;
    ensure!(
        binding_version == 1 || binding_version == 2,
        "unsupported native witness binding version"
    );
    let mut fields = vec![
        "schemaVersion",
        "kind",
        "circuitName",
        "sourceExport",
        "target",
        "types",
        "inputBindings",
        "nativeRelation",
        "circuitInputs",
        "circuitOutputs",
        "signatures",
        "calls",
    ];
    if has_ledger_inputs {
        fields.push("ledgerInputs");
    }
    if has_ledger_calls {
        fields.push("ledgerCalls");
    }
    if binding.get("callInputs").is_some() {
        fields.push("callInputs");
    }
    shape(binding, &fields, false)?;
    ensure!(
        text(binding, "kind")? == "typed-witness-bindings"
            && text(binding, "sourceExport")? == plan_name,
        "invalid native witness binding identity"
    );
    name(text(binding, "circuitName")?)?;
    ensure!(
        field(binding, "nativeRelation")?.is_object(),
        "invalid native relation binding"
    );
    ensure!(
        field(binding, "signatures")? == &Json::Array(signature_jsons.to_vec()),
        "native witness signature mismatch"
    );
    ensure!(
        field(binding, "types")? == &Json::Array(type_declarations.to_vec()),
        "native witness aggregate type mismatch"
    );
    validate_native_binding_target(binding, has_ledger_inputs, &call_inputs)?;
    Ok(NativeBindingHeader {
        version: binding_version,
        call_inputs,
    })
}

fn validate_native_binding_target(
    binding: &Json,
    has_ledger_inputs: bool,
    call_inputs: &[String],
) -> Result<()> {
    let target = field(binding, "target")?;
    let target_kind = text(target, "kind")?;
    match target_kind {
        "standalone" => shape(target, &["kind"], false)?,
        "entrypoint" => {
            shape(
                target,
                &[
                    "kind",
                    "contractName",
                    "entrypoint",
                    "nativeCircuitFile",
                    "targetProfile",
                ],
                false,
            )?;
            for key in [
                "contractName",
                "entrypoint",
                "nativeCircuitFile",
                "targetProfile",
            ] {
                ensure!(
                    host_identifier(text(target, key)?),
                    "invalid native target identity"
                );
            }
        }
        _ => bail!("invalid native target identity"),
    }
    ensure!(
        target_kind != "standalone" || !has_ledger_inputs,
        "standalone native witness binding cannot declare ledger inputs"
    );
    ensure!(
        target_kind == "entrypoint" || call_inputs.is_empty(),
        "standalone native witness binding cannot declare call inputs"
    );
    Ok(())
}

struct NativeDeclaredInputs {
    circuit_inputs: BTreeMap<String, (String, String)>,
    relation_input_order: Vec<(String, String)>,
    ledger_inputs: BTreeMap<String, (String, String)>,
}

fn checked_native_input_descriptors(
    binding: &Json,
    registry: &witness::Registry,
) -> Result<NativeDeclaredInputs> {
    let mut circuit_inputs = BTreeMap::new();
    let mut relation_input_order = Vec::new();
    for input in list(binding, "circuitInputs")? {
        shape(input, &["name", "type", "visibility"], false)?;
        let input_name = name(text(input, "name")?)?;
        let input_type = text(input, "type")?.to_owned();
        scalar_type(&parse_type(&input_type, registry)?)?;
        let visibility = text(input, "visibility")?;
        ensure!(
            ["public", "private"].contains(&visibility)
                && circuit_inputs
                    .insert(input_name.clone(), (input_type, visibility.to_owned()))
                    .is_none(),
            "invalid or duplicate native circuit input"
        );
        relation_input_order.push((input_name, visibility.to_owned()));
    }
    ensure!(circuit_inputs.len() <= 4096, "native circuit input limit");
    let ledger_input_descriptors: &[Json] = match binding.get("ledgerInputs") {
        Some(value) => value
            .as_array()
            .map(Vec::as_slice)
            .ok_or_else(|| anyhow!("invalid native ledger input list"))?,
        None => &[],
    };
    ensure!(
        circuit_inputs
            .len()
            .checked_add(ledger_input_descriptors.len())
            .is_some_and(|count| count <= 4096),
        "native relation input limit"
    );
    let mut ledger_inputs = BTreeMap::<String, (String, String)>::new();
    for input in ledger_input_descriptors {
        shape(input, &["name", "type", "visibility"], false)?;
        let input_name = name(text(input, "name")?)?;
        let input_type = text(input, "type")?.to_owned();
        let scalar = ScalarType::parse(&input_type)?;
        ensure!(
            supported_ledger_read_type(&scalar),
            "unsupported native ledger input type"
        );
        let visibility = text(input, "visibility")?;
        ensure!(
            visibility == "public",
            "native ledger inputs must be public"
        );
        ensure!(
            ledger_inputs
                .insert(input_name.clone(), (input_type, visibility.to_owned()))
                .is_none(),
            "duplicate native ledger input"
        );
        relation_input_order.push((input_name, visibility.to_owned()));
    }
    ensure!(
        circuit_inputs
            .len()
            .checked_add(ledger_inputs.len())
            .is_some_and(|count| count <= 4096),
        "native relation input limit"
    );
    validate_native_output_descriptors(binding, registry)?;
    Ok(NativeDeclaredInputs {
        circuit_inputs,
        relation_input_order,
        ledger_inputs,
    })
}

fn validate_native_output_descriptors(binding: &Json, registry: &witness::Registry) -> Result<()> {
    let mut output_names = BTreeSet::new();
    for output in list(binding, "circuitOutputs")? {
        shape(output, &["name", "type"], false)?;
        let output_name = name(text(output, "name")?)?;
        scalar_type(&parse_type(text(output, "type")?, registry)?)?;
        ensure!(
            output_names.insert(output_name),
            "duplicate native circuit output"
        );
    }
    Ok(())
}

struct NativeSourceInputs {
    expected_inputs: BTreeMap<String, (String, String)>,
    source_input_names: BTreeSet<String>,
}

fn checked_native_source_inputs(
    binding: &Json,
    source_inputs: &[(String, String, bool)],
    circuit_inputs: &BTreeMap<String, (String, String)>,
    call_inputs: &[String],
    registry: &witness::Registry,
) -> Result<NativeSourceInputs> {
    let mut expected_inputs = BTreeMap::<String, (String, String)>::new();
    let mut source_input_names = BTreeSet::new();
    let mut private_parameters = BTreeSet::new();
    let input_bindings = list(binding, "inputBindings")?;
    ensure!(
        input_bindings.len() == source_inputs.len(),
        "native source input binding count"
    );
    for ((source_name, source_type, is_private), input_binding) in
        source_inputs.iter().zip(input_bindings)
    {
        shape(input_binding, &["name", "type", "inputs"], false)?;
        ensure!(
            text(input_binding, "name")? == source_name
                && text(input_binding, "type")? == source_type,
            "native source input binding mismatch"
        );
        let expected_leaf_types = registry.leaf_types(source_type)?;
        let bound_names = list(input_binding, "inputs")?;
        ensure!(
            bound_names.len() == expected_leaf_types.len(),
            "native source input leaf count"
        );
        for (input_name, leaf_type) in bound_names.iter().zip(expected_leaf_types) {
            let input_name = input_name
                .as_str()
                .ok_or_else(|| anyhow!("invalid native source input binding"))?;
            let visibility = if *is_private { "private" } else { "public" };
            ensure!(
                expected_inputs
                    .insert(
                        input_name.to_owned(),
                        (leaf_type.clone(), visibility.to_owned())
                    )
                    .is_none(),
                "duplicate native source input leaf"
            );
            source_input_names.insert(input_name.to_owned());
            let Some((actual_type, actual_visibility)) = circuit_inputs.get(input_name) else {
                bail!("unknown native source circuit input")
            };
            ensure!(
                matching_native_input_type(actual_type, &leaf_type)
                    && actual_visibility == visibility,
                "native source leaf does not match its circuit input"
            );
        }
        if !call_inputs.is_empty() && *is_private {
            if ScalarType::parse(source_type).is_ok()
                && bound_names.len() == 1
                && bound_names[0].as_str() == Some(source_name)
            {
                private_parameters.insert(source_name.as_str());
            } else if matches!(parse_type(source_type, registry)?, Type::Aggregate(_)) {
                let members: Vec<_> = bound_names.iter().filter_map(Json::as_str).collect();
                if call_inputs
                    .iter()
                    .any(|input| members.contains(&input.as_str()))
                {
                    let start = call_inputs
                        .iter()
                        .position(|input| Some(input.as_str()) == members.first().copied());
                    ensure!(
                        start
                            .and_then(|start| call_inputs.get(start..start + members.len()))
                            .is_some_and(|fields| {
                                fields
                                    .iter()
                                    .map(String::as_str)
                                    .eq(members.iter().copied())
                            }),
                        "native aggregate call input must commit all leaves in layout order"
                    );
                    private_parameters.extend(members);
                }
            }
        }
    }
    ensure!(
        call_inputs
            .iter()
            .all(|name| private_parameters.contains(name.as_str())),
        "native call inputs must come from private source parameters"
    );
    Ok(NativeSourceInputs {
        expected_inputs,
        source_input_names,
    })
}

struct NativeWitnessBindingContext<'a> {
    binding_version: u32,
    entry: &'a str,
    functions: &'a BTreeMap<String, Arc<Function>>,
    signatures: &'a BTreeMap<String, witness::WitnessSignature>,
    registry: &'a witness::Registry,
    circuit_inputs: &'a BTreeMap<String, (String, String)>,
    source_input_names: &'a BTreeSet<String>,
    guard_input_types: &'a BTreeMap<String, String>,
}

fn validate_native_witness_calls(
    calls: &[Json],
    context: &NativeWitnessBindingContext<'_>,
    expected_inputs: &mut BTreeMap<String, (String, String)>,
) -> Result<()> {
    let mut witness_slot_ordinals = BTreeMap::new();
    for (ordinal, call) in calls.iter().enumerate() {
        bind_native_witness_call(
            ordinal,
            call,
            context,
            expected_inputs,
            &mut witness_slot_ordinals,
        )?;
    }
    for (id, function) in context.functions {
        for site in &function.witness_sites {
            ensure!(
                calls.iter().any(|call| {
                    text(call, "site").ok() == Some(site.as_str())
                        && list(call, "path")
                            .ok()
                            .and_then(|path| path.last())
                            .and_then(Json::as_str)
                            == Some(id.as_str())
                }),
                "unbound native witness call site"
            );
        }
    }
    ensure!(
        expected_inputs.len() == context.circuit_inputs.len()
            && expected_inputs
                .iter()
                .all(|(name, (semantic_type, visibility))| {
                    context.circuit_inputs.get(name).is_some_and(
                        |(declared_type, declared_visibility)| {
                            matching_native_input_type(declared_type, semantic_type)
                                && declared_visibility == visibility
                        },
                    )
                }),
        "unbound native circuit input"
    );
    Ok(())
}

fn bind_native_witness_call(
    ordinal: usize,
    call: &Json,
    context: &NativeWitnessBindingContext<'_>,
    expected_inputs: &mut BTreeMap<String, (String, String)>,
    witness_slot_ordinals: &mut BTreeMap<String, usize>,
) -> Result<()> {
    if context.binding_version == 2 {
        shape(
            call,
            &[
                "ordinal",
                "site",
                "path",
                "name",
                "resultType",
                "inputs",
                "guard",
            ],
            false,
        )?;
    } else {
        shape(
            call,
            &["ordinal", "site", "path", "name", "resultType", "inputs"],
            false,
        )?;
    }
    ensure!(
        canonical_index(text(call, "ordinal")?)? == ordinal,
        "native witness call ordinal mismatch"
    );
    let site = text(call, "site")?;
    let signature = context
        .signatures
        .get(text(call, "name")?)
        .ok_or_else(|| anyhow!("unknown bound witness signature"))?;
    ensure!(
        host_identifier(site) && text(call, "resultType")? == signature.result_type,
        "native witness call signature mismatch"
    );
    let path = list(call, "path")?;
    ensure!(
        !path.is_empty() && path.len() <= 64,
        "invalid native witness call path"
    );
    let path = path
        .iter()
        .map(Json::as_str)
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| anyhow!("invalid native witness call path"))?;
    ensure!(
        path.first() == Some(&context.entry),
        "native witness path entry mismatch"
    );
    for id in &path {
        ensure!(
            context.functions.contains_key(*id),
            "unknown native witness path function"
        );
    }
    for pair in path.windows(2) {
        ensure!(
            context.functions[pair[0]]
                .calls
                .iter()
                .any(|child| child == pair[1]),
            "invalid native witness call path"
        );
    }
    ensure!(
        context.functions[*path.last().unwrap()]
            .witness_sites
            .contains(site),
        "native witness call site mismatch"
    );
    bind_native_witness_call_inputs(
        ordinal,
        call,
        signature,
        context,
        expected_inputs,
        witness_slot_ordinals,
    )?;
    if context.binding_version == 2 {
        validate_native_witness_guard(call, ordinal, context, witness_slot_ordinals)?;
    }
    Ok(())
}

fn bind_native_witness_call_inputs(
    ordinal: usize,
    call: &Json,
    signature: &witness::WitnessSignature,
    context: &NativeWitnessBindingContext<'_>,
    expected_inputs: &mut BTreeMap<String, (String, String)>,
    witness_slot_ordinals: &mut BTreeMap<String, usize>,
) -> Result<()> {
    let result_type = parse_type(&signature.result_type, context.registry)?;
    let leaf_types = match result_type {
        Type::Unit => vec![],
        Type::Scalar(_) => vec![signature.result_type.clone()],
        Type::Aggregate(ref token) => context.registry.leaf_types(token)?,
    };
    let inputs = list(call, "inputs")?;
    ensure!(
        inputs.len() == leaf_types.len(),
        "native witness input binding arity"
    );
    for (input, leaf_type) in inputs.iter().zip(leaf_types) {
        let input = input
            .as_str()
            .ok_or_else(|| anyhow!("invalid native witness input binding"))?;
        ensure!(
            expected_inputs
                .insert(input.to_owned(), (leaf_type.clone(), "private".into()))
                .is_none(),
            "duplicate native witness leaf binding"
        );
        witness_slot_ordinals.insert(input.to_owned(), ordinal);
        let Some((actual_type, visibility)) = context.circuit_inputs.get(input) else {
            bail!("unknown native witness circuit input")
        };
        ensure!(
            matching_native_input_type(actual_type, &leaf_type) && visibility == "private",
            "native witness leaf is not a matching private circuit input"
        );
    }
    Ok(())
}

fn validate_native_witness_guard(
    call: &Json,
    ordinal: usize,
    context: &NativeWitnessBindingContext<'_>,
    witness_slot_ordinals: &BTreeMap<String, usize>,
) -> Result<()> {
    let guard = field(call, "guard")?;
    ensure!(guard.is_object(), "invalid native witness guard");
    let expression: crate::Expr = serde_json::from_value(guard.clone())
        .map_err(|_| anyhow!("invalid native witness guard"))?;
    let mut references = BTreeSet::new();
    guard_references(guard, &mut Vec::new(), &mut references)?;
    for reference in &references {
        ensure!(
            context.source_input_names.contains(reference)
                || witness_slot_ordinals
                    .get(reference)
                    .is_some_and(|slot_ordinal| *slot_ordinal < ordinal),
            "native witness guard references an unavailable input"
        );
    }
    ensure!(
        guard_is_bool(&expression, context.guard_input_types, &mut Vec::new())?,
        "native witness guard must be Bool"
    );
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "Check each supplied invocation field against its independent binding"
)]
pub(in crate::control) fn validate_native_binding(
    binding: &Json,
    plan_name: &str,
    entry: &str,
    signatures: &BTreeMap<String, witness::WitnessSignature>,
    signature_jsons: &[Json],
    type_declarations: &[Json],
    source_inputs: &[(String, String, bool)],
    functions: &BTreeMap<String, Arc<Function>>,
    registry: &witness::Registry,
) -> Result<Vec<Json>> {
    let header =
        checked_native_binding_header(binding, plan_name, signature_jsons, type_declarations)?;
    let binding_version = header.version;
    let call_inputs = header.call_inputs;
    let declared_inputs = checked_native_input_descriptors(binding, registry)?;
    let circuit_inputs = declared_inputs.circuit_inputs;
    let relation_input_order = declared_inputs.relation_input_order;
    let ledger_inputs = declared_inputs.ledger_inputs;

    let calls = list(binding, "calls")?;
    ensure!(
        calls.len() <= MAX_NODES,
        "native witness call binding limit"
    );
    let source_bindings = checked_native_source_inputs(
        binding,
        source_inputs,
        &circuit_inputs,
        &call_inputs,
        registry,
    )?;
    let mut expected_inputs = source_bindings.expected_inputs;
    let source_input_names = source_bindings.source_input_names;

    let guard_input_types = circuit_inputs
        .iter()
        .map(|(name, (ty, _))| (name.clone(), ty.clone()))
        .collect::<BTreeMap<_, _>>();
    let context = NativeWitnessBindingContext {
        binding_version,
        entry,
        functions,
        signatures,
        registry,
        circuit_inputs: &circuit_inputs,
        source_input_names: &source_input_names,
        guard_input_types: &guard_input_types,
    };
    validate_native_witness_calls(calls, &context, &mut expected_inputs)?;

    let mut relation_inputs = expected_inputs;
    for (input_name, (input_type, visibility)) in ledger_inputs {
        ensure!(
            !source_inputs
                .iter()
                .any(|(source_name, _, _)| source_name == &input_name)
                && relation_inputs
                    .insert(input_name, (input_type, visibility))
                    .is_none(),
            "native ledger input collides with source or witness input"
        );
    }
    validate_relation_inputs(
        field(binding, "nativeRelation")?,
        &relation_inputs,
        &relation_input_order,
        &call_inputs,
    )?;
    Ok(calls.to_vec())
}
