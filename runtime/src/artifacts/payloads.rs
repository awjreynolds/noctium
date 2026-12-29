use super::{
    BTreeMap, NATIVE_ABI_VERSION, Payloads, Result, Role, Value, digest, error, file_limit,
    hex_length, json, normalize_toolchain, one, only_fields, require, validate_profile,
};
pub(super) const NATIVE_PLAN_FIELDS: &[&str] = &[
    "continuations",
    "schemaVersion",
    "nativeCircuitFile",
    "contractName",
    "entrypoint",
    "operations",
    "reads",
    "returns",
    "returnViews",
    "callInputs",
    "callInputViews",
    "constructor",
    "state",
    "stateLayout",
    "circuit",
    "guards",
    "priorState",
    "target",
    "targetProfile",
    "opaqueBytesCodec",
];

pub(super) fn validate_plan_profile(plan: &Value) -> Result<()> {
    if let Some(codec) = plan.get("opaqueBytesCodec") {
        require(
            codec == crate::ledger_schema::key_codec::OPAQUE_BYTES_CODEC
                || codec == crate::ledger_schema::key_codec::BINARY_KEY_CODEC,
            "plan_mismatch",
            "unsupported opaque byte codec",
        )?;
    }
    require(
        crate::profile::validate_plan(
            plan.get("target").and_then(Value::as_str),
            plan.get("targetProfile"),
        ),
        "profile_mismatch",
        "plan target differs from linked native consumer",
    )?;
    Ok(())
}

/// Whether the compiler run that wrote this metadata was asked for one artifact role.
fn selects_role(metadata: &Value, role: &str) -> bool {
    metadata["roles"]
        .as_array()
        .is_some_and(|roles| roles.iter().any(|selected| selected == role))
}

pub(super) fn validate_compiler_inventory(
    metadata: &Value,
    plan: &Value,
    payloads: &Payloads,
) -> Result<()> {
    let files = metadata["artifacts"].as_array().ok_or_else(|| {
        error(
            "unsupported_schema",
            "compiler metadata lacks artifact inventory",
        )
    })?;
    let mut roles = BTreeMap::new();
    let mut rust_binding_hashes = BTreeMap::new();
    for row in files {
        validate_inventory_row(metadata, row, &mut roles, &mut rust_binding_hashes)?;
    }
    validate_selected_inventory(plan, payloads, &roles, &rust_binding_hashes)
}

fn validate_inventory_row<'a>(
    metadata: &Value,
    row: &'a Value,
    roles: &mut BTreeMap<&'a str, &'a str>,
    rust_binding_hashes: &mut BTreeMap<&'a str, &'a str>,
) -> Result<()> {
    let file = row["file"]
        .as_str()
        .ok_or_else(|| error("unsupported_schema", "artifact inventory lacks file name"))?;
    let role = row["role"].as_str().unwrap_or_default();
    if role == "typescriptBinding" {
        only_fields(row, &["file", "role", "sha256", "abiVersion"])?;
        require(
            row["abiVersion"] == 1 && hex_length(row["sha256"].as_str().unwrap_or_default(), 64),
            "unsupported_schema",
            "TypeScript binding requires ABI 1 and lowercase SHA-256",
        )?;
    } else if role == "rustBinding" {
        only_fields(row, &["file", "role", "sha256"])?;
        let sha256 = row["sha256"].as_str().unwrap_or_default();
        require(
            hex_length(sha256, 64),
            "unsupported_schema",
            "Rust binding inventory digest must be lowercase SHA-256",
        )?;
        rust_binding_hashes.insert(file, sha256);
    } else {
        only_fields(row, &["file", "role"])?;
    }
    let name = if role == "typescriptBinding" {
        file.strip_prefix("bindings/typescript/")
            .unwrap_or_default()
    } else if role == "rustBinding" {
        file.strip_prefix("bindings/rust/").unwrap_or_default()
    } else {
        file
    };
    let suffix_ok = match role {
        "ledger" => file.ends_with(".zkir") || file.ends_with(".impact.json"),
        "standalone" => file.ends_with(".zkir"),
        "witness" => file.ends_with(".witness.json") || file.ends_with(".witness.control.json"),
        "control" => file.ends_with(".control.json"),
        "specialization" => file.ends_with(".specialization.json"),
        "observations" => file.ends_with(".observations.json"),
        "rustBinding" => name.ends_with(".rs"),
        "typescriptBinding" => name.ends_with(".ts"),
        _ => false,
    };
    require(
        !name.contains(['/', '\\', '\0'])
            && suffix_ok
            && selects_role(metadata, role)
            && roles.insert(file, role).is_none(),
        "unsupported_schema",
        "invalid or duplicate compiler artifact inventory entry",
    )
}

fn validate_selected_inventory(
    plan: &Value,
    payloads: &Payloads,
    roles: &BTreeMap<&str, &str>,
    rust_binding_hashes: &BTreeMap<&str, &str>,
) -> Result<()> {
    for (payload_role, compiler_role) in [
        (Role::Circuit, "ledger"),
        (Role::Plan, "ledger"),
        (Role::WitnessBinding, "witness"),
        (Role::WitnessControl, "witness"),
        (Role::RustBinding, "rustBinding"),
    ] {
        if payloads.contains_key(&payload_role) {
            let (file, bytes) = one(payloads, payload_role)?;
            let inventory_file = if payload_role == Role::RustBinding {
                format!("bindings/rust/{file}")
            } else {
                file.to_owned()
            };
            require(
                roles.get(inventory_file.as_str()) == Some(&compiler_role),
                "plan_mismatch",
                "selected artifact differs from the compiler inventory",
            )?;
            if payload_role == Role::RustBinding {
                let actual = digest(bytes);
                require(
                    rust_binding_hashes.get(inventory_file.as_str()) == Some(&actual.as_str()),
                    "plan_mismatch",
                    "selected Rust module bytes differ from the compiler inventory",
                )?;
            }
        }
    }
    if let Some(standalone) = plan["circuit"].get("file") {
        require(
            standalone
                .as_str()
                .is_some_and(|file| roles.get(file) == Some(&"standalone")),
            "plan_mismatch",
            "plan standalone file differs from the compiler inventory",
        )?;
    }
    Ok(())
}

pub(super) fn same_prior_cells(contract: &Value, plan: &Value) -> Result<()> {
    require(
        contract.get("priorState") == plan.get("priorState"),
        "plan_mismatch",
        "the prior cells of the plan differ from compiler metadata",
    )
}

pub(super) fn validate_payloads(payloads: &Payloads, omit_prover_key: bool) -> Result<()> {
    for role in [Role::VerifierKey, Role::ProverKey] {
        if role == Role::ProverKey && omit_prover_key {
            continue;
        }
        require(
            !one(payloads, role)?.1.is_empty(),
            "invalid_file",
            "public key file must be nonempty",
        )?;
    }
    validate_public_payloads(payloads)
}

pub(super) fn validate_public_payloads(payloads: &Payloads) -> Result<()> {
    require(
        payloads
            .get(&Role::Source)
            .is_some_and(|sources| !sources.is_empty()),
        "missing_role",
        "bundle needs explicit source selections",
    )?;
    for role in [
        Role::Circuit,
        Role::Plan,
        Role::Metadata,
        Role::Abi,
        Role::Profile,
        Role::Toolchain,
    ] {
        one(payloads, role)?;
    }
    let (circuit_name, circuit_bytes) = one(payloads, Role::Circuit)?;
    let circuit = validate_selected_circuit(circuit_bytes)?;
    let (plan_name, plan_bytes) = one(payloads, Role::Plan)?;
    let plan = validate_selected_plan(plan_bytes, &circuit, circuit_name)?;
    let profile = validate_selected_profile(payloads)?;
    let metadata = validate_selected_metadata(payloads, &profile)?;
    validate_compiler_inventory(&metadata, &plan, payloads)?;
    let contract = selected_contract(&metadata, &plan)?;
    let entrypoint = selected_entrypoint(&contract, &plan, circuit_name, plan_name)?;
    validate_call_returns(
        &plan,
        &circuit,
        &metadata,
        entrypoint,
        plan_bytes,
        circuit_bytes,
    )?;
    validate_circuit_registration(&metadata, &plan)?;
    validate_witness_payloads(payloads, &metadata, &plan, &circuit, circuit_name)?;
    validate_native_bundle_files(payloads)
}

fn validate_selected_circuit(bytes: &[u8]) -> Result<Value> {
    let circuit = json(bytes)?;
    only_fields(
        &circuit,
        &[
            "version",
            "inputs",
            "outputs",
            "do_communications_commitment",
            "instructions",
        ],
    )?;
    require(
        circuit["version"] == crate::profile::zkir_version()
            && circuit["do_communications_commitment"] == true
            && circuit["instructions"].is_array(),
        "profile_mismatch",
        "bundle requires the selected native ZKIR contract relation",
    )?;
    Ok(circuit)
}

fn validate_selected_plan(bytes: &[u8], circuit: &Value, circuit_name: &str) -> Result<Value> {
    let plan = json(bytes)?;
    only_fields(&plan, NATIVE_PLAN_FIELDS)?;
    if let Some(target) = plan.get("target") {
        require(
            target.is_string(),
            "profile_mismatch",
            "plan target must be a string when present",
        )?;
    }
    validate_plan_profile(&plan)?;
    crate::return_views::validate_return_views_json(&plan).map_err(|_| {
        error(
            "plan_mismatch",
            "invalid composite call return schema or field mapping",
        )
    })?;
    crate::call_inputs::validate_call_inputs_json(&plan, circuit).map_err(|_| {
        error(
            "plan_mismatch",
            "native call inputs do not match the selected circuit header",
        )
    })?;
    require(
        plan["schemaVersion"] == 2
            && plan["circuit"]["sharedBindings"].is_array()
            && plan["nativeCircuitFile"] == circuit_name
            && plan["operations"].is_array()
            && plan["reads"].is_array()
            && plan["state"].is_array()
            && plan["circuit"].is_object(),
        "plan_mismatch",
        "execution plan does not name the selected native circuit",
    )?;
    let contract = plan["contractName"]
        .as_str()
        .ok_or_else(|| error("plan_mismatch", "plan lacks a contract name"))?;
    let entrypoint = plan["entrypoint"]
        .as_str()
        .ok_or_else(|| error("plan_mismatch", "plan lacks an entrypoint name"))?;
    require(
        !contract.is_empty() && !entrypoint.is_empty(),
        "plan_mismatch",
        "contract and entrypoint names must be nonempty",
    )?;
    Ok(plan)
}

fn validate_selected_profile(payloads: &Payloads) -> Result<Value> {
    let profile = json(one(payloads, Role::Profile)?.1)?;
    validate_profile(&profile)?;
    Ok(profile)
}

fn validate_selected_metadata(payloads: &Payloads, profile: &Value) -> Result<Value> {
    let metadata = json(one(payloads, Role::Metadata)?.1)?;
    only_fields(
        &metadata,
        &[
            "schemaVersion",
            "stateLayout",
            "roles",
            "target",
            "targetProfile",
            "qualification",
            "deployable",
            "contracts",
            "circuits",
            "hostWitnessPlans",
            "hostControlPlans",
            "artifacts",
        ],
    )?;
    require(
        metadata["schemaVersion"] == crate::compiler_record::METADATA_VERSION
            && metadata["target"] == crate::profile::NAME
            && metadata["targetProfile"] == *profile,
        "profile_mismatch",
        "compiler metadata does not match the target profile",
    )?;
    Ok(metadata)
}

fn selected_contract<'a>(metadata: &'a Value, plan: &Value) -> Result<&'a Value> {
    let contract = plan["contractName"].as_str().unwrap_or_default();
    let contracts = metadata["contracts"]
        .as_array()
        .ok_or_else(|| error("plan_mismatch", "compiler metadata lacks contracts"))?;
    let matched: Vec<_> = contracts
        .iter()
        .filter(|item| item["name"] == contract)
        .collect();
    require(
        matched.len() == 1,
        "plan_mismatch",
        "selected plan contract is missing or ambiguous",
    )?;
    require(
        matched[0]["state"] == plan["state"],
        "plan_mismatch",
        "plan state schema differs from compiler metadata",
    )?;
    require(
        matched[0].get("constructor") == plan.get("constructor"),
        "plan_mismatch",
        "plan constructor differs from compiler metadata",
    )?;
    same_prior_cells(matched[0], plan)?;
    Ok(matched[0])
}

fn selected_entrypoint<'a>(
    contract: &'a Value,
    plan: &Value,
    circuit_name: &str,
    plan_name: &str,
) -> Result<&'a Value> {
    let entrypoint = plan["entrypoint"].as_str().unwrap_or_default();
    let entries = contract["entrypoints"]
        .as_array()
        .ok_or_else(|| error("plan_mismatch", "metadata lacks entrypoints"))?;
    let matched: Vec<_> = entries
        .iter()
        .filter(|item| item["name"] == entrypoint)
        .collect();
    require(
        matched.len() == 1
            && matched[0]["nativeCircuitFile"] == circuit_name
            && matched[0]["nativePlanFile"] == plan_name
            && matched[0]["circuit"] == plan["circuit"]["name"],
        "plan_mismatch",
        "metadata entrypoint does not match selected plan and circuit",
    )?;
    require(
        matched[0].get("returns") == plan.get("returns"),
        "plan_mismatch",
        "call return schema differs from compiler metadata",
    )?;
    require(
        matched[0].get("returnViews") == plan.get("returnViews"),
        "plan_mismatch",
        "composite call return views differ from compiler metadata",
    )?;
    require(
        matched[0].get("callInputs") == plan.get("callInputs"),
        "plan_mismatch",
        "native call inputs differ from compiler metadata",
    )?;
    require(
        matched[0].get("callInputViews") == plan.get("callInputViews"),
        "plan_mismatch",
        "native call input views differ from compiler metadata",
    )?;
    Ok(matched[0])
}

fn validate_call_returns(
    plan: &Value,
    circuit: &Value,
    metadata: &Value,
    entrypoint: &Value,
    plan_bytes: &[u8],
    circuit_bytes: &[u8],
) -> Result<()> {
    let return_count = match plan.get("returns") {
        None => 0,
        Some(Value::Array(values)) if values.len() <= 256 => {
            let mut count = 0;
            for value in values {
                let ty = value["type"]
                    .as_str()
                    .ok_or_else(|| error("plan_mismatch", "invalid call return type"))?;
                count += crate::ScalarType::parse(ty)
                    .map_err(|_| error("plan_mismatch", "unsupported call return type"))?
                    .call_return_fields();
            }
            require(
                count <= 256,
                "plan_mismatch",
                "too many native call return fields",
            )?;
            count
        }
        _ => return Err(error("plan_mismatch", "invalid call return schema")),
    };
    require(
        circuit["outputs"].as_array().is_some_and(|values| {
            values.len() == return_count && values.iter().all(|value| value == "Scalar<BLS12-381>")
        }),
        "plan_mismatch",
        "native output header differs from the call return schema",
    )?;
    crate::CompilerRecord::from_entrypoint(metadata, entrypoint)
        .and_then(|record| record.verify(plan_bytes, circuit_bytes))
        .map_err(|reason| error("plan_mismatch", reason.to_string()))
}

fn validate_circuit_registration(metadata: &Value, plan: &Value) -> Result<()> {
    let circuits = metadata["circuits"]
        .as_array()
        .ok_or_else(|| error("plan_mismatch", "metadata lacks circuit schemas"))?;
    if !selects_role(metadata, "standalone") {
        require(
            circuits.is_empty() && plan["circuit"].get("file").is_none(),
            "plan_mismatch",
            "plan names a circuit schema that the compiler metadata lacks",
        )
    } else {
        require(
            circuits
                .iter()
                .filter(|value| **value == plan["circuit"])
                .count()
                == 1,
            "plan_mismatch",
            "plan circuit schema differs from compiler metadata",
        )
    }
}

fn validate_native_bundle_files(payloads: &Payloads) -> Result<()> {
    let (_, abi_bytes) = one(payloads, Role::Abi)?;
    let header = std::str::from_utf8(abi_bytes)
        .map_err(|_| error("invalid_abi", "ABI header is not UTF-8"))?;
    require(
        header.contains("noctium_native_begin("),
        "invalid_abi",
        "unsupported native ABI header",
    )?;
    require(
        header.lines().any(|line| line == NATIVE_ABI_VERSION),
        "invalid_abi",
        "native ABI header has no NOCTIUM_NATIVE_ABI_VERSION 1",
    )?;
    require(
        abi_bytes == include_bytes!("../../include/noctium_native.h"),
        "invalid_abi",
        "native ABI header differs from this runtime",
    )?;
    let toolchain = one(payloads, Role::Toolchain)?.1;
    require(
        normalize_toolchain(toolchain)? == toolchain,
        "invalid_provenance",
        "native provenance must use normalized canonical encoding",
    )
}

fn validate_witness_payloads(
    payloads: &Payloads,
    metadata: &Value,
    plan: &Value,
    circuit: &Value,
    circuit_name: &str,
) -> Result<()> {
    validate_host_control_metadata(metadata)?;
    let selected = selected_witness_entrypoint(metadata, plan)?;
    validate_selected_witness_files(payloads, selected, plan, circuit, circuit_name)
}

fn validate_host_control_metadata(metadata: &Value) -> Result<()> {
    if let Some(controls) = metadata.get("hostControlPlans") {
        let controls = controls
            .as_array()
            .ok_or_else(|| error("unsupported_schema", "invalid host control metadata"))?;
        require(
            controls.len() <= 256,
            "limit_exceeded",
            "too many host control metadata entries",
        )?;
        for description in controls {
            only_fields(description, &["name", "file", "nativeGuardQualified"])?;
            require(
                description
                    .as_object()
                    .is_some_and(|value| value.len() == 3)
                    && description["name"]
                        .as_str()
                        .is_some_and(|value| !value.is_empty() && value.len() <= 4096)
                    && description["file"].as_str().is_some_and(|value| {
                        !value.contains('/')
                            && value.len() <= 4096
                            && value.ends_with(".control.json")
                    })
                    && description["nativeGuardQualified"] == false,
                "unsupported_schema",
                "invalid host control metadata",
            )?;
        }
    }
    Ok(())
}

fn selected_witness_entrypoint<'a>(metadata: &'a Value, plan: &Value) -> Result<Option<&'a Value>> {
    let descriptions = match metadata.get("hostWitnessPlans") {
        None => &[][..],
        Some(value) => value
            .as_array()
            .map(Vec::as_slice)
            .ok_or_else(|| error("unsupported_schema", "invalid typed witness metadata"))?,
    };
    require(
        descriptions.len() <= 256,
        "limit_exceeded",
        "too many typed witness metadata entries",
    )?;
    let mut selected = Vec::new();
    for description in descriptions {
        let target = description["target"].as_str();
        let fields: &[&str] = if target == Some("entrypoint") {
            &[
                "circuit",
                "bindingFile",
                "controlFile",
                "target",
                "contract",
                "entrypoint",
                "nativeWitnessQualified",
            ]
        } else {
            &[
                "circuit",
                "bindingFile",
                "controlFile",
                "target",
                "nativeWitnessQualified",
            ]
        };
        only_fields(description, fields)?;
        require(
            description
                .as_object()
                .is_some_and(|object| object.len() == fields.len())
                && matches!(target, Some("entrypoint" | "standalone"))
                && ["circuit", "bindingFile", "controlFile"].iter().all(|key| {
                    description[*key]
                        .as_str()
                        .is_some_and(|value| !value.is_empty() && value.len() <= 4096)
                })
                && description["nativeWitnessQualified"] == false,
            "unsupported_schema",
            "invalid typed witness metadata",
        )?;
        if target == Some("entrypoint") {
            require(
                description["contract"]
                    .as_str()
                    .is_some_and(|value| !value.is_empty() && value.len() <= 4096)
                    && description["entrypoint"]
                        .as_str()
                        .is_some_and(|value| !value.is_empty() && value.len() <= 4096),
                "unsupported_schema",
                "invalid typed witness target",
            )?;
            if description["contract"] == plan["contractName"]
                && description["entrypoint"] == plan["entrypoint"]
            {
                selected.push(description);
            }
        }
    }
    require(
        selected.len() <= 1,
        "plan_mismatch",
        "ambiguous typed witness entrypoint",
    )?;
    Ok(selected.into_iter().next())
}

fn validate_selected_witness_files(
    payloads: &Payloads,
    selected: Option<&Value>,
    plan: &Value,
    circuit: &Value,
    circuit_name: &str,
) -> Result<()> {
    let binding_present = payloads.contains_key(&Role::WitnessBinding);
    let control_present = payloads.contains_key(&Role::WitnessControl);
    let rust_binding_present = payloads.contains_key(&Role::RustBinding);
    let Some(selected) = selected else {
        return require(
            !binding_present && !control_present && !rust_binding_present,
            "plan_mismatch",
            "unreferenced typed witness or Rust binding artifacts",
        );
    };
    let (binding_name, binding) = one(payloads, Role::WitnessBinding)?;
    let (control_name, control) = one(payloads, Role::WitnessControl)?;
    require(
        binding.len() as u64 <= file_limit(Role::WitnessBinding)
            && control.len() as u64 <= file_limit(Role::WitnessControl),
        "limit_exceeded",
        "typed witness artifact exceeds its byte limit",
    )?;
    require(
        selected["bindingFile"] == binding_name
            && selected["controlFile"] == control_name
            && selected["circuit"] == plan["circuit"]["name"],
        "plan_mismatch",
        "typed witness selection differs from compiler metadata",
    )?;
    if rust_binding_present {
        validate_selected_rust_binding(payloads, control_name)?;
    }
    validate_witness_binding(binding, control, plan, circuit, circuit_name)
}

fn validate_selected_rust_binding(payloads: &Payloads, control_name: &str) -> Result<()> {
    let expected = control_name
        .strip_suffix(".witness.control.json")
        .map(|prefix| format!("{prefix}.rs"))
        .ok_or_else(|| error("plan_mismatch", "selected control has no Rust module name"))?;
    let (rust_name, rust_bytes) = one(payloads, Role::RustBinding)?;
    require(
        rust_name == expected && rust_bytes.len() as u64 <= file_limit(Role::RustBinding),
        "plan_mismatch",
        "Rust module does not match the selected witness control",
    )
}

fn validate_witness_binding(
    binding: &[u8],
    control: &[u8],
    plan: &Value,
    circuit: &Value,
    circuit_name: &str,
) -> Result<()> {
    let binding_value = json(binding)?;
    require(
        binding_value["circuitName"] == plan["circuit"]["name"]
            && binding_value["circuitInputs"] == plan["circuit"]["inputs"],
        "plan_mismatch",
        "typed witness source input schema differs from selected plan",
    )?;
    let control = json(control)?;
    crate::control::validate_witness_artifacts(
        &control,
        binding,
        circuit,
        plan,
        plan["contractName"].as_str().unwrap_or_default(),
        plan["entrypoint"].as_str().unwrap_or_default(),
        circuit_name,
        crate::profile::NAME,
    )
    .map_err(|cause| {
        error(
            "plan_mismatch",
            format!("typed witness relation or input binding mismatch: {cause}"),
        )
    })
}
