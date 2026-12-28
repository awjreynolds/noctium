use super::*;

use super::payloads::validate_public_payloads;
/// Assemble only explicitly selected files. An existing destination is never overwritten.
/// The keys are made here from the selected circuit, so a recipe cannot select a key.
pub fn assemble(
    recipe: Recipe,
    parameters: &impl ParamsProverProvider,
    destination: &Path,
) -> Result<Assembled> {
    assemble_selected(recipe, parameters, destination, false)
}

/// Write the same manifest while leaving the committed prover-key file out of the bundle.
pub fn assemble_without_prover_key(
    recipe: Recipe,
    parameters: &impl ParamsProverProvider,
    destination: &Path,
) -> Result<Assembled> {
    assemble_selected(recipe, parameters, destination, true)
}

fn assemble_selected(
    recipe: Recipe,
    parameters: &impl ParamsProverProvider,
    destination: &Path,
    omit_prover_key: bool,
) -> Result<Assembled> {
    require(
        recipe.schema_version == SCHEMA_VERSION,
        "unsupported_version",
        "unsupported recipe version",
    )?;
    require(
        !recipe.files.is_empty() && recipe.files.len() <= MAX_ENTRIES,
        "limit_exceeded",
        "invalid selection count",
    )?;
    require(
        hex_length(&recipe.compiler_digest, 64),
        "invalid_provenance",
        "compiler digest must be a lowercase SHA-256 digest",
    )?;
    let mut payloads = read_selected_payloads(recipe.files)?;
    let (manifest, size) =
        manifest_for_selected_payloads(&mut payloads, recipe.compiler_digest, parameters)?;
    write_selected_bundle(destination, &payloads, &manifest, omit_prover_key)?;
    Ok(Assembled { manifest, size })
}

fn read_selected_payloads(selections: Vec<Selection>) -> Result<Payloads> {
    let mut payloads = Payloads::new();
    let mut names = BTreeSet::new();
    let mut total = 0u64;
    for selection in selections {
        validate_name(selection.role, &selection.name)?;
        require(
            !selection
                .input
                .file_name()
                .is_some_and(|name| private_name(&name.to_string_lossy())),
            "private_artifact",
            "private execution files cannot be selected under a public name",
        )?;
        let extension = selection.input.extension().and_then(|value| value.to_str());
        let expected_extension = match selection.role {
            Role::Source => "lean",
            Role::Circuit => "zkir",
            Role::ProverKey | Role::VerifierKey => {
                return Err(error(
                    "selected_key",
                    "a recipe cannot select a key: the assembler makes both keys from the circuit",
                ));
            }
            Role::Abi => "h",
            Role::RustBinding => "rs",
            _ => "json",
        };
        require(
            extension == Some(expected_extension),
            "invalid_role",
            "selected input extension differs from its public artifact role",
        )?;
        require(
            names.insert((selection.role, selection.name.clone())),
            "duplicate_path",
            "duplicate public selection",
        )?;
        let mut bytes = read(&selection.input, file_limit(selection.role))?;
        if selection.role == Role::Toolchain {
            bytes = normalize_toolchain(&bytes)?;
        }
        total = total
            .checked_add(bytes.len() as u64)
            .ok_or_else(|| error("limit_exceeded", "bundle total size overflow"))?;
        require(
            total <= MAX_TOTAL_BYTES,
            "limit_exceeded",
            "bundle exceeds total size limit",
        )?;
        payloads
            .entry(selection.role)
            .or_default()
            .push((selection.name, bytes));
    }
    for values in payloads.values_mut() {
        values.sort_by(|a, b| a.0.cmp(&b.0));
    }
    Ok(payloads)
}

fn manifest_for_selected_payloads(
    payloads: &mut Payloads,
    compiler_digest: String,
    parameters: &impl ParamsProverProvider,
) -> Result<(Manifest, KeySize)> {
    validate_public_payloads(payloads)?;
    let (circuit_name, circuit) = one(payloads, Role::Circuit)?;
    let CircuitKeys {
        prover,
        verifier,
        size,
        ..
    } = derive_keys(entry_of(circuit_name), circuit, parameters)?;
    for (role, name, bytes) in [
        (Role::ProverKey, "entrypoint.prover", prover),
        (Role::VerifierKey, "entrypoint.verifier", verifier),
    ] {
        payloads.insert(role, vec![(name.into(), bytes)]);
    }
    let entries = payloads
        .iter()
        .flat_map(|(role, values)| {
            values.iter().map(|(name, bytes)| Entry {
                role: *role,
                name: name.clone(),
                path: role.path(name),
                size: bytes.len() as u64,
                sha256: digest(bytes),
            })
        })
        .collect();
    let manifest = Manifest {
        schema_version: SCHEMA_VERSION,
        kind: "noctium-public-entrypoint-bundle".into(),
        profile: crate::profile::NAME.into(),
        ledger_revision: LEDGER_REVISION.into(),
        zkir_revision: ZKIR_REVISION.into(),
        compiler: Compiler {
            implementation: "Lean4".into(),
            toolchain: "leanprover/lean4:v4.35.0".into(),
            source_digest: compiler_digest,
        },
        stages: vec![
            "lean-compilation".into(),
            "native-key-generation".into(),
            "public-bundle-assembly".into(),
        ],
        entries,
    };
    validate_manifest(&manifest)?;
    Ok((manifest, size))
}

fn write_selected_bundle(
    destination: &Path,
    payloads: &Payloads,
    manifest: &Manifest,
    omit_prover_key: bool,
) -> Result<()> {
    no_symlinks(
        destination
            .parent()
            .ok_or_else(|| error("unsafe_path", "destination requires an existing parent"))?,
    )?;
    fs::create_dir(destination).map_err(|_| {
        error(
            "destination_exists",
            "destination must be a new directory under an existing parent",
        )
    })?;
    let write_result = (|| {
        for (role, values) in payloads {
            if *role == Role::ProverKey && omit_prover_key {
                continue;
            }
            for (name, bytes) in values {
                let path = destination.join(role.path(name));
                fs::create_dir_all(path.parent().unwrap()).map_err(io_error)?;
                fs::OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(path)
                    .map_err(io_error)?
                    .write_all(bytes)
                    .map_err(io_error)?;
            }
        }
        fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(destination.join("manifest.json"))
            .map_err(io_error)?
            .write_all(&manifest_bytes(manifest)?)
            .map_err(io_error)
    })();
    if write_result.is_err() {
        let _ = fs::remove_dir_all(destination);
    }
    write_result
}
