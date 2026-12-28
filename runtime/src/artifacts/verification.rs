use super::*;

use super::payloads::validate_payloads;
fn reject_extra_files(root: &Path, bundle: &VerifiedBundle) -> Result<()> {
    let expected: BTreeSet<PathBuf> = bundle
        .files
        .keys()
        .map(|path| root.join(path))
        .chain(std::iter::once(root.join("manifest.json")))
        .collect();
    let mut allowed_dirs = BTreeSet::new();
    for path in &expected {
        let mut parent = path.parent();
        while let Some(path) = parent {
            if path == root {
                break;
            }
            allowed_dirs.insert(path.to_path_buf());
            parent = path.parent();
        }
    }
    let mut directories = vec![root.to_path_buf()];
    while let Some(directory) = directories.pop() {
        for entry in fs::read_dir(directory).map_err(io_error)? {
            let entry = entry.map_err(io_error)?;
            let kind = entry.file_type().map_err(io_error)?;
            let path = entry.path();
            require(
                !kind.is_symlink(),
                "unsafe_path",
                "bundle contains a symbolic link",
            )?;
            if kind.is_dir() {
                require(
                    allowed_dirs.contains(&path),
                    "unexpected_file",
                    "bundle contains an unlisted directory",
                )?;
                directories.push(path);
            } else {
                require(
                    kind.is_file() && expected.contains(&path),
                    "unexpected_file",
                    "bundle contains an unlisted file",
                )?;
            }
        }
    }
    Ok(())
}
/// Verify before use, then execute retained bytes. A trusted digest authenticates the manifest.
/// Without a trusted digest or signature, an attacker could replace the entire unsigned bundle.
pub fn verify(root: &Path, trusted_manifest_sha256: Option<&str>) -> Result<VerifiedBundle> {
    verify_directory(root, trusted_manifest_sha256, false)
}

/// Authenticate an omitted-key bundle and reconstruct the exact prover key in memory.
/// The host supplies the finalized contract state for the intended deployment.
pub fn verify_and_regenerate(
    root: &Path,
    trusted_manifest_sha256: &str,
    deployed: &ContractState<crate::Db>,
    parameters: &crate::proof::TrustedParameters,
) -> Result<VerifiedBundle> {
    let mut bundle = verify_directory(root, Some(trusted_manifest_sha256), true)?;
    let entry = bundle
        .manifest
        .entries
        .iter()
        .find(|entry| entry.role == Role::ProverKey && entry.size != 0)
        .ok_or_else(|| {
            error(
                "missing_role",
                "manifest needs the exact prover key commitment",
            )
        })?;
    let plan: crate::Plan = serde_json::from_slice(bundle.file(Role::Plan)?)
        .map_err(|_| error("invalid_plan", "cannot read the native plan"))?;
    require(
        bundle.installed_in(deployed, &EntryPointBuf(plan.entrypoint.into_bytes()))?,
        "regeneration_failed",
        "the deployed contract does not hold the verifier key of this bundle",
    )?;
    let keys = derive_keys(
        bundle.entry_name()?,
        bundle.file(Role::Circuit)?,
        parameters,
    )?;
    require(
        keys.prover.len() as u64 == entry.size && digest(&keys.prover) == entry.sha256,
        "digest_mismatch",
        "regenerated prover key differs from manifest",
    )?;
    bundle.files.insert(entry.path.clone(), keys.prover.clone());
    bundle.accept_keys(&keys)?;
    Ok(bundle)
}

fn verify_directory(
    root: &Path,
    trusted_manifest_sha256: Option<&str>,
    omit_prover_key: bool,
) -> Result<VerifiedBundle> {
    no_symlinks(root)?;
    let manifest_data = read(&root.join("manifest.json"), MAX_JSON_BYTES)?;
    let manifest = authenticate_manifest(&manifest_data, trusted_manifest_sha256)?;
    let bundle = retain_payloads(
        manifest,
        trusted_manifest_sha256,
        omit_prover_key,
        |_, entry| read(&root.join(&entry.path), entry.size),
    )?;
    reject_extra_files(root, &bundle)?;
    Ok(bundle)
}

/// Authenticate an ordered in-memory bundle. The reader runs only after the
/// manifest checks, with the exact expected byte count for each entry.
pub fn verify_memory(
    manifest_data: &[u8],
    trusted_manifest_sha256: &str,
    payload_count: usize,
    mut read_payload: impl FnMut(usize, usize) -> Option<Vec<u8>>,
) -> Result<VerifiedBundle> {
    require(
        manifest_data.len() as u64 <= MAX_JSON_BYTES,
        "limit_exceeded",
        "manifest exceeds its byte budget",
    )?;
    let manifest = authenticate_manifest(manifest_data, Some(trusted_manifest_sha256))?;
    require(
        payload_count == manifest.entries.len(),
        "unexpected_file",
        "payload count differs from manifest",
    )?;
    retain_payloads(
        manifest,
        Some(trusted_manifest_sha256),
        false,
        |index, entry| {
            read_payload(index, entry.size as usize)
                .ok_or_else(|| error("digest_mismatch", "missing or incorrectly sized payload"))
        },
    )
}

fn authenticate_manifest(
    manifest_data: &[u8],
    trusted_manifest_sha256: Option<&str>,
) -> Result<Manifest> {
    if let Some(expected) = trusted_manifest_sha256 {
        require(
            hex_length(expected, 64),
            "invalid_digest",
            "trusted manifest digest must be lowercase SHA-256",
        )?;
        require(
            digest(manifest_data) == expected,
            "manifest_digest_mismatch",
            "manifest differs from trusted external digest",
        )?;
    }
    let manifest: Manifest = serde_json::from_slice(manifest_data)
        .map_err(|_| error("invalid_manifest", "invalid bundle manifest"))?;
    validate_manifest(&manifest)?;
    require(
        manifest_bytes(&manifest)? == manifest_data,
        "noncanonical_manifest",
        "manifest must use canonical JSON bytes",
    )?;
    Ok(manifest)
}

fn retain_payloads(
    manifest: Manifest,
    trusted_manifest_sha256: Option<&str>,
    omit_prover_key: bool,
    mut read_payload: impl FnMut(usize, &Entry) -> Result<Vec<u8>>,
) -> Result<VerifiedBundle> {
    let mut payloads = Payloads::new();
    for (index, entry) in manifest.entries.iter().enumerate() {
        if entry.role == Role::ProverKey && omit_prover_key {
            continue;
        }
        let bytes = read_payload(index, entry)?;
        require(
            bytes.len() as u64 == entry.size && digest(&bytes) == entry.sha256,
            "digest_mismatch",
            "public artifact content or size differs from manifest",
        )?;
        payloads
            .entry(entry.role)
            .or_default()
            .push((entry.name.clone(), bytes));
    }
    validate_payloads(&payloads, omit_prover_key)?;
    let files = payloads
        .into_iter()
        .flat_map(|(role, values)| {
            values
                .into_iter()
                .map(move |(name, bytes)| (role.path(&name), bytes))
        })
        .collect();
    Ok(VerifiedBundle {
        manifest,
        files,
        authenticated_manifest_sha256: trusted_manifest_sha256.map(str::to_owned),
        circuit_verifier: OnceLock::new(),
    })
}
