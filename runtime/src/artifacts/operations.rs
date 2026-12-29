use super::*;

/// A complete, immutable collection of authenticated entrypoint bundles for one source contract.
pub struct ContractBundleSet {
    contract_name: String,
    identity: String,
    operations: BTreeMap<String, VerifiedBundle>,
}

struct ValidatedOperations {
    contract_name: String,
    source_authority: Vec<SourceAuthority>,
    operation_names: Vec<String>,
    expected_operations: BTreeMap<String, EntrypointArtifacts>,
}

struct OperationValidationState<'a> {
    operation_names: Vec<String>,
    seen_operations: BTreeSet<String>,
    expected_operations: Option<BTreeMap<String, EntrypointArtifacts>>,
    contract_name: Option<String>,
    metadata_bytes: Option<&'a [u8]>,
    source_authority: Option<Vec<SourceAuthority>>,
    base_manifest: Option<&'a Manifest>,
    retained_bytes: u64,
}

struct BundleOperationSelection {
    metadata: Value,
    plan: Value,
    contract_name: String,
    operation_name: String,
}

fn validate_bundle_authority<'a>(
    bundle: &'a VerifiedBundle,
    state: &mut OperationValidationState<'a>,
) -> Result<()> {
    let manifest = bundle.manifest();
    let pin = bundle.authenticated_manifest_sha256().ok_or_else(|| {
        error(
            "missing_authority",
            "contract bundle sets require externally pinned manifests",
        )
    })?;
    require(
        hex_length(pin, 64) && pin.bytes().any(|byte| byte != b'0'),
        "invalid_provenance",
        "manifest authority must be a nonzero SHA-256 digest",
    )?;
    require(
        manifest
            .compiler
            .source_digest
            .bytes()
            .any(|byte| byte != b'0'),
        "invalid_provenance",
        "compiler source authority must be nonzero",
    )?;
    state.retained_bytes =
        manifest
            .entries
            .iter()
            .try_fold(state.retained_bytes, |total, entry| {
                total
                    .checked_add(bytes_not_fixed_by_the_circuit(entry))
                    .filter(|sum| *sum <= MAX_TOTAL_BYTES)
                    .ok_or_else(|| {
                        error(
                            "limit_exceeded",
                            "contract bundle set exceeds retained payload limit",
                        )
                    })
            })?;
    let source_entries: Vec<_> = manifest
        .entries
        .iter()
        .filter(|entry| entry.role == Role::Source)
        .map(|entry| SourceAuthority {
            name: entry.name.clone(),
            sha256: entry.sha256.clone(),
        })
        .collect();
    require(
        !source_entries.is_empty()
            && source_entries
                .iter()
                .all(|entry| entry.sha256.bytes().any(|byte| byte != b'0')),
        "missing_authority",
        "contract bundle needs nonzero source authority",
    )?;
    if let Some(first) = state.base_manifest {
        require(
            manifest.profile == first.profile
                && manifest.ledger_revision == first.ledger_revision
                && manifest.zkir_revision == first.zkir_revision,
            "profile_mismatch",
            "contract bundle profiles or source pins differ",
        )?;
        require(
            manifest.compiler == first.compiler
                && state.source_authority.as_deref() == Some(source_entries.as_slice()),
            "authority_mismatch",
            "compiler or source authority differs across contract bundles",
        )?;
    } else {
        state.source_authority = Some(source_entries);
        state.base_manifest = Some(manifest);
    }
    Ok(())
}

fn validate_bundle_operation<'a>(
    bundle: &'a VerifiedBundle,
    state: &mut OperationValidationState<'a>,
) -> Result<()> {
    let metadata_bytes = bundle.file(Role::Metadata)?;
    if let Some(first) = state.metadata_bytes {
        require(
            metadata_bytes == first,
            "plan_mismatch",
            "contract bundles use different compiler metadata",
        )?;
    } else {
        state.metadata_bytes = Some(metadata_bytes);
    }
    let selection = selected_bundle_operation(metadata_bytes, bundle.file(Role::Plan)?)?;
    record_selected_operation(&selection, state)?;
    validate_operation_association(bundle.manifest(), &selection, state)
}

fn selected_bundle_operation(
    metadata_bytes: &[u8],
    plan_bytes: &[u8],
) -> Result<BundleOperationSelection> {
    let metadata = json(metadata_bytes)?;
    let plan: Value = json(plan_bytes)?;
    let contract_name = plan["contractName"]
        .as_str()
        .ok_or_else(|| error("plan_mismatch", "selected plan lacks a contract name"))?;
    let operation_name = plan["entrypoint"]
        .as_str()
        .ok_or_else(|| error("plan_mismatch", "selected plan lacks an entrypoint name"))?;
    require(
        !contract_name.is_empty() && !operation_name.is_empty(),
        "plan_mismatch",
        "selected contract and operation names must be nonempty",
    )?;
    Ok(BundleOperationSelection {
        metadata,
        contract_name: contract_name.to_owned(),
        operation_name: operation_name.to_owned(),
        plan,
    })
}

fn record_selected_operation(
    selection: &BundleOperationSelection,
    state: &mut OperationValidationState<'_>,
) -> Result<()> {
    if let Some(first) = &state.contract_name {
        require(
            selection.contract_name == *first,
            "plan_mismatch",
            "contract bundles select different source contracts",
        )?;
    } else {
        state.contract_name = Some(selection.contract_name.clone());
    }
    require(
        state
            .seen_operations
            .insert(selection.operation_name.clone()),
        "duplicate_operation",
        "contract bundle set selects an operation more than once",
    )?;
    state.operation_names.push(selection.operation_name.clone());
    let contract = selected_contract_metadata(&selection.metadata, &selection.contract_name)?;
    require(
        selection.plan["state"] == contract["state"],
        "plan_mismatch",
        "selected plan state schema differs from compiler metadata",
    )?;
    require(
        selection.plan.get("constructor") == contract.get("constructor"),
        "plan_mismatch",
        "selected plan constructor differs from compiler metadata",
    )?;
    let declared_operations = entrypoint_artifacts(contract)?;
    if let Some(expected) = &state.expected_operations {
        require(
            &declared_operations == expected,
            "plan_mismatch",
            "contract bundles declare different operation maps",
        )?;
    } else {
        state.expected_operations = Some(declared_operations);
    }
    Ok(())
}

fn validate_operation_association(
    manifest: &Manifest,
    selection: &BundleOperationSelection,
    state: &OperationValidationState<'_>,
) -> Result<()> {
    let circuit_name = role_entry(manifest, Role::Circuit)?.name.as_str();
    let plan_name = role_entry(manifest, Role::Plan)?.name.as_str();
    let declared = state
        .expected_operations
        .as_ref()
        .and_then(|operations| operations.get(&selection.operation_name))
        .ok_or_else(|| error("unexpected_operation", "selected operation is not exported"))?;
    require(
        declared.native_circuit == circuit_name
            && declared.native_plan == plan_name
            && declared.circuit
                == selection.plan["circuit"]["name"]
                    .as_str()
                    .unwrap_or_default()
            && selection.plan["nativeCircuitFile"] == circuit_name,
        "plan_mismatch",
        "selected operation association differs from verified artifacts",
    )
}

impl ContractBundleSet {
    fn validate_operations<'a>(bundles: &[&'a VerifiedBundle]) -> Result<ValidatedOperations> {
        require(
            !bundles.is_empty() && bundles.len() <= MAX_ENTRIES,
            "limit_exceeded",
            "invalid contract bundle operation count",
        )?;
        let mut state = OperationValidationState {
            operation_names: Vec::with_capacity(bundles.len()),
            seen_operations: BTreeSet::new(),
            expected_operations: None,
            contract_name: None,
            metadata_bytes: None,
            source_authority: None,
            base_manifest: None,
            retained_bytes: 0,
        };
        for &bundle in bundles {
            validate_bundle_authority(bundle, &mut state)?;
            validate_bundle_operation(bundle, &mut state)?;
        }
        Ok(ValidatedOperations {
            contract_name: state.contract_name.expect("nonempty bundle set"),
            source_authority: state.source_authority.expect("nonempty bundle set"),
            operation_names: state.operation_names,
            expected_operations: state.expected_operations.expect("nonempty bundle set"),
        })
    }

    /// Authenticate a partial deployment without giving it a complete contract identity.
    /// The caller checks coverage of the installed operations against the live snapshot.
    pub(crate) fn authenticated_subset<'a>(
        bundles: &[&'a VerifiedBundle],
    ) -> Result<BTreeMap<String, &'a VerifiedBundle>> {
        let checked = Self::validate_operations(bundles)?;
        Ok(checked
            .operation_names
            .into_iter()
            .zip(bundles.iter().copied())
            .collect())
    }

    /// Join all exported entrypoints from one source contract without copying retained payloads.
    pub fn new(bundles: Vec<VerifiedBundle>) -> Result<Self> {
        let ValidatedOperations {
            contract_name,
            source_authority,
            operation_names,
            expected_operations,
        } = Self::validate_operations(&bundles.iter().collect::<Vec<_>>())?;
        let actual_operations: BTreeSet<_> = operation_names.iter().map(String::as_str).collect();
        let expected_names: BTreeSet<_> = expected_operations.keys().map(String::as_str).collect();
        require(
            actual_operations == expected_names,
            if actual_operations.is_subset(&expected_names) {
                "missing_operation"
            } else {
                "unexpected_operation"
            },
            "contract bundle set must contain every exported operation exactly once",
        )?;

        let operations: BTreeMap<_, _> = operation_names.into_iter().zip(bundles).collect();
        let first = operations.values().next().expect("nonempty bundle set");
        let identity = digest(&canonical(&ContractBundleSetIdentity {
            schema_version: 1,
            profile: &first.manifest.profile,
            ledger_revision: &first.manifest.ledger_revision,
            zkir_revision: &first.manifest.zkir_revision,
            compiler: &first.manifest.compiler,
            contract_name: &contract_name,
            source_authority: &source_authority,
            metadata_sha256: &role_entry(first.manifest(), Role::Metadata)?.sha256,
            operations: operations
                .iter()
                .map(|(name, bundle)| OperationIdentity {
                    name,
                    manifest_sha256: bundle
                        .authenticated_manifest_sha256()
                        .expect("pinned bundle checked above"),
                })
                .collect(),
        })?);

        Ok(Self {
            contract_name,
            identity,
            operations,
        })
    }

    pub fn contract_name(&self) -> &str {
        &self.contract_name
    }

    /// Stable SHA-256 identity over authority and ordered selected manifest pins.
    pub fn identity(&self) -> &str {
        &self.identity
    }

    pub fn operation(&self, name: &str) -> Option<&VerifiedBundle> {
        self.operations.get(name)
    }

    /// Check the keys of every operation. See [`VerifiedBundle::check_keys`].
    pub fn check_keys(&self, parameters: &impl ParamsProverProvider) -> Result<()> {
        for (_, bundle) in self.iter() {
            bundle.check_keys(parameters)?;
        }
        Ok(())
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&str, &VerifiedBundle)> {
        self.operations
            .iter()
            .map(|(name, bundle)| (name.as_str(), bundle))
    }

    pub fn is_empty(&self) -> bool {
        self.operations.is_empty()
    }

    pub fn len(&self) -> usize {
        self.operations.len()
    }
}
