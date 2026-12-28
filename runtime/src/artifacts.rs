//! Public, selected-entrypoint bundles. Hashes establish integrity, not authenticity.
use onchain_runtime::state::{ContractState, EntryPointBuf};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt, fs,
    io::{self, Read, Write},
    path::{Component, Path, PathBuf},
    sync::OnceLock,
};
use transient_crypto::proofs::ParamsProverProvider;

use crate::circuit_keys::{
    self, CircuitKeys, CircuitTooLarge, CircuitVerifier, KeyLayout, KeySize,
};

pub const SCHEMA_VERSION: u32 = 2;
pub const MAX_ENTRIES: usize = 64;
pub const MAX_FILE_BYTES: u64 = 256 * 1024 * 1024;
pub const MAX_TOTAL_BYTES: u64 = 1024 * 1024 * 1024;
pub const MAX_JSON_BYTES: u64 = 2 * 1024 * 1024;
const NATIVE_ABI_VERSION: &str = "#define NOCTIUM_NATIVE_ABI_VERSION 1u";
const LEDGER_REVISION: &str = "e95ea686c5c586be7607af360b24f8e296cf6114";
const ZKIR_REVISION: &str = crate::profile::REVISION;
const TOOL_REPOSITORY: &str = "https://github.com/midnightntwrk/midnight-zkir";
const TOOL_COMMAND: &str =
    "cargo +1.100.0 build --release --locked --package midnight-zkir --features binary";

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct BundleError {
    pub code: &'static str,
    pub message: String,
}
impl fmt::Display for BundleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}
impl std::error::Error for BundleError {}
impl BundleError {
    /// Whether the bundle is refused because of its size and not because it is wrong.
    pub fn is_limit(&self) -> bool {
        self.code == "limit_exceeded"
    }
}
pub type Result<T> = std::result::Result<T, BundleError>;
fn error(code: &'static str, message: impl Into<String>) -> BundleError {
    BundleError {
        code,
        message: message.into(),
    }
}
fn require(condition: bool, code: &'static str, message: &str) -> Result<()> {
    if condition {
        Ok(())
    } else {
        Err(error(code, message))
    }
}
fn io_error(_: io::Error) -> BundleError {
    error("io_error", "cannot access selected bundle file")
}

#[derive(Clone, Copy, Debug, Deserialize, Serialize, Eq, PartialEq, Ord, PartialOrd)]
#[serde(rename_all = "camelCase")]
pub enum Role {
    Source,
    Circuit,
    Plan,
    Metadata,
    Abi,
    Profile,
    ProverKey,
    VerifierKey,
    Toolchain,
    WitnessBinding,
    WitnessControl,
    RustBinding,
}
impl Role {
    fn path(self, name: &str) -> String {
        match self {
            Self::Source => format!("source/{name}"),
            Self::Circuit => "circuit/entrypoint.zkir".into(),
            Self::Plan => "plan/entrypoint.impact.json".into(),
            Self::Metadata => "schema/noctium.json".into(),
            Self::Abi => format!("schema/{name}"),
            Self::Profile => "profile/target.json".into(),
            Self::ProverKey => "keys/entrypoint.prover".into(),
            Self::VerifierKey => "keys/entrypoint.verifier".into(),
            Self::Toolchain => "provenance/native-zkir.json".into(),
            Self::WitnessBinding => "witness/entrypoint.binding.json".into(),
            Self::WitnessControl => "witness/entrypoint.control.json".into(),
            Self::RustBinding => format!("bindings/rust/{name}"),
        }
    }
}

fn file_limit(role: Role) -> u64 {
    match role {
        Role::WitnessBinding => 524_288,
        Role::WitnessControl => 1_048_576,
        Role::RustBinding => 1_048_576,
        Role::ProverKey => circuit_keys::max_prover_key_file_bytes(),
        _ => MAX_FILE_BYTES,
    }
}

fn bytes_not_fixed_by_the_circuit(entry: &Entry) -> u64 {
    if entry.role == Role::ProverKey {
        0
    } else {
        entry.size
    }
}

/// This recipe is local build input. Its paths never enter the public manifest.
#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Recipe {
    pub schema_version: u32,
    pub compiler_digest: String,
    pub files: Vec<Selection>,
}
#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Selection {
    pub role: Role,
    pub name: String,
    pub input: PathBuf,
}
#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Entry {
    pub role: Role,
    pub name: String,
    pub path: String,
    pub size: u64,
    pub sha256: String,
}
#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Manifest {
    pub schema_version: u32,
    pub kind: String,
    pub profile: String,
    pub ledger_revision: String,
    pub zkir_revision: String,
    pub compiler: Compiler,
    pub stages: Vec<String>,
    pub entries: Vec<Entry>,
}
#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Compiler {
    pub implementation: String,
    pub toolchain: String,
    pub source_digest: String,
}

/// Retains verified payload bytes so callers need not reopen mutable paths.
pub struct VerifiedBundle {
    manifest: Manifest,
    files: BTreeMap<String, Vec<u8>>,
    authenticated_manifest_sha256: Option<String>,
    circuit_verifier: OnceLock<CircuitVerifier>,
}
impl VerifiedBundle {
    /// Make the keys again from the bundled circuit and refuse the bundle if its own differ.
    ///
    /// A manifest digest shows which bytes were bundled, not that the keys belong to the
    /// circuit. No deployment and no key update is released before this check.
    pub fn check_keys(&self, parameters: &impl ParamsProverProvider) -> Result<CircuitVerifier> {
        match self.circuit_verifier() {
            Some(verifier) => Ok(verifier.clone()),
            None => Ok(self.derive_checked_keys(parameters)?.verifier_key),
        }
    }

    pub(crate) fn derive_checked_keys(
        &self,
        parameters: &impl ParamsProverProvider,
    ) -> Result<CircuitKeys> {
        let keys = derive_keys(self.entry_name()?, self.file(Role::Circuit)?, parameters)?;
        self.accept_keys(&keys)?;
        Ok(keys)
    }

    fn accept_keys(&self, keys: &CircuitKeys) -> Result<()> {
        keys.check(self.file(Role::ProverKey)?, self.file(Role::VerifierKey)?)
            .map_err(|reason| error("key_mismatch", reason.to_string()))?;
        let _ = self.circuit_verifier.set(keys.verifier_key.clone());
        Ok(())
    }

    /// The verifier key that [`Self::check_keys`] made and compared.
    pub(crate) fn circuit_verifier(&self) -> Option<&CircuitVerifier> {
        self.circuit_verifier.get()
    }

    pub(crate) fn installed_in(
        &self,
        state: &ContractState<crate::Db>,
        entry: &EntryPointBuf,
    ) -> Result<bool> {
        Ok(circuit_keys::installs(
            state,
            entry,
            self.file(Role::VerifierKey)?,
        ))
    }

    /// External authority supplied to `verify`. Integrity-only verification returns `None`.
    pub fn authenticated_manifest_sha256(&self) -> Option<&str> {
        self.authenticated_manifest_sha256.as_deref()
    }
    pub fn manifest(&self) -> &Manifest {
        &self.manifest
    }
    /// K and the prover key size that the bundled circuit fixes.
    pub fn key_size(&self) -> Result<KeySize> {
        let circuit = load_circuit(self.file(Role::Circuit)?)?;
        let layout = KeyLayout::of(self.entry_name()?, &circuit).map_err(key_error)?;
        Ok(layout.size)
    }
    pub(crate) fn entry_name(&self) -> Result<&str> {
        Ok(entry_of(&role_entry(&self.manifest, Role::Circuit)?.name))
    }
    pub fn file(&self, role: Role) -> Result<&[u8]> {
        require(
            role != Role::Source,
            "invalid_role",
            "select source files by name",
        )?;
        let entry = self
            .manifest
            .entries
            .iter()
            .find(|entry| entry.role == role)
            .ok_or_else(|| error("missing_role", "bundle role is absent"))?;
        self.files
            .get(&entry.path)
            .map(Vec::as_slice)
            .ok_or_else(|| error("missing_role", "verified payload is absent"))
    }
    pub(crate) fn exported_operations(&self) -> Result<impl Iterator<Item = String>> {
        let plan: Value = json(self.file(Role::Plan)?)?;
        let metadata: Value = json(self.file(Role::Metadata)?)?;
        let name = plan["contractName"]
            .as_str()
            .ok_or_else(|| error("plan_mismatch", "selected plan lacks a contract name"))?;
        let contract = selected_contract_metadata(&metadata, name)?;
        Ok(entrypoint_artifacts(contract)?.into_keys())
    }

    pub fn source(&self, name: &str) -> Result<&[u8]> {
        let entry = self
            .manifest
            .entries
            .iter()
            .find(|entry| entry.role == Role::Source && entry.name == name)
            .ok_or_else(|| error("missing_role", "selected source is absent"))?;
        self.files
            .get(&entry.path)
            .map(Vec::as_slice)
            .ok_or_else(|| error("missing_role", "verified source is absent"))
    }
}

#[derive(Clone, Debug, Serialize, Eq, PartialEq)]
struct SourceAuthority {
    name: String,
    sha256: String,
}

#[derive(Debug, Eq, PartialEq)]
struct EntrypointArtifacts {
    circuit: String,
    native_circuit: String,
    native_plan: String,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct OperationIdentity<'a> {
    name: &'a str,
    manifest_sha256: &'a str,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct ContractBundleSetIdentity<'a> {
    schema_version: u32,
    profile: &'a str,
    ledger_revision: &'a str,
    zkir_revision: &'a str,
    compiler: &'a Compiler,
    contract_name: &'a str,
    source_authority: &'a [SourceAuthority],
    metadata_sha256: &'a str,
    operations: Vec<OperationIdentity<'a>>,
}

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

impl ContractBundleSet {
    fn validate_operations(bundles: &[&VerifiedBundle]) -> Result<ValidatedOperations> {
        require(
            !bundles.is_empty() && bundles.len() <= MAX_ENTRIES,
            "limit_exceeded",
            "invalid contract bundle operation count",
        )?;

        let mut operation_names = Vec::with_capacity(bundles.len());
        let mut seen_operations = BTreeSet::new();
        let mut expected_operations: Option<BTreeMap<String, EntrypointArtifacts>> = None;
        let mut contract_name: Option<String> = None;
        let mut metadata_bytes: Option<&[u8]> = None;
        let mut source_authority: Option<Vec<SourceAuthority>> = None;
        let mut base_manifest: Option<&Manifest> = None;
        let mut retained_bytes = 0u64;

        for &bundle in bundles {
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
            retained_bytes = manifest
                .entries
                .iter()
                .try_fold(retained_bytes, |total, entry| {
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

            if let Some(first) = base_manifest {
                require(
                    manifest.profile == first.profile
                        && manifest.ledger_revision == first.ledger_revision
                        && manifest.zkir_revision == first.zkir_revision,
                    "profile_mismatch",
                    "contract bundle profiles or source pins differ",
                )?;
                require(
                    manifest.compiler == first.compiler
                        && source_authority.as_deref() == Some(source_entries.as_slice()),
                    "authority_mismatch",
                    "compiler or source authority differs across contract bundles",
                )?;
            } else {
                source_authority = Some(source_entries);
                base_manifest = Some(manifest);
            }

            let metadata = bundle.file(Role::Metadata)?;
            if let Some(first) = metadata_bytes {
                require(
                    metadata == first,
                    "plan_mismatch",
                    "contract bundles use different compiler metadata",
                )?;
            } else {
                metadata_bytes = Some(metadata);
            }
            let metadata_value = json(metadata)?;
            let plan: Value = json(bundle.file(Role::Plan)?)?;
            let selected_contract = plan["contractName"]
                .as_str()
                .ok_or_else(|| error("plan_mismatch", "selected plan lacks a contract name"))?;
            let operation_name = plan["entrypoint"]
                .as_str()
                .ok_or_else(|| error("plan_mismatch", "selected plan lacks an entrypoint name"))?;
            require(
                !selected_contract.is_empty() && !operation_name.is_empty(),
                "plan_mismatch",
                "selected contract and operation names must be nonempty",
            )?;
            if let Some(first) = &contract_name {
                require(
                    selected_contract == first,
                    "plan_mismatch",
                    "contract bundles select different source contracts",
                )?;
            } else {
                contract_name = Some(selected_contract.to_owned());
            }
            require(
                seen_operations.insert(operation_name.to_owned()),
                "duplicate_operation",
                "contract bundle set selects an operation more than once",
            )?;
            operation_names.push(operation_name.to_owned());

            let selected_contract_metadata =
                selected_contract_metadata(&metadata_value, selected_contract)?;
            require(
                plan["state"] == selected_contract_metadata["state"],
                "plan_mismatch",
                "selected plan state schema differs from compiler metadata",
            )?;
            require(
                plan.get("constructor") == selected_contract_metadata.get("constructor"),
                "plan_mismatch",
                "selected plan constructor differs from compiler metadata",
            )?;
            let declared_operations = entrypoint_artifacts(selected_contract_metadata)?;
            if let Some(expected) = &expected_operations {
                require(
                    &declared_operations == expected,
                    "plan_mismatch",
                    "contract bundles declare different operation maps",
                )?;
            } else {
                expected_operations = Some(declared_operations);
            }

            let circuit_name = role_entry(manifest, Role::Circuit)?.name.as_str();
            let plan_name = role_entry(manifest, Role::Plan)?.name.as_str();
            let declared = expected_operations
                .as_ref()
                .and_then(|operations| operations.get(operation_name))
                .ok_or_else(|| {
                    error("unexpected_operation", "selected operation is not exported")
                })?;
            require(
                declared.native_circuit == circuit_name
                    && declared.native_plan == plan_name
                    && declared.circuit == plan["circuit"]["name"].as_str().unwrap_or_default()
                    && plan["nativeCircuitFile"] == circuit_name,
                "plan_mismatch",
                "selected operation association differs from verified artifacts",
            )?;
        }

        Ok(ValidatedOperations {
            contract_name: contract_name.expect("nonempty bundle set"),
            source_authority: source_authority.expect("nonempty bundle set"),
            operation_names,
            expected_operations: expected_operations.expect("nonempty bundle set"),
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

fn role_entry(manifest: &Manifest, role: Role) -> Result<&Entry> {
    let mut entries = manifest.entries.iter().filter(|entry| entry.role == role);
    let entry = entries.next().ok_or_else(|| {
        error(
            "missing_role",
            "bundle is missing a required public artifact role",
        )
    })?;
    require(
        entries.next().is_none(),
        "duplicate_role",
        "public artifact role must occur exactly once",
    )?;
    Ok(entry)
}

fn selected_contract_metadata<'a>(metadata: &'a Value, name: &str) -> Result<&'a Value> {
    let contracts = metadata["contracts"]
        .as_array()
        .ok_or_else(|| error("plan_mismatch", "compiler metadata lacks contracts"))?;
    let mut matches = contracts.iter().filter(|contract| contract["name"] == name);
    let selected = matches
        .next()
        .ok_or_else(|| error("plan_mismatch", "selected source contract is absent"))?;
    require(
        matches.next().is_none(),
        "plan_mismatch",
        "selected source contract is ambiguous",
    )?;
    Ok(selected)
}

fn entrypoint_artifacts(contract: &Value) -> Result<BTreeMap<String, EntrypointArtifacts>> {
    let entries = contract["entrypoints"]
        .as_array()
        .ok_or_else(|| error("plan_mismatch", "compiler metadata lacks entrypoints"))?;
    require(
        !entries.is_empty() && entries.len() <= MAX_ENTRIES,
        "limit_exceeded",
        "invalid exported operation count",
    )?;
    let mut operations = BTreeMap::new();
    for entry in entries {
        let operation = entry["name"]
            .as_str()
            .filter(|name| !name.is_empty() && name.len() <= 4096)
            .ok_or_else(|| error("plan_mismatch", "invalid exported operation name"))?;
        let artifacts = EntrypointArtifacts {
            circuit: entry["circuit"]
                .as_str()
                .filter(|value| !value.is_empty())
                .ok_or_else(|| error("plan_mismatch", "entrypoint lacks a circuit name"))?
                .to_owned(),
            native_circuit: entry["nativeCircuitFile"]
                .as_str()
                .filter(|value| !value.is_empty())
                .ok_or_else(|| error("plan_mismatch", "entrypoint lacks a circuit file"))?
                .to_owned(),
            native_plan: entry["nativePlanFile"]
                .as_str()
                .filter(|value| !value.is_empty())
                .ok_or_else(|| error("plan_mismatch", "entrypoint lacks a plan file"))?
                .to_owned(),
        };
        require(
            operations.insert(operation.to_owned(), artifacts).is_none(),
            "duplicate_operation",
            "compiler metadata exports an operation more than once",
        )?;
    }
    Ok(operations)
}

fn hex_length(value: &str, length: usize) -> bool {
    value.len() == length
        && value
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}
fn safe_relative(name: &str) -> Result<()> {
    require(
        name.is_ascii(),
        "unsupported_name",
        "schema 1 logical artifact names must use ASCII",
    )?;
    require(
        !name.is_empty()
            && name.len() <= 240
            && !name.contains('\\')
            && !name.contains(':')
            && !name.contains('\0')
            && !name
                .split('/')
                .any(|p| p.is_empty() || p == "." || p == "..")
            && Path::new(name)
                .components()
                .all(|p| matches!(p, Component::Normal(_))),
        "unsafe_path",
        "bundle paths must be canonical relative paths",
    )
}
fn private_name(name: &str) -> bool {
    let name = name.rsplit('/').next().unwrap_or(name).to_ascii_lowercase();
    [
        "runtime-config",
        "runtime_config",
        "preimage",
        "private-state",
        "private_state",
    ]
    .iter()
    .any(|part| name.contains(part))
        || name == "witness.json"
        || name.ends_with("-witness.json")
        || name.ends_with("_witness.json")
}
fn validate_name(role: Role, name: &str) -> Result<()> {
    safe_relative(name)?;
    require(
        !private_name(name),
        "private_artifact",
        "private execution material is forbidden in a public bundle",
    )?;
    let expected = match role {
        Role::Source => name.ends_with(".lean"),
        Role::Circuit => !name.contains('/') && name.ends_with(".zkir"),
        Role::Plan => !name.contains('/') && name.ends_with(".impact.json"),
        Role::Metadata => name == "noctium.json",
        Role::Abi => name == "noctium_native.h",
        Role::Profile => name == "target.json",
        Role::ProverKey => name == "entrypoint.prover",
        Role::VerifierKey => name == "entrypoint.verifier",
        Role::Toolchain => name == "native-zkir.json",
        Role::WitnessBinding => !name.contains('/') && name.ends_with(".witness.json"),
        Role::WitnessControl => !name.contains('/') && name.ends_with(".witness.control.json"),
        Role::RustBinding => !name.contains('/') && name.ends_with(".rs"),
    };
    require(
        expected,
        "invalid_role",
        "file name does not match its public artifact role",
    )
}
fn no_symlinks(path: &Path) -> Result<()> {
    let mut current = PathBuf::new();
    for component in path.components() {
        require(
            !matches!(component, Component::ParentDir),
            "unsafe_path",
            "parent traversal is forbidden",
        )?;
        current.push(component.as_os_str());
        let metadata = fs::symlink_metadata(&current).map_err(io_error)?;
        require(
            !metadata.file_type().is_symlink(),
            "unsafe_path",
            "symbolic links are forbidden",
        )?;
    }
    Ok(())
}
fn read(path: &Path, limit: u64) -> Result<Vec<u8>> {
    no_symlinks(path)?;
    let metadata = fs::metadata(path).map_err(io_error)?;
    require(
        metadata.is_file(),
        "invalid_file",
        "artifact must be a regular file",
    )?;
    require(
        metadata.len() <= limit,
        "limit_exceeded",
        "artifact exceeds its size limit",
    )?;
    let mut bytes = Vec::new();
    fs::File::open(path)
        .map_err(io_error)?
        .take(limit + 1)
        .read_to_end(&mut bytes)
        .map_err(io_error)?;
    require(
        bytes.len() as u64 <= limit,
        "limit_exceeded",
        "artifact exceeds its size limit",
    )?;
    Ok(bytes)
}
pub fn read_recipe(path: &Path) -> Result<Recipe> {
    let bytes = read(path, MAX_JSON_BYTES)?;
    serde_json::from_slice(&bytes).map_err(|_| error("invalid_recipe", "invalid bundle recipe"))
}
fn json(bytes: &[u8]) -> Result<Value> {
    require(
        bytes.len() as u64 <= MAX_JSON_BYTES,
        "limit_exceeded",
        "JSON artifact exceeds its size limit",
    )?;
    serde_json::from_slice(bytes).map_err(|_| error("invalid_json", "invalid public JSON artifact"))
}
fn only_fields(value: &Value, allowed: &[&str]) -> Result<()> {
    let object = value
        .as_object()
        .ok_or_else(|| error("invalid_json", "public artifact must be an object"))?;
    require(
        object.keys().all(|key| allowed.contains(&key.as_str())),
        "unsupported_schema",
        "public artifact contains an unknown top-level field",
    )
}
fn canonical(value: &impl Serialize) -> Result<Vec<u8>> {
    let value = serde_json::to_value(value)
        .map_err(|_| error("invalid_json", "cannot serialize public artifact"))?;
    // serde_json maps are ordered without preserve_order. Pin canonical byte format.
    let mut bytes = serde_json::to_vec(&value)
        .map_err(|_| error("invalid_json", "cannot serialize public artifact"))?;
    bytes.push(b'\n');
    Ok(bytes)
}
pub fn manifest_bytes(manifest: &Manifest) -> Result<Vec<u8>> {
    canonical(manifest)
}
pub fn digest(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

fn normalize_toolchain(bytes: &[u8]) -> Result<Vec<u8>> {
    let input = json(bytes)?;
    let object = input
        .as_object()
        .ok_or_else(|| error("invalid_provenance", "native provenance must be an object"))?;
    let allowed = [
        "repository",
        "revision",
        "rust",
        "host",
        "version",
        "binary",
        "binarySha256",
        "cargoLockSha256",
        "command",
        "requestedVersion",
        "releaseLabel",
        "expectedCliVersion",
    ];
    require(
        object.keys().all(|key| allowed.contains(&key.as_str())),
        "invalid_provenance",
        "unknown native provenance field",
    )?;
    require(
        input["repository"] == TOOL_REPOSITORY
            && input["revision"] == ZKIR_REVISION
            && input["rust"] == "1.100.0"
            && input["version"] == crate::profile::CLI_BANNER,
        "profile_mismatch",
        "native tool identity does not match the supported profile",
    )?;
    for field in ["requestedVersion", "releaseLabel", "expectedCliVersion"] {
        let expected = if field == "expectedCliVersion" {
            crate::profile::CRATE_VERSION
        } else {
            crate::profile::RELEASE
        };
        require(
            input.get(field).is_some_and(|v| v == expected),
            "profile_mismatch",
            "native tool release identity differs from profile",
        )?;
    }
    let mut normalized = BTreeMap::new();
    for field in [
        "repository",
        "revision",
        "rust",
        "host",
        "version",
        "binarySha256",
        "cargoLockSha256",
        "command",
    ] {
        let text = input[field].as_str().ok_or_else(|| {
            error(
                "invalid_provenance",
                "native provenance field must be a string",
            )
        })?;
        if field.ends_with("Sha256") {
            require(
                hex_length(text, 64),
                "invalid_provenance",
                "native provenance digest must be lowercase SHA-256",
            )?;
        } else if field == "host" {
            require(
                !text.is_empty()
                    && text.len() <= 80
                    && text
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_'),
                "invalid_provenance",
                "invalid native host identity",
            )?;
        } else if field == "command" {
            require(
                text == TOOL_COMMAND,
                "invalid_provenance",
                "unsupported native build command",
            )?;
        }
        normalized.insert(field.to_owned(), text.to_owned());
    }
    {
        normalized.insert("requestedVersion".into(), crate::profile::RELEASE.into());
        normalized.insert("releaseLabel".into(), crate::profile::RELEASE.into());
        normalized.insert(
            "expectedCliVersion".into(),
            crate::profile::CRATE_VERSION.into(),
        );
    }
    canonical(&normalized)
}
fn validate_profile(value: &Value) -> Result<()> {
    let expected = crate::profile::target_json();
    require(
        value == &expected,
        "profile_mismatch",
        "target profile does not match the linked native consumer",
    )
}

type Payloads = BTreeMap<Role, Vec<(String, Vec<u8>)>>;
fn one(payloads: &Payloads, role: Role) -> Result<(&str, &[u8])> {
    let values = payloads.get(&role).ok_or_else(|| {
        error(
            "missing_role",
            "bundle is missing a required public artifact role",
        )
    })?;
    require(
        values.len() == 1,
        "duplicate_role",
        "public artifact role must occur exactly once",
    )?;
    Ok((&values[0].0, &values[0].1))
}

const NATIVE_PLAN_FIELDS: &[&str] = &[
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

fn validate_plan_profile(plan: &Value) -> Result<()> {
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

fn validate_compiler_inventory(metadata: &Value, plan: &Value, payloads: &Payloads) -> Result<()> {
    let files = metadata["artifacts"].as_array().ok_or_else(|| {
        error(
            "unsupported_schema",
            "compiler metadata lacks artifact inventory",
        )
    })?;
    let mut roles = BTreeMap::new();
    let mut rust_binding_hashes = BTreeMap::new();
    for row in files {
        let file = row["file"]
            .as_str()
            .ok_or_else(|| error("unsupported_schema", "artifact inventory lacks file name"))?;
        let role = row["role"].as_str().unwrap_or_default();
        if role == "typescriptBinding" {
            only_fields(row, &["file", "role", "sha256", "abiVersion"])?;
            require(
                row["abiVersion"] == 1
                    && hex_length(row["sha256"].as_str().unwrap_or_default(), 64),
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
        )?;
    }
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

fn same_prior_cells(contract: &Value, plan: &Value) -> Result<()> {
    require(
        contract.get("priorState") == plan.get("priorState"),
        "plan_mismatch",
        "the prior cells of the plan differ from compiler metadata",
    )
}

fn validate_payloads(payloads: &Payloads, omit_prover_key: bool) -> Result<()> {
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

fn validate_public_payloads(payloads: &Payloads) -> Result<()> {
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
    let circuit = json(circuit_bytes)?;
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
    let (plan_name, plan_bytes) = one(payloads, Role::Plan)?;
    let plan = json(plan_bytes)?;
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
    crate::call_inputs::validate_call_inputs_json(&plan, &circuit).map_err(|_| {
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
    let profile = json(one(payloads, Role::Profile)?.1)?;
    validate_profile(&profile)?;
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
            && metadata["targetProfile"] == profile,
        "profile_mismatch",
        "compiler metadata does not match the target profile",
    )?;
    validate_compiler_inventory(&metadata, &plan, payloads)?;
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
    same_prior_cells(matched[0], &plan)?;
    let entries = matched[0]["entrypoints"]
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
    crate::CompilerRecord::from_entrypoint(&metadata, matched[0])
        .and_then(|record| record.verify(plan_bytes, circuit_bytes))
        .map_err(|reason| error("plan_mismatch", reason.to_string()))?;
    let circuits = metadata["circuits"]
        .as_array()
        .ok_or_else(|| error("plan_mismatch", "metadata lacks circuit schemas"))?;
    if !selects_role(&metadata, "standalone") {
        require(
            circuits.is_empty() && plan["circuit"].get("file").is_none(),
            "plan_mismatch",
            "plan names a circuit schema that the compiler metadata lacks",
        )?;
    } else {
        require(
            circuits
                .iter()
                .filter(|value| **value == plan["circuit"])
                .count()
                == 1,
            "plan_mismatch",
            "plan circuit schema differs from compiler metadata",
        )?;
    }
    validate_witness_payloads(payloads, &metadata, &plan, &circuit, circuit_name)?;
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
        abi_bytes == include_bytes!("../include/noctium_native.h"),
        "invalid_abi",
        "native ABI header differs from this runtime",
    )?;
    let toolchain = one(payloads, Role::Toolchain)?.1;
    require(
        normalize_toolchain(toolchain)? == toolchain,
        "invalid_provenance",
        "native provenance must use normalized canonical encoding",
    )?;
    Ok(())
}

fn validate_witness_payloads(
    payloads: &Payloads,
    metadata: &Value,
    plan: &Value,
    circuit: &Value,
    circuit_name: &str,
) -> Result<()> {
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
    let binding_present = payloads.contains_key(&Role::WitnessBinding);
    let control_present = payloads.contains_key(&Role::WitnessControl);
    let rust_binding_present = payloads.contains_key(&Role::RustBinding);
    if selected.is_empty() {
        return require(
            !binding_present && !control_present && !rust_binding_present,
            "plan_mismatch",
            "unreferenced typed witness or Rust binding artifacts",
        );
    }
    let (binding_name, binding) = one(payloads, Role::WitnessBinding)?;
    let (control_name, control) = one(payloads, Role::WitnessControl)?;
    require(
        binding.len() as u64 <= file_limit(Role::WitnessBinding)
            && control.len() as u64 <= file_limit(Role::WitnessControl),
        "limit_exceeded",
        "typed witness artifact exceeds its byte limit",
    )?;
    require(
        selected[0]["bindingFile"] == binding_name
            && selected[0]["controlFile"] == control_name
            && selected[0]["circuit"] == plan["circuit"]["name"],
        "plan_mismatch",
        "typed witness selection differs from compiler metadata",
    )?;
    if rust_binding_present {
        let expected = control_name
            .strip_suffix(".witness.control.json")
            .map(|prefix| format!("{prefix}.rs"))
            .ok_or_else(|| error("plan_mismatch", "selected control has no Rust module name"))?;
        let (rust_name, rust_bytes) = one(payloads, Role::RustBinding)?;
        require(
            rust_name == expected && rust_bytes.len() as u64 <= file_limit(Role::RustBinding),
            "plan_mismatch",
            "Rust module does not match the selected witness control",
        )?;
    }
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

#[cfg(test)]
mod witness_source_tests {
    use crate::refusal::refused;
    // These recorded relations target the immutable 3.2.1 fixture profile.
    #[test]
    fn ledger_read_bindings_match_the_selected_plan_and_native_input_order() {
        use serde_json::{Value as Json, json};
        let control: Json = serde_json::from_str(include_str!(
            "../tests/fixtures/private-authoring/321/NoctiumExamples.PrivateStateCounter.advance.witness.control.json"
        )).unwrap();
        let binding: Json = serde_json::from_str(control["binding"].as_str().unwrap()).unwrap();
        let relation: Json = serde_json::from_str(include_str!(
            "../tests/fixtures/private-authoring/321/NoctiumExamples.PrivateStateCounter.advance.zkir"
        )).unwrap();
        let plan: Json = serde_json::from_str(include_str!(
            "../tests/fixtures/private-authoring/321/NoctiumExamples.PrivateStateCounter.advance.impact.json"
        )).unwrap();
        let validate = |binding: Json, relation: &Json, plan: &Json| {
            let bytes = serde_json::to_vec(&binding).unwrap();
            let mut control = control.clone();
            control["binding"] = json!(String::from_utf8(bytes.clone()).unwrap());
            crate::control::validate_witness_artifacts(
                &control,
                &bytes,
                relation,
                plan,
                "NoctiumExamples.PrivateStateCounter",
                "advance",
                "NoctiumExamples.PrivateStateCounter.advance.zkir",
                crate::profile::NAME,
            )
        };
        validate(binding.clone(), &relation, &plan).unwrap();
        let mut missing = binding.clone();
        missing.as_object_mut().unwrap().remove("ledgerInputs");
        refused(
            validate(missing, &relation, &plan),
            "unknown native relation input",
        );
        let mut widened = binding.clone();
        widened["ledgerInputs"][0]["type"] = json!("Native");
        refused(
            validate(widened, &relation, &plan),
            "selected Impact plan ledger input mismatch",
        );
        let mut wrong_read = plan.clone();
        wrong_read["reads"][1]["name"] = json!("other");
        refused(
            validate(binding.clone(), &relation, &wrong_read),
            "selected Impact plan ledger input mismatch",
        );
        let mut wrong_prologue = plan.clone();
        wrong_prologue["reads"][0]["type"] = json!("Native");
        refused(
            validate(binding.clone(), &relation, &wrong_prologue),
            "Impact plan public input prologue mismatch",
        );
        let mut wrong_schema = plan.clone();
        wrong_schema["reads"][0]["schema"] = json!({});
        refused(
            validate(binding.clone(), &relation, &wrong_schema),
            "Impact plan public input prologue mismatch",
        );
        let mut empty_components = plan.clone();
        empty_components["reads"][1]["components"] = json!([]);
        validate(binding.clone(), &relation, &empty_components).unwrap();
        let mut reordered = relation.clone();
        let instructions = reordered["instructions"].as_array_mut().unwrap();
        let positions: Vec<_> = instructions
            .iter()
            .enumerate()
            .filter_map(|(index, value)| {
                matches!(value["op"].as_str(), Some("public_input" | "private_input"))
                    .then_some(index)
            })
            .collect();
        instructions.swap(positions[0], *positions.last().unwrap());
        let mut changed_binding = binding.clone();
        changed_binding["nativeRelation"] = reordered.clone();
        refused(
            validate(changed_binding, &reordered, &plan),
            "native relation input order differs from witness binding",
        );
    }

    // Both recorded binding sets were compiled for the 3.2 profiles.
    #[test]
    fn actual_lean_generated_witness_bindings_match_call_relations() {
        type Fixture<'a> = (&'a [u8], &'a [u8], &'a [u8], &'a [u8], &'a str);
        let fixtures: [Fixture<'_>; 2] = [
            (
                include_bytes!(
                    "../tests/fixtures/witness/321/TypedWitness.ScalarWitness.claim.witness.control.json"
                ),
                include_bytes!(
                    "../tests/fixtures/witness/321/TypedWitness.ScalarWitness.claim.witness.json"
                ),
                include_bytes!(
                    "../tests/fixtures/witness/321/TypedWitness.ScalarWitness.claim.zkir"
                ),
                include_bytes!(
                    "../tests/fixtures/witness/321/TypedWitness.ScalarWitness.claim.impact.json"
                ),
                "Scalar",
            ),
            (
                include_bytes!(
                    "../tests/fixtures/witness/321/TypedWitness.PairWitness.claim.witness.control.json"
                ),
                include_bytes!(
                    "../tests/fixtures/witness/321/TypedWitness.PairWitness.claim.witness.json"
                ),
                include_bytes!("../tests/fixtures/witness/321/TypedWitness.PairWitness.claim.zkir"),
                include_bytes!(
                    "../tests/fixtures/witness/321/TypedWitness.PairWitness.claim.impact.json"
                ),
                "Pair",
            ),
        ];
        for (control, binding, relation, impact_plan, kind) in fixtures {
            let control = serde_json::from_slice(control).unwrap();
            let relation = serde_json::from_slice(relation).unwrap();
            let impact_plan = serde_json::from_slice(impact_plan).unwrap();
            let contract = format!("TypedWitness.{kind}Witness");
            let file = format!("{contract}.claim.zkir");
            crate::control::validate_witness_artifacts(
                &control,
                binding,
                &relation,
                &impact_plan,
                &contract,
                "claim",
                &file,
                crate::profile::NAME,
            )
            .unwrap();
        }
    }
}

fn validate_manifest(manifest: &Manifest) -> Result<()> {
    require(
        manifest.schema_version == SCHEMA_VERSION
            && manifest.kind == "noctium-public-entrypoint-bundle",
        "unsupported_version",
        "unsupported bundle schema or kind",
    )?;
    require(
        manifest.profile == crate::profile::NAME
            && manifest.ledger_revision == LEDGER_REVISION
            && manifest.zkir_revision == ZKIR_REVISION,
        "profile_mismatch",
        "bundle profile or source pins differ",
    )?;
    require(
        manifest.compiler.implementation == "Lean4"
            && manifest.compiler.toolchain == "leanprover/lean4:v4.35.0"
            && hex_length(&manifest.compiler.source_digest, 64),
        "invalid_provenance",
        "unsupported compiler provenance",
    )?;
    require(
        manifest.stages
            == [
                "lean-compilation",
                "native-key-generation",
                "public-bundle-assembly",
            ],
        "unsupported_version",
        "unsupported artifact stage sequence",
    )?;
    require(
        !manifest.entries.is_empty() && manifest.entries.len() <= MAX_ENTRIES,
        "limit_exceeded",
        "invalid bundle entry count",
    )?;
    let mut paths: BTreeSet<String> = BTreeSet::new();
    let mut directory_spellings: BTreeMap<String, String> = BTreeMap::new();
    let mut keys = BTreeSet::new();
    let mut previous: Option<(&Role, &str)> = None;
    let mut total = 0u64;
    for entry in &manifest.entries {
        validate_name(entry.role, &entry.name)?;
        require(
            entry.path == entry.role.path(&entry.name),
            "unsafe_path",
            "artifact path does not match its fixed public role",
        )?;
        let mut prefix = String::new();
        let components: Vec<_> = entry.path.split('/').collect();
        for component in &components[..components.len() - 1] {
            if !prefix.is_empty() {
                prefix.push('/');
            }
            prefix.push_str(component);
            let folded = prefix.to_lowercase();
            if let Some(existing) = directory_spellings.get(&folded) {
                require(
                    existing == &prefix,
                    "duplicate_path",
                    "shared directory prefixes must use identical casing",
                )?;
            } else {
                directory_spellings.insert(folded, prefix.clone());
            }
        }
        let folded_path = entry.path.to_lowercase();
        require(
            paths.iter().all(|old| {
                !folded_path.starts_with(&format!("{old}/"))
                    && !old.starts_with(&format!("{folded_path}/"))
            }),
            "duplicate_path",
            "public file paths conflict with directories",
        )?;
        require(
            paths.insert(folded_path) && keys.insert((entry.role, &entry.name)),
            "duplicate_path",
            "duplicate public artifact path or name",
        )?;
        if let Some(old) = previous {
            require(
                old < (&entry.role, &entry.name),
                "noncanonical_manifest",
                "manifest entries must be ordered by role then name",
            )?;
        }
        previous = Some((&entry.role, &entry.name));
        require(
            entry.size <= file_limit(entry.role) && hex_length(&entry.sha256, 64),
            "invalid_manifest",
            "invalid artifact digest or size",
        )?;
        total = total
            .checked_add(bytes_not_fixed_by_the_circuit(entry))
            .ok_or_else(|| error("limit_exceeded", "bundle total size overflow"))?;
    }
    require(
        total <= MAX_TOTAL_BYTES,
        "limit_exceeded",
        "bundle exceeds total size limit",
    )
}

fn entry_of(circuit_name: &str) -> &str {
    circuit_name.strip_suffix(".zkir").unwrap_or(circuit_name)
}

fn derive_keys(
    entry: &str,
    circuit: &[u8],
    parameters: &impl ParamsProverProvider,
) -> Result<CircuitKeys> {
    let circuit = load_circuit(circuit)?;
    CircuitKeys::derive(entry, &circuit, parameters).map_err(key_error)
}

fn load_circuit(circuit: &[u8]) -> Result<crate::CheckedCircuit> {
    crate::load_circuit(circuit)
        .map_err(|_| error("invalid_circuit", "cannot load the native circuit"))
}

fn key_error(reason: anyhow::Error) -> BundleError {
    let code = if reason.is::<CircuitTooLarge>() {
        "limit_exceeded"
    } else {
        "key_generation_failed"
    };
    error(code, format!("{reason:#}"))
}

/// A bundle that was written, with the size of the keys that were made for it.
#[derive(Debug)]
pub struct Assembled {
    pub manifest: Manifest,
    pub size: KeySize,
}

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
    let mut payloads = Payloads::new();
    let mut names = BTreeSet::new();
    let mut total = 0u64;
    for selection in recipe.files {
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
    validate_public_payloads(&payloads)?;
    let (circuit_name, circuit) = one(&payloads, Role::Circuit)?;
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
            source_digest: recipe.compiler_digest,
        },
        stages: vec![
            "lean-compilation".into(),
            "native-key-generation".into(),
            "public-bundle-assembly".into(),
        ],
        entries,
    };
    validate_manifest(&manifest)?;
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
        for (role, values) in &payloads {
            if *role == Role::ProverKey && omit_prover_key {
                continue;
            }
            for (name, bytes) in values {
                let path = destination.join(role.path(name));
                fs::create_dir_all(path.parent().unwrap()).map_err(io_error)?;
                // Exclusive creation also rejects aliases normalized by the host filesystem.
                fs::OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(path)
                    .map_err(io_error)?
                    .write_all(bytes)
                    .map_err(io_error)?;
            }
        }
        // Manifest is the completion marker. Failed assembly removes only its own new directory.
        fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(destination.join("manifest.json"))
            .map_err(io_error)?
            .write_all(&manifest_bytes(&manifest)?)
            .map_err(io_error)
    })();
    if write_result.is_err() {
        let _ = fs::remove_dir_all(destination);
    }
    write_result?;
    Ok(Assembled { manifest, size })
}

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

#[cfg(test)]
mod plan_profile_tests {
    use super::*;
    use crate::refusal::refused;
    use serde_json::json;

    #[test]
    fn typescript_inventory_requires_version_digest_and_single_file() {
        let row = json!({
            "file": "bindings/typescript/Example.apply.ts",
            "role": "typescriptBinding", "abiVersion": 1, "sha256": "a".repeat(64)
        });
        let check = |rows: Value| {
            validate_compiler_inventory(
                &json!({"roles": ["typescriptBinding"], "artifacts": rows}),
                &json!({}),
                &Payloads::new(),
            )
        };
        check(json!([row])).unwrap();
        refused(
            check(json!([row, row])),
            "invalid or duplicate compiler artifact inventory entry",
        );
        for (key, value) in [
            ("file", json!("bindings/typescript/../x.ts")),
            ("file", json!("bindings/typescript/x.js")),
            ("abiVersion", json!(2)),
            ("sha256", json!("A".repeat(64))),
        ] {
            let mut bad = row.clone();
            bad[key] = value;
            let expected = if key == "file" {
                "invalid or duplicate compiler artifact inventory entry"
            } else {
                "TypeScript binding requires ABI 1 and lowercase SHA-256"
            };
            refused(check(json!([bad])), expected);
        }
    }

    fn plan() -> Value {
        json!({
            "schemaVersion": 2,
            "target": crate::profile::NAME,
            "targetProfile": crate::profile::target_json(),
            "entrypoint": "call",
            "circuit": {"inputs": [], "outputs": [], "sharedBindings": []},
            "state": [],
            "operations": [],
            "reads": []
        })
    }

    #[test]
    fn a_bundle_plan_with_an_unknown_field_is_refused() {
        let known = plan();
        validate_plan_profile(&known).unwrap();
        only_fields(&known, NATIVE_PLAN_FIELDS).unwrap();
        let mut unknown = known;
        unknown["unknown"] = json!([]);
        refused(
            only_fields(&unknown, NATIVE_PLAN_FIELDS),
            "public artifact contains an unknown top-level field",
        );
    }

    #[test]
    fn prior_cells_of_a_migration_must_match_compiler_metadata() {
        let cells = json!({"priorState": [{"name": "low", "kind": {"cell": "UIntRange<256>"}}]});
        let wider = json!({"priorState": [{"name": "low", "kind": {"cell": "UIntRange<257>"}}]});
        same_prior_cells(&cells, &cells).unwrap();
        same_prior_cells(&json!({}), &json!({})).unwrap();
        for (contract, plan) in [(&cells, &wider), (&cells, &json!({})), (&json!({}), &cells)] {
            refused(
                same_prior_cells(contract, plan),
                "the prior cells of the plan differ from compiler metadata",
            );
        }
    }
}
