//! Public, selected-entrypoint bundles. Hashes establish integrity, not authenticity.
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt, fs,
    io::{self, Read, Write},
    path::{Component, Path, PathBuf},
};

pub const SCHEMA_VERSION: u32 = 1;
pub const MAX_ENTRIES: usize = 64;
pub const MAX_FILE_BYTES: u64 = 256 * 1024 * 1024;
pub const MAX_TOTAL_BYTES: u64 = 1024 * 1024 * 1024;
pub const MAX_JSON_BYTES: u64 = 2 * 1024 * 1024;
const LEDGER_REVISION: &str = "a2b30128ca4b660b73a068e29b56b48ede8c9a74";
const ZKIR_REVISION: &str = crate::profile::REVISION;
#[cfg(feature = "zkir-330")]
const TOOL_REPOSITORY: &str = "local:runtime/vendor/zkir-continuation";
#[cfg(not(feature = "zkir-330"))]
const TOOL_REPOSITORY: &str = "https://github.com/midnightntwrk/midnight-zkir";
#[cfg(feature = "zkir-330")]
const TOOL_COMMAND: &str = "cargo +1.100.0 build --release --locked --manifest-path runtime/vendor/zkir-continuation/Cargo.toml --package midnight-zkir --features binary";
#[cfg(not(feature = "zkir-330"))]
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
    LedgerParameters,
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
            Self::LedgerParameters => "parameters/ledger.params".into(),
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
        _ => MAX_FILE_BYTES,
    }
}

/// This recipe is local build input. Its paths never enter the public manifest.
#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Recipe {
    pub schema_version: u32,
    pub compiler_revision: String,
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
    pub source_revision: String,
}

/// Retains verified payload bytes so callers need not reopen mutable paths.
pub struct VerifiedBundle {
    manifest: Manifest,
    files: BTreeMap<String, Vec<u8>>,
    authenticated_manifest_sha256: Option<String>,
}
impl VerifiedBundle {
    /// External authority supplied to `verify`. Integrity-only verification returns `None`.
    pub fn authenticated_manifest_sha256(&self) -> Option<&str> {
        self.authenticated_manifest_sha256.as_deref()
    }
    pub fn manifest(&self) -> &Manifest {
        &self.manifest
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
        let mut ledger_parameters: Option<&[u8]> = None;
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
                    .source_revision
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
                        .checked_add(entry.size)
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

            let parameters = bundle.file(Role::LedgerParameters)?;
            if let Some(first) = ledger_parameters {
                require(
                    parameters == first,
                    "parameter_mismatch",
                    "contract bundles use different ledger parameters",
                )?;
            } else {
                ledger_parameters = Some(parameters);
            }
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

        let operations: BTreeMap<_, _> = operation_names
            .into_iter()
            .zip(bundles)
            .map(|(name, bundle)| (name, bundle))
            .collect();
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

    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&str, &VerifiedBundle)> {
        self.operations
            .iter()
            .map(|(name, bundle)| (name.as_str(), bundle))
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
        Role::Abi => name == "noctium_runtime.h" || name == "abi.schema.json",
        Role::Profile => name == "target.json",
        Role::LedgerParameters => name == "ledger.params",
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
            if cfg!(any(feature = "zkir-321", feature = "zkir-330")) {
                input.get(field).is_some_and(|v| v == expected)
            } else {
                input.get(field).is_none_or(|v| v == expected)
            },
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
    if cfg!(any(feature = "zkir-321", feature = "zkir-330")) {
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

const PAGED_OPAQUE_V2_LAYOUT: &str = "opaque-bytes-full-width-stream-v2";
const NATIVE_PLAN_FIELDS: &[&str] = &[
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
    "circuit",
    "guards",
    "target",
    "targetProfile",
    "opaqueBytesCodec",
    "pagedOpaque",
    "pagedOpaqueV2",
    "publishPagedOpaque",
    "nativeRelation",
];

fn validate_paged_opaque_v2_metadata(plan: &Value) -> Result<()> {
    let Some(metadata) = plan.get("pagedOpaqueV2") else {
        return Ok(());
    };
    let bindings = metadata
        .as_array()
        .ok_or_else(|| error("plan_mismatch", "pagedOpaqueV2 metadata must be an array"))?;
    require(
        !bindings.is_empty(),
        "plan_mismatch",
        "pagedOpaqueV2 metadata must contain at least one binding",
    )?;
    const FIELDS: &[&str] = &[
        "root",
        "pages",
        "marker",
        "owner",
        "ownerIsContract",
        "session",
        "cursor",
        "logicalLength",
        "lane0",
        "lane1",
        "lane2",
        "pendingRatePresent",
        "pendingRateField",
        "rawCarry",
        "carryLength",
        "expectedRoot",
        "layout",
    ];
    for binding in bindings {
        let object = binding
            .as_object()
            .ok_or_else(|| error("plan_mismatch", "pagedOpaqueV2 binding must be an object"))?;
        require(
            object.len() == FIELDS.len() && object.keys().all(|key| FIELDS.contains(&key.as_str())),
            "plan_mismatch",
            "pagedOpaqueV2 binding has missing or unknown fields",
        )?;
        for field in FIELDS.iter().copied().filter(|field| *field != "layout") {
            require(
                object
                    .get(field)
                    .and_then(Value::as_str)
                    .is_some_and(|name| !name.is_empty()),
                "plan_mismatch",
                "pagedOpaqueV2 state binding must be a nonempty string",
            )?;
        }
        require(
            object.get("layout").and_then(Value::as_str) == Some(PAGED_OPAQUE_V2_LAYOUT),
            "plan_mismatch",
            "unsupported or missing pagedOpaqueV2 layout",
        )?;
    }
    require(
        plan.get("opaqueBytesCodec") == Some(&Value::String(crate::OPAQUE_BYTES_CODEC.into())),
        "plan_mismatch",
        "pagedOpaqueV2 plan lacks the supported opaque byte codec",
    )
}

fn validate_plan_profile_and_relation(plan: &Value, circuit: &Value) -> Result<()> {
    validate_paged_opaque_v2_metadata(plan)?;
    let has_paged_v2 = plan.get("pagedOpaqueV2").is_some();
    let has_paged_metadata = plan.get("pagedOpaque").is_some()
        || has_paged_v2
        || plan.get("publishPagedOpaque").is_some();
    let has_native_relation = plan.get("nativeRelation").is_some();

    if has_paged_v2 {
        require(
            has_native_relation,
            "plan_mismatch",
            "pagedOpaqueV2 plan lacks its native relation binding",
        )?;
    }

    if has_paged_metadata {
        require(
            cfg!(feature = "zkir-330") && plan["target"] == crate::profile::NAME,
            "profile_mismatch",
            "paged OpaqueBytes metadata requires target 330",
        )?;
        let parsed: crate::Plan = serde_json::from_value(plan.clone())
            .map_err(|_| error("plan_mismatch", "invalid paged OpaqueBytes plan schema"))?;
        crate::validate_opaque_bytes_codec(&parsed)
            .map_err(|_| error("plan_mismatch", "invalid paged OpaqueBytes plan"))?;
    } else if let Some(codec) = plan.get("opaqueBytesCodec") {
        require(
            codec == crate::OPAQUE_BYTES_CODEC,
            "plan_mismatch",
            "unsupported opaque byte codec",
        )?;
    }

    if has_native_relation {
        require(
            cfg!(feature = "zkir-330") && plan["target"] == crate::profile::NAME,
            "profile_mismatch",
            "native relation binding requires target 330",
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
    if cfg!(feature = "zkir-330") && plan["target"] == crate::profile::NAME {
        require(
            plan.get("nativeRelation") == Some(circuit),
            "plan_mismatch",
            "bound native relation differs from selected circuit",
        )?;
    }
    Ok(())
}

fn validate_compiler_inventory(metadata: &Value, plan: &Value, payloads: &Payloads) -> Result<()> {
    if metadata["schemaVersion"] == 1 {
        return require(
            metadata.get("artifacts").is_none() && !payloads.contains_key(&Role::RustBinding),
            "unsupported_schema",
            "compiler metadata version 1 cannot bind selected Rust modules",
        );
    }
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
                row["abiVersion"] == 1 && hex_length(row["sha256"].as_str().unwrap_or_default(), 64),
                "unsupported_schema",
                "TypeScript binding requires ABI 1 and lowercase SHA-256",
            )?;
        } else if role == "rustBinding" {
            only_fields(row, &["file", "role", "sha256"])?;
            if let Some(value) = row.get("sha256") {
                let sha256 = value.as_str().ok_or_else(|| {
                    error(
                        "unsupported_schema",
                        "Rust binding inventory digest is invalid",
                    )
                })?;
                require(
                    hex_length(sha256, 64),
                    "unsupported_schema",
                    "Rust binding inventory digest must be lowercase SHA-256",
                )?;
                rust_binding_hashes.insert(file, sha256);
            }
        } else {
            only_fields(row, &["file", "role"])?;
        }
        let name = if role == "typescriptBinding" {
            file.strip_prefix("bindings/typescript/").unwrap_or_default()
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
            !name.contains(['/', '\\', '\0']) && suffix_ok && roles.insert(file, role).is_none(),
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

fn validate_payloads(payloads: &Payloads, omit_prover_key: bool) -> Result<()> {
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
        Role::LedgerParameters,
        Role::VerifierKey,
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
        circuit["version"]
            == serde_json::json!({"major":3,"minor":if cfg!(feature = "zkir-330") { 3 } else { 2 }})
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
    validate_plan_profile_and_relation(&plan, &circuit)?;
    crate::validate_return_views_json(&plan).map_err(|_| {
        error(
            "plan_mismatch",
            "invalid composite call return schema or field mapping",
        )
    })?;
    crate::validate_call_inputs_json(&plan, &circuit).map_err(|_| {
        error(
            "plan_mismatch",
            "native call inputs do not match the selected circuit header",
        )
    })?;
    let expected_plan_schema = match plan["circuit"].get("sharedBindings") {
        Some(Value::Array(bindings)) if !bindings.is_empty() => 2,
        None => 1,
        _ => return Err(error("plan_mismatch", "invalid shared circuit bindings")),
    };
    require(
        plan["schemaVersion"] == expected_plan_schema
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
        matches!(metadata["schemaVersion"].as_u64(), Some(1 | 2 | 3))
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
    let circuits = metadata["circuits"]
        .as_array()
        .ok_or_else(|| error("plan_mismatch", "metadata lacks circuit schemas"))?;
    if metadata["schemaVersion"] == 3 {
        require(
            circuits.is_empty()
                && plan["circuit"].get("file").is_none()
                && matched[0]["nativePlanSha256"].as_str() == Some(digest(plan_bytes).as_str()),
            "plan_mismatch",
            "plan bytes differ from compiler metadata",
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
    let (abi_name, abi_bytes) = one(payloads, Role::Abi)?;
    if abi_name.ends_with(".h") {
        let header = std::str::from_utf8(abi_bytes)
            .map_err(|_| error("invalid_abi", "ABI header is not UTF-8"))?;
        require(
            header.contains("#define NOCTIUM_ABI_VERSION 1u")
                && header.contains("noctium_session_begin("),
            "invalid_abi",
            "unsupported native ABI header",
        )?;
    } else {
        let abi = json(abi_bytes)?;
        require(
            abi["abiVersion"] == 1 && abi["profile"] == crate::profile::ABI,
            "invalid_abi",
            "unsupported ABI schema",
        )?;
    }
    let toolchain = one(payloads, Role::Toolchain)?.1;
    require(
        normalize_toolchain(toolchain)? == toolchain,
        "invalid_provenance",
        "native provenance must use normalized canonical encoding",
    )?;
    for role in [Role::LedgerParameters, Role::VerifierKey, Role::ProverKey] {
        if role == Role::ProverKey && omit_prover_key {
            continue;
        }
        require(
            !one(payloads, role)?.1.is_empty(),
            "invalid_file",
            "public parameter/key file must be nonempty",
        )?;
    }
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
    // These recorded relations target the immutable 3.2.1 fixture profile.
    #[cfg(feature = "zkir-321")]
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
        assert!(validate(missing, &relation, &plan).is_err());
        let mut widened = binding.clone();
        widened["ledgerInputs"][0]["type"] = json!("Native");
        assert!(validate(widened, &relation, &plan).is_err());
        let mut wrong_read = plan.clone();
        wrong_read["reads"][1]["name"] = json!("other");
        assert!(validate(binding.clone(), &relation, &wrong_read).is_err());
        let mut wrong_prologue = plan.clone();
        wrong_prologue["reads"][0]["type"] = json!("Native");
        assert!(validate(binding.clone(), &relation, &wrong_prologue).is_err());
        let mut wrong_schema = plan.clone();
        wrong_schema["reads"][0]["schema"] = json!({});
        assert!(validate(binding.clone(), &relation, &wrong_schema).is_err());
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
        assert!(validate(changed_binding, &reordered, &plan).is_err());
    }

    // Both recorded binding sets were compiled for the 3.2 profiles.
    #[cfg(not(feature = "zkir-330"))]
    #[test]
    fn actual_lean_generated_witness_bindings_match_call_relations() {
        #[cfg(feature = "zkir-320")]
        let fixtures: [(&[u8], &[u8], &[u8], &[u8], &str); 2] = [
            (
                include_bytes!(
                    "../tests/fixtures/witness/320/TypedWitness.ScalarWitness.claim.witness.control.json"
                ),
                include_bytes!(
                    "../tests/fixtures/witness/320/TypedWitness.ScalarWitness.claim.witness.json"
                ),
                include_bytes!(
                    "../tests/fixtures/witness/320/TypedWitness.ScalarWitness.claim.zkir"
                ),
                include_bytes!(
                    "../tests/fixtures/witness/320/TypedWitness.ScalarWitness.claim.impact.json"
                ),
                "Scalar",
            ),
            (
                include_bytes!(
                    "../tests/fixtures/witness/320/TypedWitness.PairWitness.claim.witness.control.json"
                ),
                include_bytes!(
                    "../tests/fixtures/witness/320/TypedWitness.PairWitness.claim.witness.json"
                ),
                include_bytes!("../tests/fixtures/witness/320/TypedWitness.PairWitness.claim.zkir"),
                include_bytes!(
                    "../tests/fixtures/witness/320/TypedWitness.PairWitness.claim.impact.json"
                ),
                "Pair",
            ),
        ];
        #[cfg(feature = "zkir-321")]
        let fixtures: [(&[u8], &[u8], &[u8], &[u8], &str); 2] = [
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
            && hex_length(&manifest.compiler.source_revision, 40),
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
            .checked_add(entry.size)
            .ok_or_else(|| error("limit_exceeded", "bundle total size overflow"))?;
    }
    require(
        total <= MAX_TOTAL_BYTES,
        "limit_exceeded",
        "bundle exceeds total size limit",
    )
}

/// Assemble only explicitly selected files. An existing destination is never overwritten.
pub fn assemble(recipe: Recipe, destination: &Path) -> Result<Manifest> {
    assemble_selected(recipe, destination, false)
}

/// Write the same manifest while leaving the committed prover-key file out of the bundle.
pub fn assemble_without_prover_key(recipe: Recipe, destination: &Path) -> Result<Manifest> {
    assemble_selected(recipe, destination, true)
}

fn assemble_selected(
    recipe: Recipe,
    destination: &Path,
    omit_prover_key: bool,
) -> Result<Manifest> {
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
        hex_length(&recipe.compiler_revision, 40),
        "invalid_provenance",
        "compiler source revision must be a lowercase Git SHA",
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
            Role::LedgerParameters => "params",
            Role::ProverKey => "prover",
            Role::VerifierKey => "verifier",
            Role::Abi if selection.name.ends_with(".h") => "h",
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
    validate_payloads(&payloads, false)?;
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
            source_revision: recipe.compiler_revision,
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
    Ok(manifest)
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
    verify_with_limit(root, trusted_manifest_sha256, MAX_TOTAL_BYTES)
}
/// Apply a host payload budget after manifest authentication, before reading any payload.
/// This narrows resource policy without changing the compiler or other bundle consumers.
pub fn verify_with_limit(
    root: &Path,
    trusted_manifest_sha256: Option<&str>,
    max_total_bytes: u64,
) -> Result<VerifiedBundle> {
    verify_directory(root, trusted_manifest_sha256, max_total_bytes, false)
}

/// Authenticate an omitted-key bundle and reconstruct the exact prover key in memory.
/// The host supplies the finalized contract state for the intended deployment.
pub async fn verify_and_regenerate(
    root: &Path,
    trusted_manifest_sha256: &str,
    deployed: &onchain_runtime::state::ContractState<crate::Db>,
    parameters: &crate::proof::TrustedParameters,
) -> Result<VerifiedBundle> {
    let mut bundle = verify_directory(root, Some(trusted_manifest_sha256), MAX_TOTAL_BYTES, true)?;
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
    let bytes = crate::proof::regenerate_prover_key(&bundle, deployed, parameters)
        .await
        .map_err(|_| {
            error(
                "regeneration_failed",
                "native proving material or deployed verifier mismatch",
            )
        })?;
    require(
        bytes.len() as u64 == entry.size && digest(&bytes) == entry.sha256,
        "digest_mismatch",
        "regenerated prover key differs from manifest",
    )?;
    bundle.files.insert(entry.path.clone(), bytes);
    Ok(bundle)
}

fn verify_directory(
    root: &Path,
    trusted_manifest_sha256: Option<&str>,
    max_total_bytes: u64,
    omit_prover_key: bool,
) -> Result<VerifiedBundle> {
    validate_payload_budget(max_total_bytes)?;
    no_symlinks(root)?;
    let manifest_data = read(&root.join("manifest.json"), MAX_JSON_BYTES)?;
    let manifest = authenticate_manifest(&manifest_data, trusted_manifest_sha256, max_total_bytes)?;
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
/// manifest and budget checks, with the exact expected byte count for each entry.
pub fn verify_memory_with_limit(
    manifest_data: &[u8],
    trusted_manifest_sha256: &str,
    max_total_bytes: u64,
    payload_count: usize,
    mut read_payload: impl FnMut(usize, usize) -> Option<Vec<u8>>,
) -> Result<VerifiedBundle> {
    validate_payload_budget(max_total_bytes)?;
    require(
        manifest_data.len() as u64 <= MAX_JSON_BYTES,
        "limit_exceeded",
        "manifest exceeds its byte budget",
    )?;
    let manifest = authenticate_manifest(
        manifest_data,
        Some(trusted_manifest_sha256),
        max_total_bytes,
    )?;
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

fn validate_payload_budget(max_total_bytes: u64) -> Result<()> {
    require(
        max_total_bytes > 0 && max_total_bytes <= MAX_TOTAL_BYTES,
        "limit_exceeded",
        "unsupported host payload budget",
    )
}

fn authenticate_manifest(
    manifest_data: &[u8],
    trusted_manifest_sha256: Option<&str>,
    max_total_bytes: u64,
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
    require(
        manifest.entries.iter().map(|entry| entry.size).sum::<u64>() <= max_total_bytes,
        "limit_exceeded",
        "bundle exceeds host payload budget",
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
    })
}

#[cfg(test)]
mod plan_profile_and_relation_tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn typescript_inventory_requires_version_digest_and_single_file() {
        let row = json!({
            "file": "bindings/typescript/Example.apply.ts",
            "role": "typescriptBinding", "abiVersion": 1, "sha256": "a".repeat(64)
        });
        let check = |rows: Value| {
            validate_compiler_inventory(
                &json!({"schemaVersion": 2, "artifacts": rows}),
                &json!({}),
                &Payloads::new(),
            )
        };
        check(json!([row])).unwrap();
        assert!(check(json!([row, row])).is_err());
        for (key, value) in [
            ("file", json!("bindings/typescript/../x.ts")),
            ("file", json!("bindings/typescript/x.js")),
            ("abiVersion", json!(2)),
            ("sha256", json!("A".repeat(64))),
        ] {
            let mut bad = row.clone();
            bad[key] = value;
            assert!(check(json!([bad])).is_err());
        }
    }

    fn relation() -> Value {
        json!({
            "version": {"major": 3, "minor": if cfg!(feature = "zkir-330") { 3 } else { 2 }},
            "do_communications_commitment": true,
            "instructions": [],
            "inputs": [],
            "outputs": []
        })
    }

    fn plan(target: &str, native_relation: Option<Value>) -> Value {
        let mut plan = json!({
            "schemaVersion": 1,
            "target": target,
            "targetProfile": crate::profile::target_json(),
            "entrypoint": "call",
            "circuit": {"inputs": [], "outputs": []},
            "state": [],
            "operations": [],
            "reads": []
        });
        if let Some(native_relation) = native_relation {
            plan["nativeRelation"] = native_relation;
        }
        plan
    }

    #[cfg(feature = "zkir-330")]
    fn paged_v2_bindings() -> Value {
        json!([{
            "root": "payload",
            "pages": "pages",
            "marker": "published",
            "owner": "owner",
            "ownerIsContract": "owner_is_contract",
            "session": "session",
            "cursor": "cursor",
            "logicalLength": "logical_length",
            "lane0": "lane0",
            "lane1": "lane1",
            "lane2": "lane2",
            "pendingRatePresent": "pending_rate_present",
            "pendingRateField": "pending_rate_field",
            "rawCarry": "raw_carry",
            "carryLength": "carry_length",
            "expectedRoot": "expected_root",
            "layout": PAGED_OPAQUE_V2_LAYOUT
        }])
    }

    #[test]
    fn bundle_plan_allowlist_admits_v2_metadata_and_rejects_unknown_fields() {
        assert!(only_fields(&json!({"pagedOpaqueV2": []}), NATIVE_PLAN_FIELDS).is_ok());
        assert!(
            only_fields(
                &json!({"pagedOpaqueV2": [], "unknown": true}),
                NATIVE_PLAN_FIELDS
            )
            .is_err()
        );
    }

    #[cfg(feature = "zkir-330")]
    fn valid_paged_v2_plan(circuit: &Value) -> Value {
        let mut plan = plan(crate::profile::NAME, Some(circuit.clone()));
        plan["opaqueBytesCodec"] = json!(crate::OPAQUE_BYTES_CODEC);
        plan["pagedOpaqueV2"] = paged_v2_bindings();
        plan["state"] = json!([
            {"name":"payload", "kind":{"cell":"OpaqueBytes"}},
            {"name":"pages", "kind":{"map":["Native", "Bytes<1023>"]}},
            {"name":"published", "kind":{"cell":"Bool"}},
            {"name":"owner", "kind":{"cell":"Bytes<32>"}},
            {"name":"owner_is_contract", "kind":{"cell":"Bool"}},
            {"name":"session", "kind":{"cell":"Bytes<32>"}},
            {"name":"cursor", "kind":{"cell":"UIntRange<18446744073709551616>"}},
            {"name":"logical_length", "kind":{"cell":"UIntRange<18446744073709551616>"}},
            {"name":"lane0", "kind":{"cell":"Native"}},
            {"name":"lane1", "kind":{"cell":"Native"}},
            {"name":"lane2", "kind":{"cell":"Native"}},
            {"name":"pending_rate_present", "kind":{"cell":"Bool"}},
            {"name":"pending_rate_field", "kind":{"cell":"Native"}},
            {"name":"raw_carry", "kind":{"cell":"Bytes<30>"}},
            {"name":"carry_length", "kind":{"cell":"UIntRange<256>"}},
            {"name":"expected_root", "kind":{"cell":"Native"}}
        ]);
        plan
    }

    #[cfg(feature = "zkir-330")]
    #[test]
    fn target330_unpaged_plan_requires_selected_native_relation() {
        let circuit = relation();
        validate_plan_profile_and_relation(
            &plan(crate::profile::NAME, Some(circuit.clone())),
            &circuit,
        )
        .unwrap();

        let missing =
            validate_plan_profile_and_relation(&plan(crate::profile::NAME, None), &circuit)
                .unwrap_err();
        assert_eq!(missing.code, "plan_mismatch");

        let mismatch = validate_plan_profile_and_relation(
            &plan(crate::profile::NAME, Some(json!({"instructions": []}))),
            &circuit,
        )
        .unwrap_err();
        assert_eq!(mismatch.code, "plan_mismatch");
    }

    #[cfg(feature = "zkir-330")]
    #[test]
    fn target330_relation_rejects_unknown_profile_and_malformed_paged_metadata() {
        let circuit = relation();
        let unknown_target = plan("unknown-profile", Some(circuit.clone()));
        assert_eq!(
            validate_plan_profile_and_relation(&unknown_target, &circuit)
                .unwrap_err()
                .code,
            "profile_mismatch"
        );

        let mut unknown_profile = plan(crate::profile::NAME, Some(circuit.clone()));
        unknown_profile["targetProfile"]["name"] = json!("unknown-profile");
        assert_eq!(
            validate_plan_profile_and_relation(&unknown_profile, &circuit)
                .unwrap_err()
                .code,
            "profile_mismatch"
        );

        let mut malformed_paging = plan(crate::profile::NAME, Some(circuit.clone()));
        malformed_paging["pagedOpaque"] = json!([{
            "root": "payload",
            "pages": "pages",
            "marker": "published",
            "layout": "unsupported-layout"
        }]);
        assert_eq!(
            validate_plan_profile_and_relation(&malformed_paging, &circuit)
                .unwrap_err()
                .code,
            "plan_mismatch"
        );
    }

    #[cfg(feature = "zkir-330")]
    #[test]
    fn target330_paged_v2_metadata_requires_exact_layout_codec_and_relation() {
        let circuit = relation();
        let valid_shape = valid_paged_v2_plan(&circuit);
        validate_plan_profile_and_relation(&valid_shape, &circuit).unwrap();

        let mut different_circuit = circuit.clone();
        different_circuit["instructions"] = json!([{"op":"different"}]);
        assert_eq!(
            validate_plan_profile_and_relation(&valid_shape, &different_circuit)
                .unwrap_err()
                .code,
            "plan_mismatch"
        );

        let mut missing_relation = valid_shape.clone();
        missing_relation
            .as_object_mut()
            .unwrap()
            .remove("nativeRelation");
        assert_eq!(
            validate_plan_profile_and_relation(&missing_relation, &circuit)
                .unwrap_err()
                .code,
            "plan_mismatch"
        );

        let mut missing_layout = valid_shape.clone();
        missing_layout["pagedOpaqueV2"][0]
            .as_object_mut()
            .unwrap()
            .remove("layout");
        assert_eq!(
            validate_plan_profile_and_relation(&missing_layout, &circuit)
                .unwrap_err()
                .code,
            "plan_mismatch"
        );

        let mut unsupported_layout = valid_shape.clone();
        unsupported_layout["pagedOpaqueV2"][0]["layout"] = json!("legacy-layout");
        assert_eq!(
            validate_plan_profile_and_relation(&unsupported_layout, &circuit)
                .unwrap_err()
                .code,
            "plan_mismatch"
        );

        let mut missing_binding = valid_shape.clone();
        missing_binding["pagedOpaqueV2"][0]
            .as_object_mut()
            .unwrap()
            .remove("carryLength");
        assert_eq!(
            validate_plan_profile_and_relation(&missing_binding, &circuit)
                .unwrap_err()
                .code,
            "plan_mismatch"
        );

        let mut unknown_binding = valid_shape.clone();
        unknown_binding["pagedOpaqueV2"][0]["extra"] = json!("ignored");
        assert_eq!(
            validate_plan_profile_and_relation(&unknown_binding, &circuit)
                .unwrap_err()
                .code,
            "plan_mismatch"
        );

        let mut wrong_binding_type = valid_shape.clone();
        wrong_binding_type["pagedOpaqueV2"][0]["ownerIsContract"] = json!(true);
        assert_eq!(
            validate_plan_profile_and_relation(&wrong_binding_type, &circuit)
                .unwrap_err()
                .code,
            "plan_mismatch"
        );

        let mut empty_bindings = valid_shape.clone();
        empty_bindings["pagedOpaqueV2"] = json!([]);
        assert_eq!(
            validate_plan_profile_and_relation(&empty_bindings, &circuit)
                .unwrap_err()
                .code,
            "plan_mismatch"
        );

        let mut missing_codec = valid_shape.clone();
        missing_codec
            .as_object_mut()
            .unwrap()
            .remove("opaqueBytesCodec");
        assert_eq!(
            validate_plan_profile_and_relation(&missing_codec, &circuit)
                .unwrap_err()
                .code,
            "plan_mismatch"
        );

        let mut wrong_codec = valid_shape;
        wrong_codec["opaqueBytesCodec"] = json!("suffix-00-v0");
        assert_eq!(
            validate_plan_profile_and_relation(&wrong_codec, &circuit)
                .unwrap_err()
                .code,
            "plan_mismatch"
        );
    }

    #[cfg(not(feature = "zkir-330"))]
    #[test]
    fn old_target_profile_rejects_native_relation_metadata() {
        let circuit = relation();
        validate_plan_profile_and_relation(&plan(crate::profile::NAME, None), &circuit).unwrap();
        assert_eq!(
            validate_plan_profile_and_relation(
                &plan(crate::profile::NAME, Some(circuit.clone())),
                &circuit,
            )
            .unwrap_err()
            .code,
            "profile_mismatch"
        );
    }
}
