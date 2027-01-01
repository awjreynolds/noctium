//! Public, selected-entrypoint bundles. Hashes establish integrity, not authenticity.
pub use crate::sha256::digest;
use onchain_runtime::state::{ContractState, EntryPointBuf};
use serde::{Deserialize, Serialize};
use serde_json::Value;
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

mod circuit_row;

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
        Role::WitnessControl => crate::control::MAX_PLAN_TEXT_BYTES as u64,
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
    json_within(bytes, MAX_JSON_BYTES)
}
fn control_json(bytes: &[u8]) -> Result<Value> {
    json_within(bytes, file_limit(Role::WitnessControl))
}
fn json_within(bytes: &[u8], limit: u64) -> Result<Value> {
    require(
        bytes.len() as u64 <= limit,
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
    validate_manifest_header(manifest)?;
    let mut paths = BTreeSet::new();
    let mut directory_spellings = BTreeMap::new();
    let mut keys = BTreeSet::new();
    let mut previous: Option<(&Role, &str)> = None;
    let mut total = 0u64;
    for entry in &manifest.entries {
        validate_manifest_entry(
            entry,
            previous,
            &mut paths,
            &mut directory_spellings,
            &mut keys,
        )?;
        previous = Some((&entry.role, &entry.name));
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

fn validate_manifest_header(manifest: &Manifest) -> Result<()> {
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
    )
}

fn validate_manifest_entry<'a>(
    entry: &'a Entry,
    previous: Option<(&Role, &str)>,
    paths: &mut BTreeSet<String>,
    directory_spellings: &mut BTreeMap<String, String>,
    keys: &mut BTreeSet<(Role, &'a str)>,
) -> Result<()> {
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
        paths.insert(folded_path) && keys.insert((entry.role, entry.name.as_str())),
        "duplicate_path",
        "duplicate public artifact path or name",
    )?;
    if let Some(old) = previous {
        require(
            old < (&entry.role, entry.name.as_str()),
            "noncanonical_manifest",
            "manifest entries must be ordered by role then name",
        )?;
    }
    require(
        entry.size <= file_limit(entry.role) && hex_length(&entry.sha256, 64),
        "invalid_manifest",
        "invalid artifact digest or size",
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

mod operations;
#[cfg(feature = "localnet")]
mod same_contract;
pub use operations::ContractBundleSet;
#[cfg(feature = "localnet")]
pub(crate) use same_contract::Comparison;
mod assembly;
pub use assembly::{assemble, assemble_without_prover_key};
mod verification;
pub use verification::{verify, verify_and_regenerate, verify_memory};
mod payloads;
#[cfg(test)]
use payloads::{
    NATIVE_PLAN_FIELDS, same_prior_cells, validate_compiler_inventory, validate_plan_profile,
};
