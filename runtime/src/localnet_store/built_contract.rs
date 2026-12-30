use crate::{
    artifacts::{self, Comparison, ContractBundleSet},
    localnet::{
        project_session::{Command, EqualSource, Recorded, recorded_bundle},
        retained_bundles,
        store::hash,
    },
};
use serde::Deserialize;
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct BuiltBundle {
    bundle: PathBuf,
    manifest_sha256: String,
}

/// Returns the verified bundles of a build with the directory of each operation.
pub(super) fn built_bundles(
    built: &[BuiltBundle],
) -> Result<(ContractBundleSet, Vec<(String, PathBuf)>), String> {
    let mut bundles = Vec::new();
    let mut directories = BTreeMap::new();
    for BuiltBundle {
        bundle,
        manifest_sha256,
    } in built
    {
        let verified =
            artifacts::verify(bundle, Some(manifest_sha256)).map_err(|error| error.to_string())?;
        directories.insert(manifest_sha256.clone(), bundle.clone());
        bundles.push(verified);
    }
    let bundles = ContractBundleSet::new(bundles).map_err(|error| error.to_string())?;
    let sources = bundles
        .iter()
        .filter_map(|(name, bundle)| {
            let manifest = bundle.authenticated_manifest_sha256()?;
            Some((name.to_owned(), directories.get(manifest)?.clone()))
        })
        .collect();
    Ok((bundles, sources))
}

/// Returns the digest of the Contract.lean inside the bundles.
pub(super) fn source_digest(bundles: &ContractBundleSet) -> Result<String, String> {
    let (_, bundle) = bundles
        .iter()
        .next()
        .ok_or("The contract has no operation.")?;
    let source = bundle.source("Contract.lean");
    Ok(hash(source.map_err(
        |_| "The built contract holds no Contract.lean.",
    )?))
}

const FAILED: &str =
    "The edited contract does not build. The deployed contract is unchanged. Nothing sent.";

enum Unequal {
    OtherCompiler(String),
    Other(String),
}

impl From<String> for Unequal {
    fn from(reason: String) -> Self {
        Self::Other(reason)
    }
}

#[derive(Default)]
pub(super) struct Present {
    pub(super) equal: Option<EqualSource>,
    pub(super) other_compiler: Option<String>,
}

/// Returns a changed Contract.lean whose build equals the recorded contract, or refuses with the reason.
fn equal_source(
    recorded: &Recorded,
    session: &Path,
    project: &Path,
    build: impl FnOnce() -> Option<Vec<BuiltBundle>>,
) -> Result<Option<EqualSource>, Unequal> {
    let Ok(text) = std::fs::read(project.join("Contract.lean")) else {
        return Ok(None);
    };
    let source = hash(&text);
    if !recorded.needs_comparison(&source) {
        return Ok(None);
    }
    let built = build().ok_or_else(|| FAILED.to_owned())?;
    let differs = || recorded.differs().to_owned();
    let (built, _) = built_bundles(&built).map_err(|_| differs())?;
    let contract = retained_bundles::load(session, &recorded.bundle).map_err(str::to_owned)?;
    match contract.compare(&built).map_err(|_| differs())? {
        Comparison::Same if source_digest(&built)? == source => Ok(Some(EqualSource {
            bundle: recorded.bundle.clone(),
            source,
        })),
        Comparison::Same => Err(differs().into()),
        Comparison::OtherCompiler { first, second } => Err(Unequal::OtherCompiler(format!(
            "The deployed contract comes from another compiler. Recorded: {first}. Present: \
             {second}. Use the recorded compiler, which accepts a new comment. Nothing sent."
        ))),
        Comparison::Different(difference) => {
            Err(format!("{} First difference: {difference}.", recorded.differs()).into())
        }
    }
}

/// Returns the equal text, names another compiler to a read, or refuses a call or preview without an equal text.
fn settled(
    command: &Command,
    compared: Result<Option<EqualSource>, Unequal>,
) -> Result<Present, String> {
    let read = *command == Command::Read;
    match compared {
        Ok(equal) => Ok(Present {
            equal,
            other_compiler: None,
        }),
        Err(Unequal::OtherCompiler(reason)) if read => Ok(Present {
            equal: None,
            other_compiler: Some(reason),
        }),
        Err(Unequal::Other(_)) if read => Ok(Present::default()),
        Err(Unequal::OtherCompiler(reason) | Unequal::Other(reason)) => Err(reason),
    }
}

/// Returns the equal text of a changed Contract.lean, compared once for a call, a preview or a read.
pub(super) fn present_source(
    command: &Command,
    recorded: Option<&Recorded>,
    session: &Path,
    project: &Path,
    build: impl FnOnce() -> Option<Vec<BuiltBundle>>,
) -> Result<Present, String> {
    recorded.map_or(Ok(Present::default()), |recorded| {
        settled(command, equal_source(recorded, session, project, build))
    })
}

/// Refuses an operation or inputs that only a later text of Contract.lean can have.
pub(super) fn check_present(
    contract: &ContractBundleSet,
    name: &str,
    recorded: &Recorded,
    project: &Path,
    inputs: impl FnOnce() -> Result<(), String>,
) -> Result<(), String> {
    let text =
        std::fs::read(project.join("Contract.lean")).map_err(|_| "Cannot read Contract.lean.")?;
    if recorded.knows(&hash(&text)) {
        return Ok(());
    }
    let reason = if contract.operation(name).is_some() {
        let Err(reason) = inputs() else {
            return Ok(());
        };
        format!("For its operation {name}: {reason}")
    } else {
        let known: Vec<_> = contract.iter().map(|(name, _)| name).collect();
        format!("It has no operation {name}. It has {}.", known.join(", "))
    };
    Err(format!(
        "The deployed contract is of an earlier text of Contract.lean. {reason}"
    ))
}

/// Returns the digest of Contract.lean for a known text or an equal build, and refuses a build of another compiler.
pub fn compared_source(
    session: &Path,
    project: &Path,
    built: Vec<BuiltBundle>,
) -> Result<Option<String>, String> {
    let Some(recorded) = recorded_bundle(session, true).ok().flatten() else {
        return Ok(None);
    };
    let Ok(text) = std::fs::read(project.join("Contract.lean")) else {
        return Ok(None);
    };
    let present = hash(&text);
    if !recorded.unsettled && !recorded.needs_comparison(&present) {
        return Ok(Some(present));
    }
    match equal_source(&recorded, session, project, || Some(built)) {
        Ok(equal) => Ok(equal.map(|equal| equal.source)),
        Err(Unequal::OtherCompiler(reason)) => Err(reason),
        Err(Unequal::Other(_)) => Ok(None),
    }
}

#[cfg(test)]
#[path = "built_contract_tests.rs"]
mod tests;
