use crate::{
    artifacts::{self, ContractBundleSet},
    localnet::{
        project_session::{EqualSource, Recorded, recorded_bundle},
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

/// Returns a changed Contract.lean only when its build equals the recorded contract.
pub(super) fn equal_source(
    recorded: &Recorded,
    session: &Path,
    project: &Path,
    build: impl FnOnce() -> Vec<BuiltBundle>,
) -> Option<EqualSource> {
    let source = hash(&std::fs::read(project.join("Contract.lean")).ok()?);
    if !recorded.needs_comparison(&source) {
        return None;
    }
    let contract = retained_bundles::load(session, &recorded.bundle).ok()?;
    let (built, _) = built_bundles(&build()).ok()?;
    let same = contract.same_contract(&built).ok()?;
    (same && source_digest(&built).ok()? == source).then(|| EqualSource {
        bundle: recorded.bundle.clone(),
        source,
    })
}

/// Returns the digest of Contract.lean only for a known text or a build equal to the record.
pub fn compared_source(session: &Path, project: &Path, built: Vec<BuiltBundle>) -> Option<String> {
    let recorded = recorded_bundle(session, true).ok()??;
    let present = hash(&std::fs::read(project.join("Contract.lean")).ok()?);
    if !recorded.unsettled && !recorded.needs_comparison(&present) {
        return Some(present);
    }
    equal_source(&recorded, session, project, || built).map(|equal| equal.source)
}

#[cfg(test)]
#[path = "built_contract_tests.rs"]
mod tests;
