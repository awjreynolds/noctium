use super::store::{hash, provision_directory, sync_directory};
use crate::artifacts::{self, ContractBundleSet, VerifiedBundle};
use std::{
    fs::{self, File, OpenOptions},
    io::Write,
    path::{Path, PathBuf},
};

const FOLDER: &str = "bundles";
const MANIFEST: &str = "manifest.json";
const DAMAGED: &str =
    "The saved contract bundle is missing or changed. Restore the session directory.";
const UNSAVED: &str = "Cannot save the contract bundle. Nothing sent.";

pub(crate) fn load(session: &Path, identity: &str) -> Result<ContractBundleSet, &'static str> {
    let folder = session.join(FOLDER).join(identity);
    verify_folder(&folder, identity)
}

fn verify_folder(folder: &Path, identity: &str) -> Result<ContractBundleSet, &'static str> {
    let mut bundles = Vec::new();
    for entry in fs::read_dir(folder).map_err(|_| DAMAGED)? {
        let directory = entry.map_err(|_| DAMAGED)?.path();
        let manifest = fs::read(directory.join(MANIFEST)).map_err(|_| DAMAGED)?;
        let bundle = artifacts::verify(&directory, Some(&hash(&manifest))).map_err(|_| DAMAGED)?;
        bundles.push(bundle);
    }
    let bundles = ContractBundleSet::new(bundles).map_err(|_| DAMAGED)?;
    if bundles.identity() != identity {
        return Err(DAMAGED);
    }
    Ok(bundles)
}

fn copy_file(source: &Path, target: &Path) -> std::io::Result<()> {
    let bytes = fs::read(source)?;
    let mut file: File = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(target)?;
    file.write_all(&bytes)?;
    file.sync_all()
}

fn copy_bundle(source: &Path, target: &Path, bundle: &VerifiedBundle) -> std::io::Result<()> {
    let entries = bundle.manifest().entries.iter();
    for path in entries.map(|entry| entry.path.as_str()).chain([MANIFEST]) {
        let destination = target.join(path);
        let directory = destination.parent().unwrap_or(target);
        provision_directory(directory).map_err(|_| std::io::Error::other(UNSAVED))?;
        copy_file(&source.join(path), &destination)?;
        sync_directory(directory).map_err(|_| std::io::Error::other(UNSAVED))?;
        #[cfg(all(test, unix))]
        if std::env::var("NOCTIUM_SESSION_TEST").as_deref() == Ok("retention:copy") {
            unsafe { libc::raise(libc::SIGKILL) };
        }
    }
    Ok(())
}

pub(crate) fn save(
    session: &Path,
    bundles: &ContractBundleSet,
    sources: &[(String, PathBuf)],
) -> Result<(), &'static str> {
    let parent = session.join(FOLDER);
    let folder = parent.join(bundles.identity());
    if folder.exists() {
        return load(session, bundles.identity()).map(|_| ());
    }
    provision_directory(&parent).map_err(|_| UNSAVED)?;
    let incoming = parent.join(format!("incoming-{:032x}", rand::random::<u128>()));
    let copied = sources.iter().try_for_each(|(name, source)| {
        let bundle = bundles.operation(name).ok_or(UNSAVED)?;
        copy_bundle(source, &incoming.join(name), bundle).map_err(|_| UNSAVED)
    });
    let saved = copied
        .and_then(|()| verify_folder(&incoming, bundles.identity()).map_err(|_| UNSAVED))
        .and_then(|_| fs::rename(&incoming, &folder).map_err(|_| UNSAVED))
        .and_then(|()| sync_directory(&parent).map_err(|_| UNSAVED))
        .and_then(|()| load(session, bundles.identity()).map(|_| ()));
    if incoming.exists() {
        fs::remove_dir_all(&incoming).map_err(|_| UNSAVED)?;
    }
    saved
}
