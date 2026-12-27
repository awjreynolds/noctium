//! Ledger 10 keeps the names of older keys and proofs, and code that uses them still compiles.
//! It then handles Ledger 9 material. Only a test that shows a refusal may name an old form.
//! The ledger's built-in parameters compile too, but gas and fees depend on those of the chain.
use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
};

const REFUSAL: &str = "// old ledger form, refused";
/// A type or field, then the versions of it that Ledger 10 keeps for older contracts only.
const OLD: [(&str, &[&str]); 5] = [
    ("ProofVersioned::", &["V2", "V3", "*"]),
    ("ContractOperationVersion::", &["V3", "V4", "*"]),
    (
        "ContractOperationVersionedVerifierKey::",
        &["V3", "V4", "*"],
    ),
    (".", &["v2", "v3", "v2_vk", "v3_vk"]),
    ("transient_crypto_", &["2", "3"]),
];

const BUILT_IN: [&str; 5] = [
    "INITIAL_PARAMETERS",
    "INITIAL_COST_MODEL",
    "INITIAL_TRANSACTION_COST_MODEL",
    "INITIAL_DUST_PARAMETERS",
    "INITIAL_LIMITS",
];

fn word(byte: Option<&u8>) -> bool {
    byte.is_some_and(|byte| byte.is_ascii_alphanumeric() || *byte == b'_')
}

fn names_old_form(line: &str) -> bool {
    OLD.iter().any(|(start, versions)| {
        line.match_indices(start).any(|(at, _)| {
            let longer_name = *start != "." && at > 0 && word(line.as_bytes().get(at - 1));
            let rest = &line[at + start.len()..];
            !longer_name
                && versions.iter().any(|version| {
                    rest.strip_prefix(version).is_some_and(|rest| {
                        // A quote ends a name in a string. Asking for an empty field is a refusal.
                        !word(rest.as_bytes().first())
                            && !rest.starts_with('"')
                            && !rest.trim_start_matches("()").starts_with(".is_none()")
                    })
                })
        })
    })
}

fn rust_files(directory: &Path) -> Vec<(PathBuf, String)> {
    let mut files = Vec::new();
    for entry in fs::read_dir(directory).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            files.extend(rust_files(&path));
        } else if path.extension().is_some_and(|value| value == "rs")
            && path
                .file_name()
                .is_some_and(|name| name != "ledger_names.rs")
        {
            let source = fs::read_to_string(&path).unwrap();
            files.push((path, source));
        }
    }
    files
}

/// Split a source into the lines that reach a user and the modules that only tests compile.
fn split_tests(source: &str) -> (Vec<(usize, &str)>, Vec<&str>) {
    let (mut product, mut test_modules) = (Vec::new(), Vec::new());
    let mut lines = source.lines().enumerate();
    while let Some((index, line)) = lines.next() {
        let attribute = line.trim_start();
        if !attribute.starts_with("#[cfg(test") && !attribute.starts_with("#[cfg(all(test") {
            product.push((index + 1, line));
            continue;
        }
        let indent = &line[..line.len() - attribute.len()];
        // The item ends on its first line, or at a closing brace with the same indentation.
        let mut inside = false;
        for (_, line) in lines.by_ref() {
            if let Some(item) = line.trim().strip_suffix(';') {
                let included = item
                    .strip_suffix(".rs\")")
                    .and_then(|path| path.rsplit('/').next());
                let module = item.split_once("mod ").map(|(_, name)| name);
                test_modules.extend(included.or(module));
            }
            let own_line = line.strip_prefix(indent).unwrap_or("");
            if inside && own_line.starts_with('}') {
                break;
            }
            if !inside && !own_line.starts_with("#[") {
                if line.ends_with([';', '}', ',']) {
                    break;
                }
                inside = true;
            }
        }
    }
    (product, test_modules)
}

fn test_modules(sources: &[(PathBuf, String)]) -> BTreeSet<&str> {
    let declared = sources.iter().flat_map(|(_, source)| split_tests(source).1);
    let named = sources.iter().map(|(path, _)| stem(path));
    declared
        .chain(named.filter(|stem| stem.ends_with("_test")))
        .collect()
}

fn stem(path: &Path) -> &str {
    path.file_stem().unwrap().to_str().unwrap()
}

fn only_tests_compile(path: &Path, test_modules: &BTreeSet<&str>) -> bool {
    test_modules.contains(stem(path))
        || path
            .parent()
            .is_some_and(|folder| test_modules.contains(stem(folder)))
}

#[test]
fn the_runtime_names_no_ledger_9_key_or_proof_form() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let (mut found, mut files) = (Vec::new(), 0);
    for (directory, may_refuse) in [
        ("src", false),
        ("examples", false),
        ("web/src", false),
        ("tests", true),
    ] {
        let sources = rust_files(&root.join(directory));
        let test_modules = test_modules(&sources);
        for (path, source) in &sources {
            files += 1;
            let may_refuse = may_refuse || only_tests_compile(path, &test_modules);
            let product = split_tests(source).0;
            let product: BTreeSet<usize> = product.into_iter().map(|(number, _)| number).collect();
            let mut lines = source.lines().enumerate().peekable();
            while let Some((index, line)) = lines.next() {
                let next = lines.peek().map_or("", |(_, line)| line.trim_start());
                let empty = next.starts_with(".is_none()");
                let in_test = may_refuse || !product.contains(&(index + 1));
                let refusal = empty || in_test && line.trim_end().ends_with(REFUSAL);
                if names_old_form(line) && !refusal {
                    found.push(format!("{}:{}: {line}", path.display(), index + 1));
                }
            }
        }
    }
    assert!(files > 100, "only {files} Rust files were read");
    assert!(
        found.is_empty(),
        "Ledger 9 names, use the v4 key, the V4 proof and operation version V5:\n{}",
        found.join("\n")
    );
}

#[test]
fn every_old_form_is_found_and_no_current_form() {
    for old in [
        "let key = operation.v3.as_ref();",
        "self.operation.v2 = None;",
        "op.v3.is_some()",
        "entry.v2.clone()",
        "let key = contract.operation(name).v3_vk();",
        "let ProofVersioned::V3(proof) = &call.proof else {",
        "ledger::structure::ProofVersioned::V2(proof)",
        "SingleUpdate::VerifierKeyRemove(name, ContractOperationVersion::V4)",
        "ContractOperationVersionedVerifierKey::V4(key)",
        "use transient_crypto_3::proofs::VerifierKey;",
        "use ledger::structure::ProofVersioned::*;",
    ] {
        assert!(names_old_form(old), "{old}");
    }
    for current in [
        "let key = operation.v4.as_ref();",
        "operation.v4_vk()",
        "ProofVersioned::V4(proof)",
        "ProofPreimageVersioned::V2(Arc::new(preimage))",
        "ContractOperationVersion::V5",
        "ContractOperationVersionedVerifierKey::V5(key)",
        "response.operation = \"noctium.pair.v2\".into(),",
        "operation.v2_vk().is_none() && operation.v3.is_none()",
        "ContractOperation::new(Some(key), None)",
    ] {
        assert!(!names_old_form(current), "{current}");
    }
}

const REPLAY: &str = "src/bin/noctium-replay.rs";
const OFFLINE: &str = "fn offline_parameters() -> &'static ledger::structure::LedgerParameters {\n    &ledger::structure::INITIAL_PARAMETERS\n}";

fn product_matches(path: &Path, source: &str, words: &[&str]) -> Vec<String> {
    let mut permit = path == Path::new(REPLAY);
    let mut found = Vec::new();
    for (number, line) in split_tests(source).0 {
        if !words.iter().any(|word| line.contains(word)) {
            continue;
        }
        if permit && number >= 2 && source.lines().skip(number - 2).take(3).eq(OFFLINE.lines()) {
            permit = false;
            continue;
        }
        found.push(format!("{}:{number}: {line}", path.display()));
    }
    found
}

#[test]
fn only_one_default_in_the_offline_replay_function_is_allowed() {
    let replay = Path::new(REPLAY);
    let source = fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(replay)).unwrap();
    assert_eq!(source.matches(OFFLINE).count(), 1);
    assert!(product_matches(replay, OFFLINE, &BUILT_IN).is_empty());
    let twice = format!("{OFFLINE}\n{OFFLINE}");
    let outside = "fn other() { let _ = &ledger::structure::INITIAL_PARAMETERS; }";
    for (file, text) in [
        (REPLAY, twice.as_str()),
        ("src/bin/other.rs", OFFLINE),
        (REPLAY, outside),
        ("src/bin/noctium-replay/hosted.rs", OFFLINE),
    ] {
        assert_eq!(product_matches(Path::new(file), text, &BUILT_IN).len(), 1);
    }
}

/// Every line of the runtime that a user runs and that names one of these words.
fn product_lines_with(words: &[&str]) -> Vec<String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let sources: Vec<_> = ["src", "web/src"]
        .iter()
        .flat_map(|directory| rust_files(&root.join(directory)))
        .collect();
    let test_modules = test_modules(&sources);
    let (mut found, mut product_files) = (Vec::new(), 0);
    for (path, source) in &sources {
        if only_tests_compile(path, &test_modules) {
            continue;
        }
        product_files += 1;
        found.extend(product_matches(
            path.strip_prefix(root).unwrap(),
            source,
            words,
        ));
    }
    assert!(product_files > 20, "only {product_files} files were read");
    found
}

#[test]
fn the_runtime_takes_ledger_parameters_from_the_chain() {
    let found = product_lines_with(&BUILT_IN);
    assert!(
        found.is_empty(),
        "use the parameters of the ledger state:\n{}",
        found.join("\n")
    );
}

#[test]
fn the_runtime_names_only_the_current_target() {
    let found = product_lines_with(&["midnight-ledger-9", "ledger-v9", "zkir-3"]);
    assert!(
        found.is_empty(),
        "take the target from the profile module:\n{}",
        found.join("\n")
    );
}

#[test]
fn a_constant_after_or_beside_tests_is_product_code() {
    let source = "\
use a::b;
#[cfg(test)]
mod replay;
#[cfg(test)]
use a::INITIAL;
#[cfg(test)]
#[path = \"x.rs\"]
mod other;
#[cfg(test)]
mod tests {
    #[cfg(feature = \"localnet\")]
    mod inner;
    include!(\"a/shared.rs\");
    fn unused() {
        INITIAL
    }
}
fn product() {
    #[cfg(test)]
    skipped();
    INITIAL
}";
    let (product, modules) = split_tests(source);
    assert_eq!(modules, ["replay", "other", "inner", "shared"]);
    assert_eq!(
        product.iter().map(|line| line.0).collect::<Vec<_>>(),
        [1, 18, 21, 22]
    );
}
