use noctium_runtime::{
    artifacts::{self, BundleError, Manifest, Role},
    circuit_keys::local_parameters,
    load_circuit,
};
use serde_json::json;
use std::path::Path;

fn parameters() -> artifacts::Result<impl transient_crypto::proofs::ParamsProverProvider> {
    local_parameters().map_err(|error| BundleError {
        code: "missing_parameters",
        message: format!("{error:#}"),
    })
}

fn circuit_rows(manifest: &Manifest, bundle: &Path) -> artifacts::Result<usize> {
    let unreadable = |reason: String| BundleError {
        code: "invalid_circuit",
        message: reason,
    };
    let entry = manifest
        .entries
        .iter()
        .find(|entry| entry.role == Role::Circuit)
        .ok_or_else(|| unreadable("the manifest names no circuit".into()))?;
    let bytes =
        std::fs::read(bundle.join(&entry.path)).map_err(|error| unreadable(error.to_string()))?;
    let circuit =
        load_circuit(bytes.as_slice()).map_err(|error| unreadable(format!("{error:#}")))?;
    Ok(circuit.model().rows())
}

fn run() -> artifacts::Result<serde_json::Value> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some(command @ ("assemble" | "assemble-without-prover-key")) if args.len() == 3 => {
            let recipe = artifacts::read_recipe(Path::new(&args[1]))?;
            let destination = Path::new(&args[2]);
            let artifacts::Assembled { manifest, size } = if command == "assemble" {
                artifacts::assemble(recipe, &parameters()?, destination)?
            } else {
                artifacts::assemble_without_prover_key(recipe, &parameters()?, destination)?
            };
            let digest = artifacts::digest(&artifacts::manifest_bytes(&manifest)?);
            let rows = circuit_rows(&manifest, destination)?;
            Ok(json!({"status":"assembled","manifestSha256":digest,"entries":manifest.entries.len(),"entry":size.entry,"k":size.k,"proverKeyBytes":size.prover_key_bytes,"rows":rows,"authenticated":false}))
        }
        Some("verify") if args.len() == 2 || args.len() == 3 => {
            let bundle = artifacts::verify(Path::new(&args[1]), args.get(2).map(String::as_str))?;
            bundle.check_keys(&parameters()?)?;
            let size = bundle.key_size()?;
            let digest = artifacts::digest(&artifacts::manifest_bytes(bundle.manifest())?);
            Ok(json!({"status":"verified","manifestSha256":digest,"entries":bundle.manifest().entries.len(),"entry":size.entry,"k":size.k,"proverKeyBytes":size.prover_key_bytes,"externalManifestDigestChecked":args.len()==3,"keysMadeFromCircuit":true,"semanticCorrespondenceProved":false}))
        }
        _ => Err(BundleError { code: "usage", message: "usage: noctium-bundle (assemble | assemble-without-prover-key) RECIPE.json NEW_DIRECTORY | verify DIRECTORY [TRUSTED_MANIFEST_SHA256]".into() }),
    }
}
fn main() {
    match run() {
        Ok(result) => println!("{result}"),
        Err(error) => {
            eprintln!("{}", json!({"status":"error","error":error}));
            std::process::exit(1);
        }
    }
}
