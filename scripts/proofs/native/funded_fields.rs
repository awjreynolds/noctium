// This runs inside each proof owner. No transcript, opening or checker output
// crosses the owner protocol. Cargo runs the test inside the disposable harness.
fn check_funded_mint_fields(
    index: usize,
    draft: &noctium_runtime::proof::CompositionDraft,
    call: &noctium_runtime::assembly::CheckedNativeCall<'_>,
    offer: &noctium_runtime::assembly::CompositionOffer,
    costs: &onchain_runtime::cost_model::CostModel,
) -> anyhow::Result<()> {
    use std::process::{Command, Stdio};

    let checker = std::env::var_os("NOCTIUM_MINT_FIELD_CHECKER").ok_or_else(|| {
        anyhow::anyhow!(
            "missing input: set NOCTIUM_MINT_FIELD_CHECKER to scripts/proofs/check-owner-mint-fields.py"
        )
    })?;
    let [caller, mint] = draft.calls() else {
        anyhow::bail!("expected a funded claimMint and mint pair");
    };
    let target = linked_mint_target(caller, mint)?;
    let linked = draft
        .calls()
        .get(index)
        .ok_or_else(|| anyhow::anyhow!("missing funded mint slot"))?;
    anyhow::ensure!(
        linked.address == call.initial_context.address
            && linked.entry_point == call.entry_point
            && linked.communication_commitment == offer.commitment(),
        "unexpected funded mint call"
    );
    let parent = draft.binding_commitment();
    let statement = linked.public_inputs(parent)?;
    let execution = call.execution;
    let case = LinkedMintCase {
        index,
        target,
        instructions: call.circuit.instructions.len(),
        preimage: &execution.preimage,
        guaranteed: execution.guaranteed.as_ref(),
        fallible: execution.fallible.as_ref(),
        address: &linked.address.0.0,
        entry_point: &linked.entry_point.0,
        parent,
        costs,
        binding: *statement
            .first()
            .ok_or_else(|| anyhow::anyhow!("missing funded binding"))?,
        commitment: offer.commitment(),
        opening: call.communication_commitment_rand,
        statement: &statement,
        skips: &execution.activity_schedule,
    };
    with_private_mint_directory(|directory| {
        let filename = case.check_and_write(Some(directory))?;
        let mut command = Command::new(checker);
        command.env_clear();
        for key in [
            "PATH",
            "HOME",
            "TMPDIR",
            "NOCTIUM_MINT_FIELD_DIR",
            "NOCTIUM_MINT_FIELD_ORACLE",
            "ELAN_HOME",
        ] {
            if let Some(value) = std::env::var_os(key) {
                command.env(key, value);
            }
        }
        let status = command
            .arg(directory.join(filename))
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()?;
        anyhow::ensure!(status.success(), "funded mint field check failed");
        Ok(())
    })
}

#[cfg(unix)]
fn with_private_mint_directory(
    check: impl FnOnce(&std::path::Path) -> anyhow::Result<()>,
) -> anyhow::Result<()> {
    use std::{fs, os::unix::fs::DirBuilderExt, path::Path};

    struct Scratch<'a>(Option<&'a Path>);
    impl Drop for Scratch<'_> {
        fn drop(&mut self) {
            if let Some(path) = self.0 {
                let _ = fs::remove_dir_all(path);
            }
        }
    }

    let path = std::env::current_dir()?.join(format!("mint-owner-{:032x}", rand::random::<u128>()));
    fs::DirBuilder::new().mode(0o700).create(&path)?;
    let mut scratch = Scratch(Some(&path));
    let result = check(&path);
    fs::remove_dir_all(&path)?;
    scratch.0 = None;
    result
}

#[cfg(not(unix))]
fn with_private_mint_directory(
    _check: impl FnOnce(&std::path::Path) -> anyhow::Result<()>,
) -> anyhow::Result<()> {
    anyhow::bail!("funded field replay requires a private Unix directory")
}
