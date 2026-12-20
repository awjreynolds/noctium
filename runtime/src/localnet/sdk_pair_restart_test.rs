use crate::client::{ObservedReceipt, SubmissionAttempt};
use crate::lifecycle::Phase;

#[derive(serde::Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct PairResume {
    attempt: String,
    immutable: String,
    context: Json,
}

fn journal_root() -> anyhow::Result<PathBuf> {
    let root = PathBuf::from(env::var("NOCTIUM_SDK_PAIR_JOURNAL")?);
    ensure!(
        root.is_absolute() && fs::canonicalize(&root)? == root,
        "invalid pair journal path"
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        ensure!(
            fs::metadata(&root)?.permissions().mode() & 0o077 == 0,
            "pair journal is not private"
        );
    }
    Ok(root)
}

async fn finalize_journaled_pair(
    funded: &FundedLedgerTest,
    intent: &crate::proof::ProvedNativeIntent,
    mut runtime: crate::host::Runtime,
    attempt_id: &str,
) -> anyhow::Result<(BoundTransaction, FinalizedReceipt)> {
    use crate::{
        client::Submission,
        funding::{FeePolicy, UnsealedTransaction},
    };
    let root = journal_root()?;
    let store = PairJournal::open(&root, PairCas::Acknowledge)?;
    store.check_private(false)?;
    let policy = &funded.node.policy;
    let funding = DevelopmentFunding::new(
        &funded.node,
        &funded.dust,
        &funded.dust_parameters,
        FeePolicy {
            max_dust: policy.max_dust,
            margin_blocks: 3,
            max_spends: 8,
        },
        StdRng::from_entropy(),
    );
    let signer = ExplicitSeal::new(
        |_: &UnsealedTransaction, candidate: &NetworkPolicy| candidate == policy,
        StdRng::from_entropy(),
    );
    let bound =
        BoundTransaction::prepare(intent, policy.clone(), &funded.node, &funding, &signer).await?;
    let context = runtime.recovery_context()?;
    let mut attempt = SubmissionAttempt::new_composed_callee(bound, attempt_id, &mut runtime)?;
    let resume = PairResume {
        attempt: attempt_id.to_owned(),
        immutable: attempt.record().immutable_digest()?,
        context,
    };
    let mut options = fs::OpenOptions::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let mut file = options
        .create_new(true)
        .write(true)
        .open(root.join("resume.json"))?;
    serde_json::to_writer(&mut file, &resume)?;
    file.sync_all()?;
    ensure!(
        attempt
            .submit_once(&mut runtime, &funded.node, &store)
            .await?
            == Submission::Broadcast,
        "pair submission was not acknowledged"
    );
    let deadline = std::time::Instant::now() + Duration::from_secs(90);
    loop {
        match attempt
            .observe_once(&mut runtime, &funded.node, &store)
            .await?
        {
            Some(ObservedReceipt::Full(receipt)) => {
                ensure!(
                    attempt.phase()? == Phase::AwaitingCas && store.exchanges() == 0,
                    "early callee exchange"
                );
                store.check_private(false)?;
                return Ok((attempt.transaction(), receipt));
            }
            Some(ObservedReceipt::Partial(_)) => anyhow::bail!("partial pair receipt"),
            None => {
                ensure!(std::time::Instant::now() < deadline, "pair receipt timeout");
                std::thread::sleep(Duration::from_millis(500));
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PairRestart {
    DropCas,
    KillCas,
    Commit,
    Terminal,
}

impl PairRestart {
    fn parse(stage: &str) -> anyhow::Result<Self> {
        match stage {
            "drop-cas" => Ok(Self::DropCas),
            "kill-cas" => Ok(Self::KillCas),
            "commit" => Ok(Self::Commit),
            "terminal" => Ok(Self::Terminal),
            _ => anyhow::bail!("unknown restart boundary"),
        }
    }

    fn cas(self) -> PairCas {
        match self {
            Self::DropCas => PairCas::DropReply,
            Self::KillCas => PairCas::AwaitKill,
            Self::Commit | Self::Terminal => PairCas::Acknowledge,
        }
    }

    fn private_committed_before(self) -> bool {
        matches!(self, Self::Commit | Self::Terminal)
    }

    fn check_before(self, phase: Phase) -> anyhow::Result<()> {
        let expected = if self == Self::Terminal {
            Phase::Committed
        } else {
            Phase::AwaitingCas
        };
        ensure!(phase == expected, "unexpected recovered pair phase");
        Ok(())
    }

    fn check_after(self, phase: Phase, exchanges: usize) -> anyhow::Result<()> {
        ensure!(
            self != Self::KillCas,
            "pair process survived the CAS kill stage"
        );
        let expected = if self == Self::DropCas {
            Phase::AwaitingCas
        } else {
            Phase::Committed
        };
        ensure!(
            phase == expected && exchanges == usize::from(self != Self::Terminal),
            "unexpected callee exchanges or terminal state"
        );
        Ok(())
    }
}

#[test]
fn verify_pair_restart_schedule() {
    for (name, cas, private_committed, before, after) in [
        (
            "drop-cas",
            PairCas::DropReply,
            false,
            Phase::AwaitingCas,
            Some((Phase::AwaitingCas, 1)),
        ),
        (
            "kill-cas",
            PairCas::AwaitKill,
            false,
            Phase::AwaitingCas,
            None,
        ),
        (
            "commit",
            PairCas::Acknowledge,
            true,
            Phase::AwaitingCas,
            Some((Phase::Committed, 1)),
        ),
        (
            "terminal",
            PairCas::Acknowledge,
            true,
            Phase::Committed,
            Some((Phase::Committed, 0)),
        ),
    ] {
        let stage = PairRestart::parse(name).unwrap();
        assert_eq!(stage.cas(), cas);
        assert_eq!(stage.private_committed_before(), private_committed);
        for phase in [
            Phase::Submitted,
            Phase::AwaitingCas,
            Phase::Conflicted,
            Phase::Committed,
        ] {
            assert_eq!(stage.check_before(phase).is_ok(), phase == before);
            for n in 0..=2 {
                assert_eq!(
                    stage.check_after(phase, n).is_ok(),
                    after == Some((phase, n))
                );
            }
        }
    }
}

#[test]
#[ignore = "requires a funded composed pair and a private restart directory"]
fn sdk_pair_resume_callee() -> anyhow::Result<()> {
    use crate::client::Error as ClientError;
    block_on(async {
        let stage = PairRestart::parse(&env::var("NOCTIUM_SDK_PAIR_RESTART")?)?;
        let root = journal_root()?;
        let resume: PairResume = serde_json::from_slice(&fs::read(root.join("resume.json"))?)?;
        let store = PairJournal::open(&root, stage.cas())?;
        store.check_private(stage.private_committed_before())?;
        let mut attempt =
            SubmissionAttempt::recover_composed_callee(&store, &resume.attempt, &resume.immutable)
                .await?;
        stage.check_before(attempt.phase()?)?;
        let mut runtime = crate::native_client::restore_test_runtime(
            &serde_json::to_vec(&resume.context)?,
            &attempt,
        )?;
        ensure!(
            matches!(
                attempt.commit_private(&mut runtime, &store, 1).await,
                Err(ClientError::Receipt)
            ) && store.exchanges() == 0,
            "reloaded attempt committed before reobservation"
        );
        let endpoint = env::var("NOCTIUM_SDK_PAIR_DEPLOY_NODE")?;
        require_loopback(&endpoint)?;
        let node = Node::connect(
            &endpoint,
            NetworkPolicy {
                max_dust: 10u128.pow(22),
                ..fixture_policy()
            },
            Duration::from_secs(30),
            64 << 20,
            100_000,
        )?;
        ensure!(
            node.runtime_fingerprint() == (RUNTIME_CODE.into(), RUNTIME_METADATA.into()),
            "wrong pair network"
        );
        let Some(ObservedReceipt::Full(receipt)) =
            attempt.observe_once(&mut runtime, &node, &store).await?
        else {
            anyhow::bail!("missing complete pair receipt after restart");
        };
        let report: Json =
            serde_json::from_slice(&fs::read(env::var("NOCTIUM_SDK_PAIR_DEPLOY_EVIDENCE")?)?)?;
        check_public_inclusion(&report["call"], &receipt)?;
        let callee = &report["callee"];
        let address = callee["contractAddress"].as_str().context("callee")?;
        let bytes = receipt
            .secondary_states
            .get(address)
            .context("missing callee")?;
        ensure!(
            receipt.secondary_states.len() == 1
                && callee["contractStateSha256"] == artifacts::digest(bytes)
                && callee["contractStateBytes"] == bytes.len()
                && report["call"]["contractStateSha256"]
                    == artifacts::digest(&receipt.contract_state)
                && runtime.has_target(address, ARGUMENTS.entrypoint),
            "crossed journal recipient or state"
        );
        let outcome = attempt.commit_private(&mut runtime, &store, 2).await;
        stage.check_after(attempt.phase()?, store.exchanges())?;
        if stage == PairRestart::DropCas {
            ensure!(
                matches!(outcome, Err(ClientError::Persistence))
                    && runtime.public_status()["phase"] == "awaiting_cas",
                "expected lost private acknowledgement"
            );
        } else {
            let stored = outcome?;
            ensure!(
                stored.committed
                    && stored.revision == "r1"
                    && runtime.matches_cas(true, &stored.revision)
                    && stored.identity == *attempt.record().identity(),
                "wrong callee commit receipt"
            );
        }
        store.check_private(true)?;
        Ok(())
    })
}
