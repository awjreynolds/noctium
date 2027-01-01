# Refresh local evidence

Start after merging the compiler and runtime work and freezing the source. Use a dedicated clean checkout. The command commits checked outputs locally, one step at a time. Keep edits and other builds out of this checkout until the command stops.

Run `python3 -B scripts/refresh-evidence.py --plan` for the order, checkpoint decisions, missing inputs and known historical times. This reads files without running producers or creating a checkpoint. A dash means no measurement. Some measurements cover several steps. The plan marks downstream work as conditional until the producer finishes.

Run `python3 -B scripts/refresh-evidence.py --base REV` to start or resume. Choose the last reviewed source commit before your changes. The default compares against the merge base with local `main`. Supply an earlier revision if the changes already reached main.

Before scheduling any producer, the local refresh runs `scripts/native_preflight.py`. For a focused run, source `scripts/noctium-dev-env.sh`, put ast-grep on PATH and run `python3 -B scripts/native_preflight.py --changed tests/BooleanGates.lean`. Use `--base REV` instead to include committed, staged, unstaged and new files. The check uses the native row recipes and runtime suite registry. Shared compiler or runtime changes select broadly.

The check emits into a disposable tree and runs affected native row checks, plain and emitted suites, and eligible unignored fixture tests from keyed and proof suites. A stale fixture fails even if the tests pass on fresh bytes. Run `python3 -B scripts/replay-native-220.py committed --update` and review the diff before retrying. The PairWitness check compares reviewed bundle pins. Shared live modules and proof origins get source checks. None of these checks establishes a new bundle digest or ledger result.

The final table of a refresh reports PASS, SKIP, REVIEW, FAILED, BLOCKED or NOT_RUN. Every result except PASS and SKIP returns a nonzero exit status. Independent branches continue when a prerequisite fails elsewhere.

A `not_run` reason in the graph records a decision not to run a step. The step then gives order only. Later steps run, and each of their results, progress lines and checkpoints names the check that stays open. The command never records such a step as passed, and refuses a checkpoint in its name. The KEEP review lists its records and dependents under `open`, and an approval has to repeat that list unchanged.

## Check a change before the refresh

`--touched BASE` compares the checkout with the merge base of BASE, new files included. It prints each step that a change reaches, the last measured time, what happens to it here and which file reaches it, then every affected pin with its state. Then it runs the shortest of these steps, those for the whole repository last, that fit in `--limit` seconds together, 300 by default, with every earlier step whose tools or products they use. In doubt a step uses them. A step whose producer did not pass does not start, and nothing starts after the limit. A step that needs a ledger, a measurement, a missing input or more time stays with the refresh, and the table says so. `--list` runs nothing. `--step NAME` runs one step without a limit. Commit first. A checkout with edits is refused, because a step can write into the same files. A step may not change what an earlier one wrote. A pass here renews no record. It can only renew the pins of its step, see below. Exit status 78 means that a reader has to look at a difference.

The scan of names is a lower bound. "Not reached" is advice for the author and no reason to keep evidence. A change of the toolchain, a lock file, a profile, a workflow, a runner, the graph or its programs reaches everything, and so does a file that is gone or that no rule covers. `full_reason` in `scripts/evidence_touch.py` holds this rule for the steps and for the test map.

`--dry` starts every step without its work. It checks the graph, the programs that the driver starts, tools, images, parameters, named inputs and their digests, the pinned Compact tools and local helpers, declared outputs and products, their order, the writes that the sandbox allows, kept records without an owner, undeclared reads of HEAD, and all pins. FAULT has to be repaired before a refresh. STOP names a known review, a missing input or an open pin. It cannot see a fault that depends on fresh bytes, such as a new proof export or ledger receipt. The outputs of R16-pending and R16-site, four of R5, and one each of R9d-Private-claim and R12 have no such check, and neither has the clean tree of R6-a4.

`scripts/evidence_pins.py` is the one reader of pins, also for the SDK replay (`--sdk`). It reads each digest in the programs that a step reaches, in `docs/review/core/sources.json` and in the two catalogues of reviewed pins, and compares it with the present and all earlier versions of the tracked files. Two kinds stay outside. Digests in recorded results describe an earlier run and belong to the open list as whole records. A digest that no version of a tracked file ever had, such as an export, an emission or a package, is only counted. An edit that turns a digest without a path beside it into such a value is not seen here. The step itself refuses it.

A pin that does not fit appears in `docs/compatibility/pending-evidence.json` as `pin:HOLDER#PATH@DIGEST` with the step that renews it. `pending_evidence.py` refuses a stale pin that is not listed. The workflow Evidence pins runs it on every pull request, also when only text changed.

A new digest alone renews nothing. A pin that changed since the base, was added or was removed needs a passed run of its step, or stays open. After the review, commit the digest, run the step with `--touched HEAD --step NAME` or in a refresh, and record it with `python3 -B scripts/pending_evidence.py --renew NAME`. The command requires the log of the pass and the same pins and pinned files as at that commit, and writes `docs/compatibility/pin-runs.json`. Then `--base REV --hold REASON` takes the entry off the list. Without a recorded run the same command keeps the pin open. A table with a malformed digest, a repeated key or a path that never existed cannot be open. A pin that leaves together with its file also needs a run or stays open.

A step is open when the compiler, the runtime, its commands or a program that they start changed since the base. A Cargo example that they name counts as such a program, and so does a program that is gone. A run counts only if its commit has the last change of these inputs. So a record that one branch renews is open again when a merge brings a newer source from another branch, also when no run was recorded. The same list then has the entry `run:STEP`, and the check prints how many records stand behind it. These records keep the word "reviewed" and are still not current: no accepted row can credit one, and a page that links to one carries the notice. `--hold REASON` writes the entry. After a passed run, `--renew STEP` and the same `--hold` command remove it. A changed helper that a program imports, and a change in the common first part of the driver, do not open a step.

A record of the base that is still on disk needs an owner in `scripts/evidence-graph.json` or `scripts/evidence-keep.json`. To remove a record, delete its file too. An accepted row can cite only a record that the list names as reviewed, under exactly that path.

The digest of an open record shows that nobody edited the retained result of a run while it is open. Three lists that many changes edit by hand have no digest, `SHARED` in `scripts/pending_evidence.py`. They are always open and can never be reviewed or credited, so a digest would protect nothing there and two changes would always conflict.

## A run on GitHub

A step in `STEPS` of [evidence_hosted.py](../../scripts/evidence_hosted.py) can also be closed by a [long check](long-checks.md). These are R9d-Bounded with the suite `bounded-network`, R6-core with `core-promises`, R6-i0 with `scalar-review` and R6-i with `scalar-replay`. `python3 -B scripts/pending_evidence.py --renew STEP --run NUMBER` takes a run only if all of this holds:

- GitHub names it as a passed run of `long-checks.yml` for this suite, started by hand in this repository.
- The tested commit and the commit of the workflow are on a branch of the repository and in the history of the checkout.
- The artifact that the command downloads has the digest that GitHub names. After three days the artifact is gone and the log of the job still names the digest.
- The commands of the suite are the present ones. The digests of contracts, circuits, plans, compiler and node in the record fit this checkout.
- No input changed since the tested commit: the compiler, the runtime, and each program, contract and test that the commands reach.

A run does not read a source. An entry with the reason `held source awaits reading` stays open, and a pin that does not fit its file refuses the renewal.

The artifact stays in `docs/compatibility/hosted-runs/`. Each later check reads it again without a network. After a change of an input the step counts as open again, and none of its records can be credited. What that means for a check depends on its target:

- For a pull request into `main`, and for `--base origin/main`, it is a fault. Run the suite again, or list the step as open with a reason.
- For `next` and for a local check it is no fault. The program prints one line: since which commit the step counts as open again, and the first changed input. A renewed pin of the step waits for the same run. `--hold` writes no entry for it.

These faults are red for every target, also when an input changed or the step is listed as open: other bytes, a run that GitHub does not name, another suite, a commit outside the history, a changed receipt, and a changed function `join` or `record`, which made the record. Without a new run, remove the row from `pin-runs.json` and list the step as open.

The rest of the program that checks the record may change. Its present version runs again each time on the kept artifact, as long as no input changed. `refresh-evidence.py` skips a step only while its hosted run fits the present inputs. A page that links a receipt of a hosted run names the tested commit, or has the notice of open evidence.

With `--base`, the check asks GitHub again about each run that the base does not have. So a file that somebody wrote by hand is refused: GitHub knows no such run, or names another digest. Without `--base` the check cannot see that. It also cannot stop a person who may push and who runs a changed workflow or a changed `long-checks.py`. Look at the commit of the workflow. The lists of reviewed pins (`record_pins.py`, `reviewed-inputs.json`, `reviewed-emissions.json`) do not open the step again, because other steps change them too.

## What a person has to look at

The check finds mistakes. It cannot stop a deliberate change, because it runs inside the pull request that it judges. Look at these points before a merge:

- **A receipt.** A changed `pin-runs.json` or `pin-passes` file says that a run passed. The check compares the two files with each other and with the commit. It never sees the log. Ask for the log or repeat the step.
- **A move to "reviewed".** An entry that leaves the open list, or a new digest under `reviewed`, shows no run. Ask which run and which reader stand behind it.
- **The check itself.** A pull request can change the workflow, `scripts/required-checks.py` or a program that they start, and is then judged by its own version. Read every such change. The program of the base branch, run on the changed files, would still be started by a workflow of the pull request, so it is no protection alone.
- **A gate of the SDK.** This check reads which records a gate cites, not their digests. `tests/test_sdk_gate_records.py` compares the digests.
- **The base.** The program trusts the revision after `--base`. The workflow gives the first parent of the merge. A local result with another base says nothing about the pull request.

## Local requirements

Use the development environment, Python 3.11 or later, verified proof parameters under `build/verified-params`, pinned Compact tools, installed SDK and observer dependencies, and the pinned local Docker images. The runner looks for `heavy.py` and `ledger.py` in the main checkout's .lake directory. The private deployment step checks two local helper digests before use, `claim-ledger.py` and `machine-paths.py`. The runner builds `audit_claim_deployment` and `claim_initialization` together from the clean checkout in a fresh Cargo target. No public network, hosted qualification, package publication or paused host run belongs to this command.

The scheduler starts the next ready step as soon as one ends, the longest remaining chain first. It checks free space before each start. It requests at most five heavy slots with 70 GiB free, one with 60 to less than 70 GiB, and none below 60 GiB. At most two ledger jobs run, each with its own port and ledger slot. No step reads `LEDGER_PORT`, so the graph names the port that its commands really use, and two steps on one port never overlap.

A step overlaps others only when the graph gives it an `overlap` list, which someone wrote after reading its commands. The list names what it shares: `tree` for a clean Git tree or a fixed HEAD, `cargo` for `runtime/target`, `native-220` for that state directory. Two steps stay apart when they share a target, state directory or port, when one needs the tree and the other writes a tracked file, or when a program that one calls names an output of the other. A step without the list, with `exclusive` or with `measures` runs alone. `compares` marks a step that reads its record and never writes it. It fails when the record changed, also without `sandbox-exec`.

The system enforces the list. A step that may overlap runs under `sandbox-exec`, which refuses writes to sources, to every output of another step and to an undeclared shared directory, and refuses reads of an output that another step may be writing. Without `sandbox-exec` every step runs alone. A wrapper serialises `lake build`. Another records each Git command that depends on the whole tree or on HEAD, and the step fails if a writer ran at the same time. An undeclared changed file or a commit from outside the scheduler fails every step that was running.

Set `NOCTIUM_REFRESH_QUIET=1` only in the checkout that heavy.py exempts from its QUIET file. The scheduler then holds back other heavy jobs while a `measures` step runs.

The plan names required environment variables. Supply absolute paths for files and directories. Provide reviewed digests independently of the producer. Use a loopback proof server and a dedicated test Chrome executable. Cross-builder checks require separately produced inputs. An unsigned first pass, a missing review, mismatched pins or an absent second build never counts as acceptance. Review changed matrix and SDK pins before continuing. The command does not sign reviews.

## Resume and audit

Look under `build/experiments/evidence-refresh` for private step directories, logs, completed JSON checkpoints and .current links. Keep these files local. A checkpoint binds source, step definition, named external inputs, upstream outputs, checked products and the log. On a failed command, look under the attempt's partial directory for copies of declared changes. Inspect any undeclared edits before resuming. A .pending marker means a ledger job might have submitted a transaction. Check the log and disposable ledger, reconcile any broadcast and clean up the owned stack before clearing that marker. Never clear an unresolved marker to force a retry.

Set NOCTIUM_REFRESH_SESSION to one name for one refresh. A resume under the same name skips a passed step, ledger and review steps included, when no source, external input, upstream output, record, digest of a record, product, build tool or log changed. The commits of the scheduler contain declared outputs only, so they repeat no step. Without a name, ledger and review steps run on every resume. Another name starts everything again. Any changed source file runs every step again, because R4 runs the tests of the whole repository and a live receipt names the commit that it ran on.

R9b prepares bundles and programs once. Each worker starts a private node and relay, then records fresh runs in its own scratch directory. The helper and indexer share one worker in dependency order. A failed receipt retires its node. Other runs continue, and any failure blocks the step. The driver prints results in recipe order and checks one exact line per receipt before writing pins.

Set `NOCTIUM_LIVE_WORKERS` to 1 through 4 to override the Docker memory budget. The default reserves 3 GiB for the indexer and other services, then allows one worker per 2 GiB, with a minimum of one and a maximum of four. The group locks loopback port pairs from 46420 through 46427 as needed. One worker holds one slot from `ledger.py`. Larger groups hold both slots for the full run.

R9c compares 24 circuits and plans and checks both payment legs, partial controls and refusals. R11 switches only the cited evidence paths after a verified v2 result. Earlier results stay in the history. Native rows require a separate reviewed replay for acceptance. A finalized call of a cited program gives no feature credit. The development node's own ledger version and the runtime target stay separate.

A ledger step writes the digests of its own records to scripts/record-pins, in one file for each step. The step checks the new records first and writes records and digests together. Later checks read the digests from there. Digests of reviewed models, policies and upstream files stay in code and change only after a review.

## Review and completion

Exclusive R4 uses twelve jobs for the Lean sweep. Other sweeps default to four. R4 reruns the full Lean, Rust library, native client, project and guide checks after the first artifact builds. R5 needs an independent review of both emitted and retained SDK bindings against the built worker and graph digests. Check the SDK source pins and each registration trace before R6-i, the map fixture before R9d-Counters, and both policy candidates before R6-f. R6-j checks the reviewed proof pins. R11-pins needs the reviewed matrix digest after the feature update. A failed comparison stops its branch. Review the changed inputs, commit any approved pin changes locally and resume. A check which compares a retained file supplies no new evidence for changed bytes.

R6-a5 saves the source comparison candidate in `R6-a5.current/review`. R9d-deployment runs the live deployment and all three audits in a named session, then exits 78 with `review-pins/request.json` in the attempt folder. An independent reader checks the candidate, the public constructor and the exact run and audit digests in the request. On approval the reader places the exact candidate bytes in `review-pins/ledger.json` and writes `review-pins/approval.json` last, with exactly `decision` set to `approved`, `reviewer` set to their name and `requestSha256` set to the lowercase SHA-256 of the request bytes. The name records attribution without a signature. Resume with the same session and inputs. The scheduler checks the reviewed run without starting another ledger. R9d-Private-claim waits for this pass because the replay checks the reviewed ledger against the current record.

For R15, read the matrix named by the current attempt's `review-pins/request.json`. Write the reviewed rows to the TSV at `NATIVE_REVIEWS`. Publish `$NATIVE_REVIEWS.complete` last, by renaming a temporary file. Its single line holds the lowercase SHA-256 of the exact request file, one space, the lowercase SHA-256 of the finished TSV and a newline. A stale or incomplete pair leaves the step waiting for review. Set `NOCTIUM_WAIT_FOR_NATIVE_REVIEW=1` to wait up to four hours.

R16-review covers every entry in scripts/evidence-keep.json, including the inputs, pin owners and pages outside the writer lists. The reviewer checks the claim, source, use and affected references for each entry. For each generated record, inspect the named step log and whether the producer wrote fresh evidence or verified an unchanged file. Resolve missing runs before approval. The raw claim record stays in R9c-local scratch. The review step writes keep.json in its attempt directory. An independent reviewer supplies a copy with two additional fields, a nonempty reviewer name in `reviewer` and `"decision": "approved"`. Set KEEP_REVIEW to the absolute path of the reviewed file. The check requires the same revision and all 1,422 paths, roles, owners and SHA-256 digests. A name records attribution and provides no signature.

R16-quick uses a clean local clone with the published base as first parent and the reviewed head as second parent. It runs each shell step from the quick job even after a failure, then requires all steps to pass. The local setup needs Ruby with YAML, Python 3.12, Node 24, Rust 1.100.0, uv with 0.14.0 in its offline cache, locked dependencies and both historical Git objects. It checks the local tool versions and objects in place of remote installs and fetches. Inspect quick-01.log through quick-20.log and step.log. The final shared-run check needs both R14 browser records and the rebuilt R13 release manifest.
