# Refresh local evidence

Start after merging the compiler and runtime work and freezing the source. Use a dedicated clean checkout. The command commits checked outputs locally, one step at a time. Keep edits and other builds out of this checkout until the command stops.

Run `python3 -B scripts/refresh-evidence.py --plan` for the order, checkpoint decisions, missing inputs and known historical times. This reads files without running producers or creating a checkpoint. A dash means no measurement. Some measurements cover several steps. The plan marks downstream work as conditional until the producer finishes.

Run `python3 -B scripts/refresh-evidence.py` to start or resume. The final table reports PASS, SKIP, REVIEW, FAILED, BLOCKED or NOT_RUN. Every result except PASS and SKIP returns a nonzero exit status. Independent branches continue when a prerequisite fails elsewhere.

A `not_run` reason in the graph records a decision not to run a step. The step then gives order only. Later steps run, and each of their results, progress lines and checkpoints names the check that stays open. The command never records such a step as passed, and refuses a checkpoint in its name. The KEEP review lists its records and dependents under `open`, and an approval has to repeat that list unchanged.

## Local requirements

Use the development environment, Python 3.11 or later, verified proof parameters under `build/verified-params`, pinned Compact tools, installed SDK and observer dependencies, and the pinned local Docker images. The runner looks for `heavy.py` and `ledger.py` in the main checkout's .lake directory. The private deployment step checks three local helper digests before use. No public network, hosted qualification, package publication or paused host run belongs to this command.

The scheduler starts the next ready step as soon as one ends, the longest remaining chain first. It checks free space before each start. It requests at most five heavy slots with 70 GiB free, one with 60 to less than 70 GiB, and none below 60 GiB. At most two ledger jobs run, each with its own port and ledger slot. No step reads `LEDGER_PORT`, so the graph names the port that its commands really use, and two steps on one port never overlap.

A step overlaps others only when the graph gives it an `overlap` list, which someone wrote after reading its commands. The list names what it shares: `tree` for a clean Git tree or a fixed HEAD, `cargo` for `runtime/target`, `native-220` for that state directory. Two steps stay apart when they share a target, state directory or port, when one needs the tree and the other writes a tracked file, or when a program that one calls names an output of the other. A step without the list, with `exclusive` or with `measures` runs alone. `compares` marks a step that reads its record and never writes it.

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

R4 reruns the full Lean, Rust library, native client, project and guide checks after the first artifact builds. R5 needs an independent review of both emitted and retained SDK bindings against the built worker and graph digests. Check the SDK source pins and each registration trace before R6-i, the map fixture before R9d-Counters, and both policy candidates before R6-f. R6-j checks the reviewed proof pins. R11-pins needs the reviewed matrix digest after the feature update. A failed comparison stops its branch. Review the changed inputs, commit any approved pin changes locally and resume. A check which compares a retained file supplies no new evidence for changed bytes.

R16-review covers every entry in scripts/evidence-keep.json, including the inputs, pin owners and pages outside the writer lists. The reviewer checks the claim, source, use and affected references for each entry. For each generated record, inspect the named step log and whether the producer wrote fresh evidence or verified an unchanged file. Resolve missing runs before approval. The raw claim record stays in R9c-local scratch. The review step writes keep.json in its attempt directory. An independent reviewer supplies a copy with two additional fields, a nonempty reviewer name in `reviewer` and `"decision": "approved"`. Set KEEP_REVIEW to the absolute path of the reviewed file. The check requires the same revision and all 1,335 paths, roles, owners and SHA-256 digests. A name records attribution and provides no signature.

R16-quick uses a clean local clone with the published base as first parent and the reviewed head as second parent. It runs each shell step from the quick job even after a failure, then requires all steps to pass. The local setup needs Ruby with YAML, Python 3.12, Node 24, Rust 1.100.0, uv with 0.14.0 in its offline cache, locked dependencies and both historical Git objects. It checks the local tool versions and objects in place of remote installs and fetches. Inspect quick-01.log through quick-20.log and step.log. The final shared-run check needs both R14 browser records and the rebuilt R13 release manifest.
