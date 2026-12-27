# Refresh local evidence

Start after merging the compiler and runtime work and freezing the source. Use a dedicated clean checkout. The command commits checked outputs locally, one step at a time. Keep edits and other builds out of this checkout until the command stops.

Run `python3 -B scripts/refresh-evidence.py --plan` for the order, checkpoint decisions, missing inputs and known historical times. This reads files without running producers or creating a checkpoint. A dash means no measurement. Some measurements cover several steps. The plan marks downstream work as conditional until the producer finishes.

Run `python3 -B scripts/refresh-evidence.py` to start or resume. The final table reports PASS, SKIP, REVIEW, FAILED or BLOCKED. Review and failure return a nonzero exit status. Independent branches continue when a prerequisite fails elsewhere.

## Local requirements

Use the development environment, Python 3.11 or later, verified proof parameters under `build/verified-params`, pinned Compact tools, installed SDK and observer dependencies, and the pinned local Docker images. The runner looks for `heavy.py` and `ledger.py` in the main checkout's .lake directory. The private deployment step checks three local helper digests before use. No public network, hosted qualification, package publication or paused host run belongs to this command.

The scheduler checks free space before each group. It requests at most three heavy slots with 70 GiB free, one with 60 to less than 70 GiB, and none below 60 GiB. Each ledger job also requests a ledger slot with its port. Tasks writing tracked files and ledger jobs run alone. Other independent steps share a group.

The plan names required environment variables. Supply absolute paths for files and directories. Provide reviewed digests independently of the producer. Use a loopback proof server and a dedicated test Chrome executable. Cross-builder checks require separately produced inputs. An unsigned first pass, a missing review, mismatched pins or an absent second build never counts as acceptance. Review changed matrix and SDK pins before continuing. The command does not sign reviews.

## Resume and audit

Look under `build/experiments/evidence-refresh` for private step directories, logs, completed JSON checkpoints and .current links. Keep these files local. A checkpoint binds source, step definition, named external inputs, upstream outputs, checked products and the log. On a failed command, look under the attempt's partial directory for copies of declared changes. Inspect any undeclared edits before resuming. A .pending marker means a ledger job might have submitted a transaction. Check the log and disposable ledger, reconcile any broadcast and clean up the owned stack before clearing that marker. Never clear an unresolved marker to force a retry.

Review steps recheck their inputs. Ledger steps recheck execution identity or run again. R9b prepares bundles and programs before starting isolated ledgers. An earlier receipt needs a matching local baseline, unchanged test binary and complete verified inputs. Extra-input runs start fresh. A reused receipt keeps its original compiler, date and transactions. The log names the original compiler for each reuse.

R9c compares 24 circuits and plans and checks both payment legs, partial controls and refusals. R11 switches only the cited evidence paths after a verified v2 result. Earlier results stay in the history. Native rows require a separate reviewed replay for acceptance. A finalized call of a cited program gives no feature credit. The development node's own ledger version and the runtime target stay separate.
