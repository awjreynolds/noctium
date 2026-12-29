# Noctium Orchestrator

The maintainer coordinates [PR review](pr-verifier-fixer.md) and keeps [Implementers](implementer.md) supplied with ready issues. Complete the [startup checkup](setup.md#startup-checkup) before starting this role.

## Goal and loop

Open the trusted checkout within the approved scope. Follow [Start the goal and loop](setup.md#start-the-goal-and-loop) with this objective. Add a roadmap issue link to focus the pass.

```text
Review the Noctium backlog.
Check the PR queue first. Own handed-off PRs through review, scoped fixes,
authorized merge, and linked-issue closure. Put the critical path first.
Refill the ready queue in every pass. Report any shortfall or blocker that
needs the maintainer.
```

For approved recurring work, check the PR queue every 15 minutes. Check the ready queue and the comments on reserved issues at least hourly. The Orchestrator verifies readiness, records native dependencies, and replenishes the shared queue within the approved write grant.

## Deliveries

Each ready issue is one [delivery](issue-tracker.md#review-and-claim-implementation-issues).

- Label a delivery `critical path` when the current milestone cannot finish before it. It gets the first build, Docker window, review and merge.
- Never let two deliveries own the same file. When both must change it, write their order on both issues before they start.
- Refill within the approved scope and limits. Use GitHub assignees for ownership and readiness labels to find candidates. Count an issue only when the [readiness rules](issue-tracker.md#review-and-claim-implementation-issues) are satisfied.
- Reserve an issue for one worker with an `owner:` label. Keep at least six eligible `owner: dot` issues when the roadmap has them, and none that needs Docker. Dot is the maintainer's ChatGPT agent and works only through GitHub.
- When a provider's allowance runs out, give the outcome to another worker, who continues from the last commit. An author never reviews their own work.
- Measure the open steps on the critical path, the hours from finished to merged on `main`, and the milestones shown from end to end. Do not count pull requests, tickets or busy workers.
