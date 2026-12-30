# What a person decides

The maintainer sets product direction and delegates delivery. The [lead](orchestration.md) is the point of contact for decisions. One person may hold several approval roles.

| When | Who decides | What to record |
| --- | --- | --- |
| Set or materially change the goal, priority, or acceptance criteria. | Product owner | The agreed outcome and boundaries on the roadmap or implementation issue. |
| Set a significant architecture, security, privacy, or assurance boundary. | Maintainer | The accepted decision, evidence and assumptions. Link it from the dependent issues. |
| State or change what the rules of a contract mean. | Maintainer | The accepted rules, before a proof or a claim depends on them. |
| Publish a security finding, or spend money. | Maintainer | The exact text or amount. |
| Enable a new external capability, grant permissions, or expand the operating scope of the lead. | Contributor or host owner for access, maintainer for the scope | The approved host, identity, actions and limits. Follow [external capability review](security-review.md#external-capabilities). Scheduled writes require a verified login and [approved scope](security-review.md#write-authorization). |
| Take an irreversible action outside an existing grant, such as accepting external terms or deleting another contributor's work. | Owner of the affected account, work, or environment | The specific action, its consequences, and the scope of the approval. |
| Merge a change of agent instructions or protected configuration, or another PR with required human approval. | Maintainer or the reviewer required by the repository rule | Approval for the exact head. Resolve any open material decision before merge. Owner bypass remains a maintainer action. |
| Authorize a release or a production rollout. | Maintainer responsible for the release or network | Release approval for the exact revision, profiles, artifacts and advertised claims, with independent qualification evidence and remaining assumptions. Record rollout approval separately. No release is planned now, see the [roadmap](../ROADMAP.md). Follow the [release verification strategy](../research/engineering-readiness.md#verification-strategy). |

## Ask for a decision

Route decisions through the lead. Lead with the decision blocking the highest-value work. Give a recommendation with evidence, the consequence of waiting, and the affected issue or exact PR head. Group related decisions in one brief, in the order in which they depend on each other. Give each one an ID, and show the source location when the code makes the choice clearer. Follow the [private reporting route](../../SECURITY.md) for security reports.

Record each decision as proposed or explicitly accepted, with the wording or revision that was accepted. A response on one ID gives authority for that ID only. Unanswered IDs stay proposed. Record explicit acceptance before advancing the affected work. Link a decision that blocks work as a [prerequisite](issue-tracker.md#write-a-ticket) of the issue, and keep independent work moving. When a behavior or boundary is not specified, write the question and a proposed acceptance check in a linked `wayfinder` issue. Record an agreed design in `docs/designs/` when later tickets depend on it.

Reuse approvals within their recorded scope. When an accepted answer changes, revisit the decisions that depend on it. Reopen a decision when new evidence materially changes the approved choice or risk.
