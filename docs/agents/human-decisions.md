# Human decisions in the Noctium factory

The maintainer sets product direction and delegates delivery. The Chief of Staff is the point of contact for decisions and owns PRs from handoff through closure. Token Mules work from the shared ready queue. One person may hold several approval roles.

| When | Who decides | What to record |
| --- | --- | --- |
| Set or materially change the goal, priority, or acceptance criteria. | Product owner | The agreed outcome and boundaries on the roadmap or implementation issue. |
| Set a significant architecture, security, privacy, or assurance boundary. | Maintainer | The accepted decision, evidence and assumptions. Link [decision briefs](decision-brief.md) from the dependent issues. |
| Enable a new external capability, grant permissions, or expand the factory's operating scope. | Contributor or host owner for access, factory owner for the scope | The approved host, identity, actions and limits. Follow [external capability review](security-review.md#external-capabilities). Scheduled merges require approved write scope and a verified non-admin identity under the [merge grant](security-review.md#merge-authorization). |
| Take an irreversible action outside an existing grant, such as accepting external terms or deleting another contributor's work. | Owner of the affected account, work, or environment | The specific action, its consequences, and the scope of the approval. |
| Merge a protected factory change or another PR with required human approval. | Maintainer or the reviewer required by the repository rule | Approval for the exact head. Resolve any open material decision before merge. Apply owner review to proposed changes to factory instructions and protected configuration. Owner bypass remains a maintainer action. |
| Authorize a release or a production rollout. | Maintainer responsible for the release or network | Release approval for the exact revision, profiles, artifacts and advertised claims, with independent qualification evidence and remaining assumptions. Record rollout approval separately. Follow the [assurance roadmap](https://github.com/awjreynolds/noctium/issues/94) and [release verification strategy](../research/engineering-readiness.md#verification-strategy). |

## Routine delivery

The Chief of Staff checks readiness against the approved scope, reproducible acceptance checks and native dependencies. The Token Mule checks its own diff and evidence before handoff. Verify Fix Merge checks standards, ticket acceptance and required CI. It calls for independent review for a distinct high-risk boundary, disputed evidence, or a required assurance review. Within a standing grant, the Chief of Staff merges the verified head and checks ticket closure.

Link decisions blocking implementation as [issue prerequisites](issue-tracker.md#review-and-claim-implementation-issues). Recheck applicable approvals at the [merge gate](../../.agents/skills/verify-fix-merge/SKILL.md). The [assurance roadmap](https://github.com/awjreynolds/noctium/issues/94) holds the release qualification work. The current GitHub workflows run checks and collect evidence.

## Escalation

Route decisions through the Chief of Staff. Lead with the decision blocking the highest-value work. Give a recommendation with evidence, the consequence of waiting, and the affected issue or exact PR head. Group related decisions in one brief. Use the maintainer chat or update the existing issue or PR within your write scope. Follow the [private reporting route](../../SECURITY.md) for security reports. Record explicit acceptance before advancing the affected work. Reuse approvals within their recorded scope. Reopen a decision when new evidence materially changes the approved choice or risk. Keep independent work moving.
