# Noctium Verify, Fix, and Merge

Use [verify-fix-merge](../../.agents/skills/verify-fix-merge/SKILL.md) for one PR. The Orchestrator delegates the read-only verification step, routes any fixes to an Implementer, and merges the verified head within its grant. Start from trusted canonical main.

```text
Use verify-fix-merge on Noctium PR <URL>.
Check the linked ticket, review the diff, and verify the evidence.
Prepare bounded fixes locally if needed and return the verified handoff
or the next action needed. Publish or merge only if I authorize it.
```
