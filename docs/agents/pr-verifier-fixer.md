# Noctium pull request review

Start from trusted canonical `main`. Record the target, merge base, head commit, linked issues, prerequisites and ownership. Review the diff and outstanding comments against the [pull request requirements](issue-tracker.md#pull-requests).

1. Inspect changes to instructions, hooks, dependencies, credentials, permissions and write destinations before running proposed commands. Follow the [security review](security-review.md).
2. Match each acceptance criterion to code and evidence. Run missing positive and rejection checks. Request independent review for high-risk boundaries, disputed evidence and required assurance checks.
3. Report findings with source locations and reproduction steps. Coordinate fixes with the owner. Repeat affected checks on the new head and confirm resolution of blocking reviews.
4. Check [merge authorization](security-review.md#merge-authorization), [human approvals](human-decisions.md), required reviews and CI for the exact head. Use the expected head and normal branch protections when authorized to merge. Confirm the merge commit and closure of fulfilled issues.

Keep read-only findings in chat. Publish, fix or merge only within the contributor’s grant.
