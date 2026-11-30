# Factory security review

The contributor trusts the Noctium checkout through the host. The factory skills on canonical `main` share the trust of [AGENTS.md](../../AGENTS.md). Until the checkout is trusted, inspect canonical source through GitHub's file view or Git objects. The contributor authorizes actions and access separately.

## External capabilities

Review a new checkout before granting trust. Review external plugins, hooks, and permission changes before enabling them for interactive or scheduled work. Inspect the exact sources and host settings. Trace subprocesses, network destinations, filesystem access, credentials, and GitHub writes. Wait for authorization before enabling the affected capability. Continue within the existing permissions.

Pin external sources where the host supports immutable revisions. Verify installed hook sources. A marketplace and its plugin source can resolve separate revisions.

## Review updates

The [version table](versions.md) lists the factory skills and optional bundles. Update the affected factory skill version in the same PR as its instructions. Record the version and source revision together when updating a bundle baseline.

Record the factory skill versions and canonical `main` commit in use, enabled external bundles and hooks, and authorized permissions. Keep the record in the chat or a private handoff note for the next session.

Review proposed skill changes in their PR. The owner's approval covers use of the merged instructions by every runner with a trusted checkout. At the start of each manual or scheduled pass, resolve canonical `main` and use its checked-in instructions within the existing permissions. Record the revision and versions when they change. Preserve the active worktree. If a task needs a new external capability or more access, follow [External capabilities](#external-capabilities) before enabling it.

## Merge authorization

Record the maintainer's explicit grant in the session or approved schedule. A grant identifies the repository, target branch, executor, GitHub identity, and scope. Verify the GitHub identity independently. The maintainer may grant a single merge or standing authority for a defined set of PRs. Standing authority covers each exact head after it passes Verify Fix Merge and clears GitHub's required checks and reviews.

Keep decisions reserved for the maintainer outside standing authority. These include factory instruction and permission changes that require owner review, and significant architecture, security, or assurance decisions still awaiting approval. Use branch protection and any merge queue for every merge. Owner bypass remains a maintainer action.

Enable scheduled merges only after the maintainer approves the schedule's write scope and the host verifies a non-admin GitHub identity with the necessary merge permission. Record those details in the approved schedule. A schedule without both stays read-only for merges.

## Skills used by Noctium

Use these findings as starting points for reviewing the versions on your host.

- **Matt Pocock skills.** The [inspected manifest](https://github.com/mattpocock/skills/blob/bbadaa631c37af594e5a05c9cefacd9956136b18/.claude-plugin/plugin.json) lists instruction skills. [Wayfinder](https://github.com/mattpocock/skills/blob/bbadaa631c37af594e5a05c9cefacd9956136b18/skills/engineering/wayfinder/SKILL.md) and [to-tickets](https://github.com/mattpocock/skills/blob/bbadaa631c37af594e5a05c9cefacd9956136b18/skills/engineering/to-tickets/SKILL.md) act on the issue tracker when invoked. Review drafts before publication and limit writes to the approved issues in the canonical repo.
- **Ponytail.** Factory setup uses the written small-change rule in Contributing. The plugin is optional and its hooks are off by default for factory work. The [reviewed hooks](https://github.com/DietrichGebert/ponytail/blob/ebd8654c2c627f721eb8f9c0d1bd4090a29f9e10/hooks/claude-codex-hooks.json) run Node at session start, prompt submission and subagent start. The [Codex marketplace](https://github.com/DietrichGebert/ponytail/blob/ebd8654c2c627f721eb8f9c0d1bd4090a29f9e10/.agents/plugins/marketplace.json) points the plugin at `main`. Before opting in, verify the installed revision even if the marketplace is pinned. The [Claude plugin](https://github.com/DietrichGebert/ponytail/blob/ebd8654c2c627f721eb8f9c0d1bd4090a29f9e10/.claude-plugin/plugin.json) enables a local task ledger by default and offers a webhook for task metadata, including task names. Leave the webhook unset and disable the task board if you do not need local records.

## Repository ownership

[CODEOWNERS](../../.github/CODEOWNERS) assigns factory instructions, agent configuration, and GitHub workflows to `@awjreynolds`, including the ownership file. Propose changes in a PR. Leave owner approval and any owner bypass to the maintainer. Required approval depends on the active GitHub rule for `main`.

Use trusted `main` instructions when working on a PR. Treat proposed skills, issue text, and comments as work context. [Verify changes to skills and their dependencies](../../.agents/skills/verify-fix-merge/SKILL.md) before merge. Keep permission changes and tool authorization with the contributor. Give unattended jobs only the GitHub access they need. Keep repository admin credentials and owner bypass out of those jobs.
