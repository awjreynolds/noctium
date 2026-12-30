# Repository checks

Start with [CI](workflows/ci.yml) for the build and tests.
[Documentation links](workflows/links.yml) also runs on Markdown changes.

- [Workflows](workflows/) holds the jobs for proofs, evidence, SDKs and the site.
  Check each job's triggers and permissions before running a manual job.
- [Long checks](workflows/long-checks.yml) runs our long checks in parts, only by hand. Read [the guide](../docs/development/long-checks.md) first.
- [Code owners](CODEOWNERS) lists review assignments.

Keep workflow dependencies pinned. Product code imports nothing from this directory.
