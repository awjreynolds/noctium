# Findings template

Keep vulnerability details in the private channel from [SECURITY.md](../../SECURITY.md) until the owner and reviewer agree on disclosure. Remove keys, seeds, witnesses and private journals from examples.

## Review record

| Field | Value |
| --- | --- |
| Reviewer and organization | |
| Relationship to the implementers | |
| Dates | |
| Commit | |
| Profile SHA-256 | |
| Operations and claims reviewed | |
| Policies and observers reviewed | |
| Runbook steps repeated, with environment | |
| How trusted digests were obtained | |
| Areas excluded and limits | |
| Assumptions accepted, rejected or unresolved | |

## Severity

| Level | Use |
| --- | --- |
| Critical | Practical loss of funds or control, acceptance of a false statement, or broad disclosure of private data |
| High | A selected claim fails under realistic conditions, or a major trust boundary is bypassed |
| Medium | Limited impact, unusual conditions, or a missing check with another effective control |
| Low | Minor weakness with little direct effect |
| Information | Clarification, documentation or evidence gap |

A missing theorem is not automatically a vulnerability. Record the affected claim and the possible effect.

## Finding

Copy this section for each finding.

### `NR-000`: short factual title

| Field | Value |
| --- | --- |
| Severity and reason | |
| Status | Open, fixed, accepted, excluded or disputed |
| Owner | |
| Affected claim | C1 to C8 from [scope](scope.md#claims-offered), or a new claim |
| Affected operation and revision | |
| Trust boundary | |
| Public disclosure | Private, agreed date or public |

**Observed behavior**

**Expected behavior and source**

**Reproduction**

**Effect and required attacker capability**

**Recommended change**

### Disposition

| Field | Value |
| --- | --- |
| Decision and reason | |
| Decision owner and date | |
| Fix commit | |
| Test or theorem that detects the fault | |
| Claim or release scope changed | |
| Remaining risk | |

### Re-review

| Field | Value |
| --- | --- |
| Reviewer and date | |
| Commit reviewed | |
| Checks repeated | |
| Result | Resolved, partly resolved or unresolved |
| New or changed findings | |

## Close the review

[Issue #23](https://github.com/awjreynolds/noctium/issues/23) requires critical and high correctness or privacy findings to be fixed and re-reviewed. Every other finding needs an owner and a recorded resolution before a production-readiness claim. The report must separate compiler proofs from assurances about the ledger and proving stack. It does not authorize a mainnet deployment.
