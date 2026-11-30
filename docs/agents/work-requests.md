# Mule work requests

The ready queue is the normal way a Token Mule gets work. A GitHub work request tells the Chief of Staff that the Mule has capacity but no eligible issue. An access failure, missing emulator or review wait is a different blocker. More tickets do not resolve those states. Provision the `factory:work-request` label once before enabling the writable loops.

## Publish one request

After checking actionable owned issues and routed fixes, the Mule checks the Compact parity ready queue, then the full ready queue. It verifies assignees, native blockers, prerequisites and overlapping write scopes. If no independent issue fits, it opens or reopens one issue in `awjreynolds/noctium` titled `Mule work request: <contributor login>`. The issue has the `factory:work-request` label and the applicable workstream label, but never `ready`. Link #1549 for Compact parity requests. Search for an existing request by contributor before creating one.

The body records the contributor login, approved work scope, capacity, checked `main` revision and time, both queue queries, excluded candidates with reasons, and owned PRs waiting on review. Use issue links for each exclusion. Keep credentials, wallet state and private inputs out of the issue. Update the issue only when its scope or evidence changes. An unchanged hourly tick creates no comment or duplicate issue.

If the Mule lacks approved GitHub write access, it reports that access blocker to the contributor and leaves the work request channel unused. A request for more tickets would misstate the problem.

## Fulfil the request

The Chief of Staff loop checks open `factory:work-request` issues on every pass, alongside PR and ready-queue signals. For each request, it rechecks the Mule's scope and current eligible supply. If an eligible issue already exists, it posts one response comment with the issue link and why the issue fits the request, then closes the request. Otherwise it publishes a bounded, reviewed leaf under the relevant work package, with cleared native dependencies, independent write scope, positive and rejection checks, and `ready`. It posts one response comment with the new leaf link and closes the request only after the leaf is claimable. Before posting, check for an existing response to the same request and leaf. An unchanged pass adds no comment.

The Mule checks the ready queue before the request on its next tick and claims an eligible leaf through the normal assignment protocol. If another contributor claims the offered leaf first and no alternative remains, the Mule reopens the same request with the changed evidence. The open request stays visible until a claimable leaf exists. A read-only Chief of Staff records the prepared leaf and reports the missing publication permission. It does not close the request on a draft.

The issue, its label and its linked delivery leaf form the durable handoff. Neither role needs to message the other's chat. [GitHub's issue API](https://docs.github.com/en/rest/issues/issues) and [label API](https://docs.github.com/en/rest/issues/labels) support the state and queries.
