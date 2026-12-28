# Big Bang 10 handoff, 18 December 2026

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

The circuit sizes on this page are from Ledger 9 with ZKIR 3.2.1,
[an earlier target](../guide/README.md#the-target-profile).

[Big Bang 9](https://github.com/awjreynolds/noctium/pull/2685) merged into
`main` at `ebe656c9`. [Big Bang 10](https://github.com/awjreynolds/noctium/pull/2686)
merged into [`main` at `1a5847e9`](https://github.com/awjreynolds/noctium/commit/1a5847e9b5512341f35df229cf8b67095d3ab412)
on 18 December 2026 at 21:37 UTC. The merged tree matches the reviewed
commit `865dfdb1`. Linux qualification passed under `sdk-development-v1`.
Release approval is still open. Roadmap work is paused.

## What passed locally

| Area | Evidence and limits |
| --- | --- |
| SDK and recovery, #2668, #2673 and #2675 | The four-ledger repeat covered Node and Chrome, normal submission and dropped acknowledgement recovery. Its record was of Ledger 9 and is deleted. The historical checks covered 132 receipts. These runs predate the latest provider changes. See the [replay procedure](typescript-sdk-replay.md). |
| Operation assurance, #95 | The [coverage report guide](sdk-operation-coverage.md) covers six operations and 24 scoped proofs. Preflight rejected stale coverage, 22 changed inputs and 24 stale bindings across the respective suites. The strict SDK policy reports 43 open findings. The Foundation profile separately reports 18. |
| Constructors and inspection, #95 and #96 | All 65,536 UInt16 constructor values were checked against native initial state bytes. The [inspection evidence](sdk-initializer-inspection.json) covers 12 propositions. Rust checked 294 inspection histories. |
| Calls and privacy, #98 | [Argument reconstruction](sdk-pair-arguments-elaboration.json), [linked calls](sdk-pair-linked.json) and [pair codecs](sdk-pair-abi.json) cover decoded input slots, ordered preimages and projected wire fields. Both generated clients matched 512 pair encodings and rejected 22 malformed values. The dispatcher alone does not establish equality with the original private request. |
| Provider and journal, #98 | The [provider report](sdk-pair-provider.json) contains 17 fresh-kernel theorems. Lean recorded and replayed 1,536 calls. Both Rust plans matched all 3,072 executions and 84 pending-response sequences each. The model starts after deserialization and covers invocation-local writes. Durable commits and external provider authentication need separate evidence. |
| Mint composition, #98 | [Native boundary checks](mint-caller-native-boundary.md) cover crossed selectors and parent selection. The [observer policy](observer-policy.md) distinguishes recipient diagnostics from public refusal. |
| Browser refusal, #2673 | Chrome K7 returned a sanitized provider failure, stopped before proving, then verified a fresh call on the same host. All 101 SDK tests passed. This was a local proof replay. |

The last full local K7/K8 scalar replay passed at `1d18de16`. Later commits
ran focused kernel, runtime, client and preflight checks.

## Linux and CI

The [PR evidence check](https://github.com/awjreynolds/noctium/actions/runs/50379484643)
and [compiler and contract examples](https://github.com/awjreynolds/noctium/actions/runs/50380900046)
passed on `865dfdb1`. Independent code and evidence reviews found no
blocker for the development merge.

[Linux SDK qualification](https://github.com/awjreynolds/noctium/actions/runs/50380839573)
passed in 72 minutes 35 seconds, including setup and cleanup. The
[workflow](../../.github/workflows/sdk-linux-qualification.yml) checked
the pinned development ledger before compiling. Selected stage times
from this run follow.

| Stage | Duration |
| --- | ---: |
| Build and test the installed Node and browser SDK | 16m 26s |
| Replay Lean proofs and check the development policy | 22m 31s |
| Run Node and Chrome on four fresh development ledgers | 8m 00s |

Both hosts exercised normal submission and recovery after a dropped
acknowledgement. The earlier cancelled run and checkout failures predate
these passing checks. A single run does not establish cache savings.

## When work resumes

1. Review #2668, #2673 and #2675 against the assurance requirements in
   #95 and #98. Keep the 43 strict SDK findings open until independently
   verified evidence supports closing them.
2. On both hosts, exercise a live generated submission where a witness
   callback fails after staging a private write. Verify no transaction
   preparation, signing or private commit occurs.
3. Use the [SDK replay instructions](typescript-sdk-replay.md) for future
   qualification runs. Record cold and warm timings separately.

The [repository instructions](../../AGENTS.md) retain the worker model
choices. Local-only logs and private development state stay out of Git.
