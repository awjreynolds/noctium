# Big Bang 10 handoff, 18 December 2026

[Big Bang 9](https://github.com/awjreynolds/noctium/pull/2685) merged into
`main` at `ebe656c9`. [Big Bang 10](https://github.com/awjreynolds/noctium/pull/2686)
is a draft on `codex/bigbang-10-sdk-qualification`. The last implementation
commit is `77fea420`. No release, merge or hosted qualification is pending.
Work stopped at the user's request. Resume only on further instruction.

## What passed locally

| Area | Evidence and limits |
| --- | --- |
| SDK and recovery, #2668, #2673 and #2675 | The [four-ledger repeat](sdk-scalar-recovery-repeat-2026-12-18.json) covers Node and Chrome, normal submission and dropped acknowledgement recovery. The historical checks covered 132 receipts. These runs predate the latest provider changes. See the [replay procedure](typescript-sdk-replay.md). |
| Operation assurance, #95 | The [coverage report guide](sdk-operation-coverage.md) covers six operations and 24 scoped proofs. Preflight rejected stale coverage, 22 changed inputs and 24 stale bindings across the respective suites. The strict SDK policy reports 43 open findings. The Foundation profile separately reports 18. |
| Constructors and inspection, #95 and #96 | All 65,536 UInt16 constructor values were checked against native initial state bytes. The [inspection evidence](sdk-initializer-inspection.json) covers 12 propositions. Rust checked 294 inspection histories. |
| Calls and privacy, #98 | [Argument reconstruction](sdk-pair-arguments-elaboration.json), [linked calls](sdk-pair-linked.json) and [pair codecs](sdk-pair-abi.json) cover decoded input slots, ordered preimages and projected wire fields. Both generated clients matched 512 pair encodings and rejected 22 malformed values. The dispatcher alone does not establish equality with the original private request. |
| Provider and journal, #98 | The [provider report](sdk-pair-provider.json) contains 17 fresh-kernel theorems. Lean recorded and replayed 1,536 calls. Both Rust plans matched all 3,072 executions and 84 pending-response sequences each. The model starts after deserialization and covers invocation-local writes. Durable commits and external provider authentication need separate evidence. |
| Mint composition, #98 | [Native boundary checks](mint-caller-native-boundary.md) cover crossed selectors and parent selection. The [observer policy](observer-policy.md) distinguishes recipient diagnostics from public refusal. |
| Browser refusal, #2673 | Chrome K7 returned a sanitized provider failure, stopped before proving, then verified a fresh call on the same host. All 101 SDK tests passed. This was a local proof replay. |

The full local K7/K8 scalar replay passed at `1d18de16`. Later commits
ran focused kernel, runtime, client and preflight checks. A full replay of
the final branch and a fresh Linux qualification are still outstanding.

## Linux and CI

The [cancelled Linux run](https://github.com/awjreynolds/noctium/actions/runs/50346821091)
ran for 40 minutes 11 seconds. Its combined build and ledger step ran for
36 minutes 17 seconds. The log does not isolate a compiler, prover or
ledger bottleneck. The [workflow](../../.github/workflows/sdk-linux-qualification.yml)
now separates these stages, probes the pinned arm64 genesis first, and
caches the compiler, Cargo profiles and wasm-bindgen. Cache savings are
unmeasured. The 90-minute job limit excludes queue time and does not
guarantee completion.

The [automatic PR check](https://github.com/awjreynolds/noctium/actions/runs/50378548351)
failed twice with HTTP 503 during checkout, before project commands ran.
The earlier job also saw a reset fetching the pinned historical revision.
Commit `77fea420` retries that fetch. Local workflow lint, branch diff,
script syntax, branding, 21 evidence tests and simulated fetch failures
passed. The retry applies only after checkout.

## Resume checklist

1. Check the remote branch and PR status. Retry the failed automatic check
   once GitHub checkout is healthy. Keep manual Linux qualification stopped
   until the user resumes the work.
2. Follow the [SDK replay instructions](typescript-sdk-replay.md) with the
   pinned toolchains and existing development fixtures. Record cold and
   warm stage durations separately. Check both hosts and all four ledgers.
3. Review #2673 and #2675 against #95 and #98. Verify callback failure
   before transaction preparation, signing and private commit. Keep the
   strict findings open until supported by independent evidence.
4. Require independent review and passing protected checks before merging.
   Continue the remaining #94 through #105 roadmap in dependency order.

The [repository instructions](../../AGENTS.md) retain the worker model
choices. Local-only logs and private development state stay out of Git.
