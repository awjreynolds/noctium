# Two teams: a caller, a callee and one joint invariant

Read the [session rules](README.md) first. The exercise has three names:

| Name | Who | Your files |
| --- | --- | --- |
| `booth-caller` | Caller team | `Booth.lean`, `BoothProof.lean` |
| `quota-callee` | Callee team | `Quota.lean`, `QuotaProof.lean` |
| `joint-invariant` | Both, afterwards | `Joint.lean` |

A booth sells tickets, and each sale takes the same number from a quota held by
another contract. The invariant is that no sale changes tickets sold plus
tickets left. Neither contract can prove it alone.

The teams work in separate directories and share only `Terms.lean`, which
`start` copies. It fixes the call and states what each team must certify. Do not
show the other team your contract or proof before step 3.

## 1. Caller team

Complete the entrypoint `sell` in `Booth.lean` so that it:

- claims a call to `take` at the stored `quota` address, with a commitment to
  the private `count` under the private `opening`;
- raises `sold` by `count`, and fails if the total leaves 32 bits;
- returns no output and changes nothing else.

Compile against `QuotaShape` and `QuotaCall` in `Terms.lean`. The
[call guide](../../development/native-call-claims.md) explains
`claimContractCall` and `callCommitment`. Then prove `sells_twelve` and `sound`
in `BoothProof.lean`.

## 2. Callee team

Complete the entrypoint `take` in `Quota.lean` so that it lowers `left` by the
private `count`, and fails if `count` is larger than `left`. The change of
`left` is public. Then prove `takes_twelve` and `sound` in `QuotaProof.lean`.

Each team runs `check` on its own exercise and records its own attempt.

## 3. Join the two halves

Start `joint-invariant` in a third directory. Each team copies its two files
there, over the starting files. Neither team changes them after that. Together,
prove the theorems in `Joint.lean`:

| Theorem | Says |
| --- | --- |
| `invariant` | Every committed sale keeps tickets sold plus tickets left constant |
| `misrouted` | A callee at another address never commits |
| `example_commits` | One sale of twelve commits, so the invariant is about something |
| `overdraw_refused` | A sale beyond the quota changes neither contract |
| `changed_count_refused` | A callee given another count never commits |
| `loose_uncertified` | `LooseQuota.lean`, from another supplier, cannot be certified |

The first two statements cover any two certificates, so their proofs cannot
look inside either contract. The other statements use the pair you built.

Run `check` on `joint-invariant` and record it as one attempt by both teams.

## What this does not cover

- `Terms.lean` assumes that the ledger commits both contracts or neither, and
  that two different counts never share a commitment.
- The exercise models one booth, one quota and one call. It does not model the
  order of calls inside an intent.
- `invariant` covers committed sales. The ledger also accepts a call to `take`
  without a sale, and that lowers `left` alone.
- You deploy nothing. The project ran its own reference pair on a local
  development ledger. The [ticket pair evidence](../../development/ticket-pair-evidence.md)
  shows what that run adds and which assumptions remain. It contains solutions,
  so read it after the session.
