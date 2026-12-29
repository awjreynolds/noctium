# Prove a rule about Token.claim

`payout_rule` needs a `claim` entry with the shape of the [page 4 contract](checks.md). Keep the names, types, checks, guarded write and starting reserve of 100. `allClaims` covers sequences of `claim` calls only. Another entry such as `refill` writing to `reserve` falls outside the proof.

Put this line at the top of `Contract.lean`. It loads the payout rule. Keep the copy from page 4 unchanged.

```lean import
import Noctium.Verification.Payout
```

Append this block after the last `end`.

```lean append
payout_rule Token claim := fun account old paid next prior updated =>
  prior account = none ∧ updated account = some paid ∧
  0 < paid ∧ paid ≤ old ∧ next + paid = old

theorem payout : Token.claim.obligation := by
  apply Token.claim.prove
  intro account old paid prior updated positive covered fresh credited
  exact ⟨fresh, credited, positive, covered, by omega⟩

#noctium_register_functional payout for Token.claim.policy

theorem allClaims {state total} (calls : Token.claim.history state total) :
    ∃ remaining, Noctium.Verification.Payout.reserve state = some remaining ∧
      total + remaining = 100 := by
  apply Token.claim.total payout _ calls
  intro account old paid next prior updated rule
  obtain ⟨_, _, _, _, sum⟩ := rule
  exact sum

theorem payoutCap {state total} (calls : Token.claim.history state total) :
    total ≤ 100 := by
  obtain ⟨remaining, _, sum⟩ := allClaims calls
  omega
```

```sh
noctium check Contract.lean
```

Look for `proof registered: payout` and a successful check. “External model pin and export replay required” means the local proof is provisional. Before relying on the proof for release, ask a reviewer to [check the exported files](../development/proof-registration.md#independent-model-pin-and-fresh-replay). The reviewer compares the rules and their dependencies with a fingerprint from a separately reviewed build, then checks the exported proof again in a fresh Lean session. The project report records `theoremRegistered: true` under `Token.claim`. Registration checks the theorem against the operation’s policy and checks its axiom dependencies. The report still needs separate evidence for privacy and deployment.

Read the first three lines as a rule for every successful source call, with any input order, evaluation context and starting state. The account comes from the input. The old and new reserves come from the cell. The published `amount` supplies `paid`. The two balance lookups must show a missing key before the call and the exact credit afterwards. The last line requires a positive payout within the old reserve and accounts for every token.

`payout_rule` selects the actual entry and generates its proof obligation. Lean checks the effect list and guards, then uses a proof about the source evaluator to supply the facts named by `intro`. The new reserve reduces to `old - paid`. The first four facts fill the first four places inside `⟨ ⟩`. The arithmetic tactic `omega` proves the last equality. Lean also checks one success from 100 with account 7, base 9 and bonus 3.

Try one change at a time and restore the original after each check. Write `old + 1` on the right of the equality to see `omega` fail. Replace `paid ≤ old` with `paid < old` to exclude exact depletion. Lean shows why `covered` falls short. Change `updated account` to `updated 9` and compare the expected key with the key in `credited`. Remove the assertion `"already claimed"` from the contract and the operation no longer matches the proof.

`allClaims` uses the last equality from `payout` at each step. A history starts with 100 in reserve and an empty map. Each accepted call adds its published amount to the running total and carries forward its returned state. A refusal adds nothing and keeps the previous state. For every finite history of `claim` calls, total paid plus the remaining reserve equals 100. This counts payouts over time.

The history holds calls of `claim` and nothing else. The theorem says nothing about calls of another entry, about an upgraded contract or about coins that the contract holds. `payout_rule` therefore refuses a contract in which another entry writes `reserve` or `balances`, and names that entry. An entry that writes neither may stand beside `claim`. The theorem does not sum the current map or verify a compiled circuit or a ledger transaction.

Use `payoutCap` as a pattern for your own rule. Here the faucet pays at most 100 in total. `obtain` gives a name to the remaining balance and the sum from `allClaims`. The underscore skips the lookup. Since the balance never goes below zero, `omega` proves the cap. Try 99 instead of 100. A claim for all 100 is legal, so the proof fails. Restore 100 before continuing.

[Next, require registration](calls.md)
