# Prove a rule about Token.claim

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
```

```sh
noctium check Contract.lean
```

Look for `proof registered: payout` and a successful check. The proof is provisional. A reviewer still needs to identify the exact external model and repeat the check on the exported proof. The project report records `theoremRegistered: true` under `Token.claim`. Registration checks the theorem against the operation’s policy and checks its axiom dependencies. The report still needs separate evidence for privacy and deployment.

Read the first three lines as a rule for every successful source call, with any input order, evaluation context and starting state. The account comes from the input. The old and new reserves come from the cell. The published `amount` supplies `paid`. The two balance lookups must show a missing key before the call and the exact credit afterwards. The last line requires a positive payout within the old reserve and accounts for every token.

`payout_rule` selects the actual entry and generates its proof obligation. This first version supports the names, types, checks and guarded writes on page 4. Lean checks the effect list and guards, then uses a proof about the source evaluator to supply the facts named by `intro`. The new reserve reduces to `old - paid`. The first four facts fill the first four places inside `⟨ ⟩`. The arithmetic tactic `omega` proves the last equality. Lean also checks one success from 100 with account 7, base 9 and bonus 3.

Try one change at a time and restore the original after each check. Write `old + 1` on the right of the equality to see `omega` fail. Replace `paid ≤ old` with `paid < old` to exclude exact depletion. Lean shows why `covered` falls short. Change `updated account` to `updated 9` and compare the expected key with the key in `credited`. Remove the duplicate assertion from the contract and the operation no longer matches the proof.

`allClaims` uses the last equality from `payout` at each step. A history starts with 100 in reserve and an empty map. Each accepted call adds its published amount to the running total and carries forward its returned state. A refusal adds nothing and keeps the previous state. For every finite history of `claim` calls, total paid plus the remaining reserve equals 100. This counts payouts over time.

The history holds calls of `claim` and nothing else. The theorem says nothing about calls of another entry, about an upgraded contract or about coins that the contract holds. `payout_rule` therefore refuses a contract in which another entry writes `reserve` or `balances`, and names that entry. An entry that writes neither may stand beside `claim`. The theorem does not sum the current map or verify a compiled circuit or a ledger transaction.

[Next, require registration](calls.md)
