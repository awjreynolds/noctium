# Prove a rule about Token.claim

`payout_rule` needs a `claim` entry with the shape of the [page 4 contract](checks.md). Keep the names, types, checks, guarded write and starting reserve of 100. The duplicate check must be `assert missing(...)`. A `member` read with an `assert` is not recognised. `allClaims` covers sequences of `claim` calls only. Another entry such as `refill` writing to `reserve` falls outside the proof.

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

`allClaims` uses the last equality from `payout` at each step. A history starts with 100 in reserve and an empty map. Each accepted call adds its published amount to the running total and carries forward its returned state. A refusal adds nothing and keeps the previous state. For every finite history of `claim` calls, total paid plus the remaining reserve equals 100.

The history holds calls of `claim` and nothing else. The theorem says nothing about calls of another entry, about an upgraded contract or about coins that the contract holds. `payout_rule` therefore refuses a contract in which another entry writes `reserve` or `balances`, and names that entry. An entry that writes neither may stand beside `claim`. The theorem does not sum the current map or verify a compiled circuit or a ledger transaction.

Use `payoutCap` as a pattern for your own rule. Here the faucet pays at most 100 in total. `obtain` gives a name to the remaining balance and the sum from `allClaims`. The underscore skips the lookup. Since the balance never goes below zero, `omega` proves the cap. Try 99 instead of 100. A claim for all 100 is legal, so the proof fails. Restore 100 before continuing.

## Prove a rule about another contract

`payout_rule` knows one contract. For your own rule about one entry, use `open_entry`. This [token](../../examples/Token/Contract.lean) has one entry that takes an amount from an account. The rule stands in `debitMoves`. Save the block as [`Proof.lean`](../../examples/Token/Proof.lean) beside the contract, in a folder of its own.

```lean token
import Contract
import Noctium.Verification.EntryTactic

namespace Token.Accounting
open Noctium Noctium.Verification.Entry

def debit := Token.entrypoints[0]'(by decide)

def balance (state : LedgerState) (account : Nat) : Option Value :=
  (state.maps.lookup "balances").bind (·.lookup (.native account))

def amountOf (tokens : Nat) : Value := .uint 4294967295 tokens

theorem debitMoves {ctx : EvalContext} {inputs outputs : EvalEnv} {before after : LedgerState}
    (h : debit.run ctx inputs before = .ok (outputs, after)) :
    ∃ account amount held, inputs.lookup "account" = some (.native account) ∧
      inputs.lookup "amount" = some (amountOf amount) ∧
      balance before account = some (amountOf held) ∧ amount ≤ held ∧
      balance after account = some (amountOf (held - amount)) ∧
      ∀ other, other ≠ account → balance after other = balance before other := by
  open_entry h
  refine ⟨account_value, amount_value, available_value, (ref_ok account_given).1,
    (ref_ok amount_given).1, ?_, checked_2, ?_, fun other apart => ?_⟩
  · simp [balance, amountOf, balances_map, available_stored]
  · simp [balance, amountOf, after_is, lookup_update]
  · simp [balance, after_is, balances_map, lookup_update, apart]

end Token.Accounting
```

Read the rule before the proof. It covers every accepted call from any state. The account and the amount come from the inputs. The account held at least the amount, and holds that much less afterwards. No other account changes. To understand it, open `balance` and `amountOf` above it. A refused call has no effect, so the rule leaves it out.

`open_entry h` follows the accepted call step by step and gives each fact a name from the contract:

| Name | Fact |
| --- | --- |
| `amount_value`, `amount_given`, `amount_fits` | the value of the input `amount`, that the call received it, and its range |
| `checked_1`, `checked_2` | the first and the second `assert` of the entry |
| `available_value`, `available_stored`, `available_fits` | what `read ... as available` found |
| `into_stored`, `into_skipped` | for `when known read ... as into`: the stored value if `known` is true, zero if it is false |
| `balances_entries`, `balances_map` | the rows of the map before the call |
| `checked_1_hash` | the hash that the first `assert` compared |
| `after_is`, `outputs_are` | the new state and the results |

Then your proof uses these names. Lean shows every fact that is left when a proof fails. A write under a `when` condition that the asserts do not decide gives two cases, such as `reserve_active` and `reserve_inactive`.

`open_entry` stops when it meets a step without a proved theorem. The message names the step, such as `step 2 of 2, 'counterRead' of 'visits' as 'seen'`, and says which theorem is missing. It covers `read`, `member`, `insert`, `write` and `assert` on cells and maps, unsigned and Native arithmetic without `inv`, comparisons, 32-byte account keys and `persistentHash32`. Counters, lists, sets, trees, records, events and coins have no theorem here. The rule says nothing about the compiled circuit.

A rule that says "allowed exactly when" needs the other direction too: that a call with the right conditions succeeds. Add `import Noctium.Verification.EntryAcceptTactic`. Then `accept_entry` proves `∃ result, call.run ctx inputs before = .ok result`. Put these facts into the context first: `ctx.modulus = Field.modulus`, the stored values, their ranges and the conditions of the asserts. It covers cells, asserts and a guarded cell read. It has no rule for a number in the contract text, arithmetic, `boolAnd` or a comparison, except equality of `Bytes32`. It names the fact or the rule that is missing.

## State what the constructor stores

A rule about the calls says nothing about the start. If a constructor stores another owner than the one it was given, every rule about later calls can still hold. So state the first state too. Here the constructor takes an owner hash and stores it. The whole theorem with its proof is `kept` in [the tested file](../../tests/FirstState.lean).

```lean first state
theorem kept : FirstState KeptOwner fun (ownerHash : List Nat) => {
    allowed := ownerHash.length = 32 ∧ ∀ byte ∈ ownerHash, byte < 256
    ledger := {cells := [("owner", .bytes 32 ownerHash)]} } := by
```

It says three things. The constructor succeeds for each allowed argument. It refuses each other one. Afterwards the ledger holds exactly these values and nothing else. The arguments are the declared parameters: `fun () =>` for none, a tuple such as `fun (a, b) =>` for more than one.

- Write the expected values by hand. `ledger := (deploy KeptOwner ctx ownerHash).toOption.get!` is wrong: it asks the contract what the contract does, so a constructor that stores a wrong value passes.
- The value that is written last stands first in `cells` and in `maps`.
- If the constructor never reads a parameter, it cannot refuse a value of it.
- The theorem gives one ledger for the arguments, whatever the hash and curve functions of our model return. So a constructor that calculates a hash and stores it has no such theorem. Take the hash as an argument instead. A constructor that stores a curve point (`JubjubPoint`) has none either, also when the point is an argument, because our model takes the check of a point from outside.
- A constructor that takes text (`OpaqueString`) has no such theorem yet.

The theorem is about the source. At a deployment our runtime checks the number, the names and the types of the arguments. Whether the values are the ones you want, the person who deploys must check: read the state back with [`noctium read`](localnet.md) and compare it with the theorem.

Our examples [have this theorem or are named with a reason](../../scripts/check-first-states.py). A person judges each reason, no program does. CheckIn, DoubleBooking, Escrow and SharedPrice have no published proof: only their tests look at the first state.

The idea comes from clean, a Lean library for zero-knowledge circuits by zkSecurity, under the MIT licence: prove each general step once, and let one tactic open the program and leave the facts. We copied no code from it.

[Next, require registration](calls.md)
