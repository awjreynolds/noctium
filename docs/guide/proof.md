# Prove a rule about Token.claim

`payout_rule` needs a `claim` entry with the shape of the [page 4 contract](checks.md). Keep the names, types, checks, writes and starting reserve of 100. The duplicate check must be `assert missing(...)`. A `member` read with an `assert` is not recognised. `allClaims` covers sequences of `claim` calls only. Another entry such as `refill` writing to `reserve` falls outside the proof.

Put this line at the top of `Contract.lean`. It loads the payout rule. Keep the copy from page 4 unchanged.

```lean import
import Noctium.Verification.Payout
```

Append this block after the last `end`. Each line after `by` is a tactic: an instruction that changes what is left to prove. `apply T` says that the theorem `T` proves what is left, and leaves the conditions of `T` to prove. Here `payout_rule` made `Token.claim.prove`, and its condition is that your rule holds for every accepted claim. Keep that line when you change the rule. A rule of your own [about another contract](#prove-a-rule-about-another-contract) starts with `open_entry` instead.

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

Outside the checked directories, [run the report from source](audit.md#check-a-project-from-source) to check `Proof.lean`.

For the repository example, run `lake build noctium`, then `python3 scripts/check-unrun-lean.py --jobs 1 examples/Token/Proof.lean` from the root of a source checkout. A good run shows `ok` beside `Contract.lean` and `Proof.lean` and ends with `1 Lean files checked, 0 expected to fail, 0 wrong`.

```lean token
import Contract
import Noctium.Verification.EntryAcceptTactic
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

def Balances (ctx : EvalContext) (state : LedgerState) : Prop :=
  ∃ rows, state.maps.lookup "balances" = some rows ∧ TypedRows ctx .native (.uint 4294967295) rows

theorem balancesStart {ctx : EvalContext} {owner supply : Nat} (field : ctx.modulus = Field.modulus)
    (ownerFits : owner < Field.modulus) (supplyFits : supply ≤ 4294967295) :
    Balances ctx {maps := [("balances", [(.native owner, amountOf supply)])]} := by
  refine ⟨_, rfl, fun row inside => ?_⟩
  cases List.mem_singleton.mp inside
  have wide : 4294967295 < Field.modulus := by decide +kernel
  exact ⟨owner, supply, rfl, fits_native.mpr (field ▸ ownerFits),
    fits_uint.mpr ⟨by decide, supplyFits, by omega⟩⟩

theorem balancesKept {ctx : EvalContext} {inputs outputs : EvalEnv} {before after : LedgerState}
    (balances : Balances ctx before) (h : debit.run ctx inputs before = .ok (outputs, after)) :
    Balances ctx after := by
  open_entry h
  obtain ⟨rows, found, typed⟩ := balances
  cases found.symm.trans balances_map
  refine ⟨_, by rw [after_is, setMap_maps]; rfl, fun row inside => ?_⟩
  rcases List.mem_cons.mp inside with rfl | inside
  · exact ⟨account_value, available_value - amount_value, rfl, (ref_ok account_given).2,
      fits_uint.mpr ⟨by decide, by omega, by omega⟩⟩
  · exact typed row (List.mem_filter.mp inside).1

theorem debitAllowed {ctx : EvalContext} {before : LedgerState} {account amount : Nat}
    (field : ctx.modulus = Field.modulus) (balances : Balances ctx before) :
    (∃ result, debit.run ctx [("account", .native account), ("amount", amountOf amount)] before =
      .ok result) ↔ ∃ held, balance before account = some (amountOf held) ∧ amount ≤ held := by
  constructor
  · rintro ⟨⟨outputs, after⟩, ran⟩
    obtain ⟨_, _, held, same, paid, stored, enough, _⟩ := debitMoves ran
    cases same
    cases paid
    exact ⟨held, stored, enough⟩
  · rintro ⟨held, stored, enough⟩
    obtain ⟨rows, balances_map, typed⟩ := balances
    have found : rows.lookup (.native account) = some (amountOf held) := by
      simpa [balance, balances_map] using stored
    have known : (rows.lookup (Value.pack .native account)).isSome = _root_.Bool.true :=
      congrArg Option.isSome found
    obtain ⟨_, _, inside, _⟩ := List.lookup_eq_some_iff.mp found
    obtain ⟨key, value, row, account_fits, held_fits⟩ :=
      typed (.native account, amountOf held) (by rw [inside]; simp)
    change (Value.native account, amountOf held) = (Value.native key, amountOf value) at row
    cases row
    have small := fits_uint.mp held_fits
    have amount_fits : Fits ctx (.uint 4294967295) amount := fits_uint.mpr (by omega)
    have rest_fits : Fits ctx (.uint 4294967295) (held - amount) := fits_uint.mpr (by omega)
    accept_entry

end Token.Accounting
```

Read the rule before the proof. It covers every accepted call from any state. The account and the amount come from the inputs. The account held at least the amount, and holds that much less afterwards. No other account changes. To understand it, open `balance` and `amountOf` above it. It says nothing about the calls that are refused.

`debitMoves` leaves one question open. A token that refuses every debit satisfies it too. `debitAllowed` closes this: a debit succeeds exactly when the account is known and holds at least the amount. Every other debit is refused, and a refused call leaves no new state. The theorem needs a table of balances with an account and a 32-bit number in each row. `balancesStart` says that the first state has such a table, `balancesKept` that each accepted debit leaves one.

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

A rule that says "allowed exactly when" needs the other direction too: that a call with the right conditions succeeds. Add `import Noctium.Verification.EntryAcceptTactic`. Then `accept_entry` proves `∃ result, call.run ctx inputs before = .ok result`. Put these facts into the context first: `ctx.modulus = Field.modulus`, the stored values, their ranges and the conditions of the asserts. A `when` condition may also follow from a fact, such as `known` above. It covers cells, maps, asserts, guarded steps, comparisons, casts and arithmetic without `inv`, and names the fact or the rule that is missing.

### Use a rule in a second project

Importing a package runs its Lean code on your machine. The [Token package guide](../../examples/Token/README.md) shows how to pin a Git commit in `Dependency.json`, import `Proof` in `Rules.lean` and prove `neverMoreThanHeld` with `debitMoves`. Run `noctium test` to check both proofs and the new project’s tests.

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

`accept_constructor` does the same for a constructor that sets cells and has asserts without a `when`.

## Prove that the circuit does what the source does

The rules above speak about the Lean source. A user of the contract runs the compiled circuit. `prove_cell_call` closes that gap for one entry. Work in a source checkout after `lake build noctium`.

**What you may say afterwards.** In our Lean models, for these exact circuit bytes and a start state of the given form, the circuit accepts a call exactly when the source accepts it. The next state and the answer are the same. The ledger data that the call reads and writes in public depends only on the cells before and after it. The answer is not part of this sentence: the theorem gives it separately, and it can depend on the private input.

**What you may not say.** Four things stay open.

- *That your list of cells is the right one.* If your list says 0 where the ledger holds a counter, the theorem speaks only about ledgers with a counter of 0. No theorem becomes false, but you would believe too much. So the command asks for a theorem `start` first: for every valid state, your intended ledger has exactly these cells. Read `ledger` and the condition in `start` yourself.
- *That the contract is right.* The command compares the circuit with your source, not with your intention. `addOne` in [this contract](../../tests/CellLimits/Contract.lean) adds two, and [the command passes](../../tests/CellLimits/Passes.lean). Only a rule that you write, like `switch_rule` below, finds that error.
- *That nothing leaks.* The same entry stores its private input with `write last := disclose(secret)`. The command passes, and everybody can read the cell. Look at every `disclose` yourself.
- *That it works on the network.* The proof uses our Lean models of the circuit and of the ledger instructions. It says nothing about installation, gas, Midnight's proof system or a live ledger.

### Start with your own entry

Write one sentence before you copy any proof. For example, “Unsubscribe succeeds exactly when promotions are on, turns them off, keeps delivery alerts unchanged and returns nothing.” Test both settings of delivery alerts. Even if the constructor turns alerts on, a rule about every starting state must cover alerts off too.

Run the commands from the checkout root. Put your files together under a new directory such as `tests/MailPrefs/`. Use `import tests.MailPrefs.Contract` for `tests/MailPrefs/Contract.lean`. The byte writer also works in ignored directories such as `build/`, but the proof checker finds files through Git and skips those directories.

Start with the [switch](#a-contract-with-a-secret-step-by-step) for a write or [the lamp](#the-smallest-example) for a read. For an entry without arguments, use the `look` proof below for the empty input. Keep the switch’s description of the next state for a write.

### The smallest example

This contract returns a stored flag. It is in `examples/CellProof/Contract.lean`.

```lean lamp
import Noctium

open scoped Noctium

noctium_circuit inspectInputs where
end

noctium_contract Lamp where
  cell lit : Bool
  constructor() where
    initialize lit := false
  end
  entry inspect uses inspectInputs where
    read lit as current
    return answer : Bool := current
  end
end
```

Compile the entry and write its bytes as a Lean file beside the contract:

```text
python3 scripts/proofs/write-circuit-bytes.py examples/CellProof/Contract.lean inspect
```

This writes `InspectBytes.lean`. After a change of the contract, run it again. With `--check` it only compares. The proof is in `proofs/CellLamp.lean`:

```lean lamp proof
import examples.CellProof.Contract
import examples.CellProof.InspectBytes
import proofs.CellCall

namespace LampProof

def inspectLamp := Lamp.entrypoints[0]'(by decide)
def nodes (lit : Bool) := [EitherKeyRules.flagCell lit]
def ledger (lit : Bool) : Noctium.LedgerState := { cells := [("lit", .bool lit)] }

theorem start (lit : Bool) :
    Noctium.EffectCall.encodeState Lamp.state (ledger lit) = some (nodes lit) := rfl

prove_cell_call Lamp inspectLamp against InspectBytes.circuit on Bool using nodes
  starting start

theorem reads_lamp (lit : Bool) (ctx : Noctium.EvalContext)
    (field : ctx.modulus = Noctium.Field.modulus)
    (law : OpenZeppelinPort.ConfidentialTokenNative.Coordinates ctx)
    (hash : Noctium.Verification.NativeRelation.Hash) (run : EitherKeyRules.Run) :
    CellTrace.Runs InspectBytes.circuit ctx hash (nodes lit) run ↔
      ∃ env results next ys, inspectLamp.run ctx env (ledger lit) = .ok (results, next) ∧
        Noctium.EffectCall.encodeState Lamp.state next = some ys ∧
        run = ⟨[], CellTrace.holds ys,
          results.flatMap (fun r => Noctium.EffectCall.valueFields r.2),
          publicView (nodes lit) ys⟩ :=
  exactCall lit field law rfl (start lit)

run_cmd CellTrace.checkAxioms [``reads_lamp]

end LampProof
```

Compile it with `python3 scripts/check-unrun-lean.py --jobs 1 proofs/CellLamp.lean`. This compiles about 60 files below the proof as well, which takes some minutes each time. A good run shows `ok` beside `proofs/CellLamp.lean` and ends with `1 Lean files checked, 0 expected to fail, 0 wrong`.

`prove_cell_call` creates the theorem `exactCall`. It needs four facts. The table says where each comes from.

| Fact | Meaning | Where you get it |
| --- | --- | --- |
| `field` | numbers are counted in Midnight's field | `rfl` for `context H` |
| `law` | a curve point is read back as it was written | `context_law H` |
| no old events | the call starts with an empty event list | `rfl` |
| the encoding | the ledger cells hold your start state | your theorem `start` |

`context H` is the setting in which `H` is the 32-byte hash. Choose it whenever your entry uses `persistentHash32`.

### A contract with a secret, step by step

This switch opens once, for the person who knows a code. It has two entries and writes two constants. Save it as `tests/CellSwitch/Contract.lean`.

```lean switch
import Noctium

open scoped Noctium

noctium_circuit switchInputs where
  private code : Bytes32
end

noctium_circuit lookInputs where
end

noctium_contract Switch where
  sealed cell lock : Bytes32
  cell opened : Bool
  cell level : UInt 8
  constructor(codeHash : Bytes32) where
    initialize lock := codeHash
    initialize opened := false
    initialize level := 0
  end
  entry switchOn uses switchInputs where
    read lock as expected
    read opened as before
    assert persistentHash32(code) == expected, "wrong code"
    assert before == false, "already open"
    write opened := true
    write level := 5
  end
  entry look uses lookInputs where
    read opened as current
    return answer : Bool := current
  end
end
```

Write the bytes of both entries:

```text
python3 scripts/proofs/write-circuit-bytes.py tests/CellSwitch/Contract.lean switchOn
python3 scripts/proofs/write-circuit-bytes.py tests/CellSwitch/Contract.lean look
```

**Step 1. Describe the state** in `State.lean`. `fields` lists every cell in the order of the contract. Use `.bytes`, `.bool`, `.uint maximum value` and `.native`. The maximum of `UInt 8` is 255 and of `UInt 32` is 4294967295. `ledger` is the same state as the source sees it.

```lean switch state
import tests.CellSwitch.Contract
import proofs.CellCall

namespace SwitchProof
open EitherKeyRules (Bytes32)
open CellTrace

structure State where
  lock : Bytes32
  opened : Bool
  level : Nat

def fields (s : State) : Fields :=
  [("lock", .bytes s.lock), ("opened", .bool s.opened), ("level", .uint 255 s.level)]

def nodes (s : State) := (fields s).nodes

def ledger (s : State) : Noctium.LedgerState where
  cells := [("lock", .bytes 32 s.lock.bytes), ("opened", .bool s.opened),
    ("level", .uint 255 s.level)]

theorem declared (s : State) : (fields s).Declared Switch.state := rfl

theorem fit (s : State) (small : s.level ≤ 255) : (fields s).Fit := by
  simp [Fields.Fit, fields, Held.Fits, small]
  decide

theorem held (s : State) : (fields s).In (ledger s) := by
  simp [Fields.In, fields, Held.In, ledger, List.lookup]

theorem start (s : State) (small : s.level ≤ 255) :
    Noctium.EffectCall.encodeState Switch.state (ledger s) = some (nodes s) :=
  encode_fields (declared s) (fit s small) (held s)

end SwitchProof
```

A map that the entry does not touch is listed with `.map key value entries node`, where `node` is its encoding.

`start` joins the parts: for every state with a level of at most 255, the ledger has exactly the cells of `nodes`. The next command refuses to compare the circuit without it, and it refuses a `start` about other cells, another contract or one fixed ledger.

**Step 2. Compare the circuit** in `SwitchOn.lean`. Keep this command in a file of its own. It takes about 40 seconds here, and you do not want to repeat it for each change of your rule.

```lean switch circuit
import tests.CellSwitch.State
import tests.CellSwitch.SwitchOnBytes

namespace SwitchProof

def switchOn := Switch.entrypoints[0]'(by decide)

prove_cell_call Switch switchOn against SwitchOnBytes.circuit on State using nodes
  starting start

end SwitchProof
```

Keep the state, comparison and rule for one entry in the same namespace. For a second entry use a new namespace, as in `SwitchProof.Look` below. The command generates `exactCall` in the current namespace.

Check this file now. The script refuses `tests/CellSwitch/SwitchOn.lean` by name, because a local evidence script checks it. Use your own copy, say in `tests/MySwitch/` with `MySwitch` in the imports and its own bytes, and run `python3 scripts/check-unrun-lean.py --jobs 1 tests/MySwitch/SwitchOn.lean`. A good run shows `ok` beside that file and `0 wrong` at the end.

**Step 3. State and prove your rule** in `Proof.lean`. `succeeds` says what every accepted source call does. `accepts` says which calls succeed. Both use `open_entry` and `accept_entry` from above. `circuit_rule` then carries the two facts over to the circuit.

```lean switch proof
import tests.CellSwitch.SwitchOn

namespace SwitchProof
open EitherKeyRules (Bytes32 CodeHash context secretTape Run)
open Noctium.Verification.NativeRelation (Hash one)
open CellTrace

def switched (s : State) : State := ⟨s.lock, true, 5⟩

def Opens (H : CodeHash) (s : State) (code : Bytes32) : Prop :=
  H code = s.lock ∧ s.opened = false

theorem succeeds {H : CodeHash} {s : State} {env results next}
    (ran : switchOn.run (context H) env (ledger s) = .ok (results, next)) :
    ∃ code : Bytes32, env = [("code", .bytes 32 code.bytes)] ∧ Opens H s code ∧
      results.map Prod.snd = [] ∧ (fields (switched s)).Fit ∧ (fields (switched s)).In next := by
  obtain ⟨code, rfl⟩ := one_code (name := "code") rfl ran
  have hash := hashed H code
  have lock : (ledger s).cells.lookup "lock" = some (.bytes 32 s.lock.bytes) := rfl
  have opened : (ledger s).cells.lookup "opened" = some (.bool s.opened) := rfl
  open_entry ran
  refine ⟨code, rfl, ⟨Bytes32.ext checked_1, checked_2⟩, by rw [outputs_are]; rfl,
    fit _ (show 5 ≤ 255 by decide), ?_⟩
  rw [after_is]
  simp [Fields.In, fields, Held.In, switched, lock]

theorem accepts (H : CodeHash) (s : State) (small : s.level ≤ 255) (code : Bytes32)
    (opens : Opens H s code) :
    ∃ result, switchOn.run (context H) [("code", .bytes 32 code.bytes)] (ledger s) =
      .ok result := by
  obtain ⟨same, closed⟩ := opens
  have field : (context H).modulus = Noctium.Field.modulus := rfl
  have hash := hashed H code
  have lock : (ledger s).cells.lookup "lock" = some (.bytes 32 s.lock.bytes) := rfl
  have opened : (ledger s).cells.lookup "opened" = some (.bool s.opened) := rfl
  have fitsCode := fits_code (context H) code
  have fitsHash := fits_code (context H) (H code)
  have fitsLock := fits_code (context H) s.lock
  have fitsLevel := fits_number field small (by decide)
  have fitsFive := fits_number field (maximum := 255) (value := 5) (by decide) (by decide)
  have right : ((H code).bytes == s.lock.bytes) = true := by simp [same]
  accept_entry

theorem switch_rule (H : CodeHash) (hash : Hash) (s : State) (small : s.level ≤ 255)
    (run : Run) : Runs SwitchOnBytes.circuit (context H) hash (nodes s) run ↔
      ∃ code, Opens H s code ∧
        run = ⟨secretTape code, holds (nodes (switched s)), [],
          publicView (nodes s) (nodes (switched s))⟩ := by
  have call := exactCall (ctx := context H) (hash := hash) (before := ledger s) (run := run) s rfl
    (context_law H) rfl (start s small)
  refine (circuit_rule call
    (fun code => [("code", .bytes 32 code.bytes)]) (Opens H s) (fun _ => fields (switched s))
    (fun _ => []) distinct_codes (fun _ => declared _)
    ?successful ?accepted).trans ?readable
  case successful => exact succeeds
  case accepted => exact accepts H s small
  case readable =>
    have tape := code_tape (inputs := switchOn.circuit.inputs) (name := "code") rfl
    simp only [tape]
    rfl

theorem opens_once (H : CodeHash) (hash : Hash) (s : State) (run : Run) :
    ¬ Runs SwitchOnBytes.circuit (context H) hash (nodes (switched s)) run := by
  rw [switch_rule H hash (switched s) (show 5 ≤ 255 by decide) run]
  rintro ⟨_, opens, _⟩
  cases opens.2

run_cmd CellTrace.checkAxioms [``exactCall, ``switch_rule, ``opens_once]

end SwitchProof
```

Check your final file and its imports from the checkout root. For the [unsubscribe test](../../tests/CellUnsubscribe/Proof.lean), run `python3 scripts/check-unrun-lean.py --jobs 1 tests/CellUnsubscribe/Proof.lean`. Replace `CellUnsubscribe` with your directory. Look for `ok` beside your comparison and proof files and `0 wrong` at the end. If Lean reports a missing `.olean`, find the first failed import above it.

To work on the source rule before the circuit comparison passes, import your state file in a separate file. Put the entry definition, `succeeds` and `accepts` there. Check this file with the same command. Then import it in the comparison file and remove the duplicate entry definition. Your final proof imports the comparison.

Read `switch_rule` aloud: the circuit accepts a call exactly when its private input is a code whose hash is the stored lock and the switch is still closed. After it the switch is open, the level is 5 and nothing is returned. `opens_once` follows in three lines.

**An entry without an input** has no code to speak about. Use `Unit` in its place, `()` as its one value, and `no_inputs` instead of `one_code`. This is `Look.lean` for the entry `look`, with step 2 and step 3 in one file:

```lean switch look
import tests.CellSwitch.State
import tests.CellSwitch.LookBytes

namespace SwitchProof.Look
open EitherKeyRules (Run)
open Noctium.Verification.NativeRelation (Hash bit)
open CellTrace

def look := Switch.entrypoints[1]'(by decide)

prove_cell_call Switch look against LookBytes.circuit on State using nodes
  starting start

theorem succeeds {ctx : Noctium.EvalContext} {s : State} (small : s.level ≤ 255) {env results next}
    (ran : look.run ctx env (ledger s) = .ok (results, next)) :
    ∃ _sent : Unit, env = [] ∧ True ∧ results.map Prod.snd = [.bool s.opened] ∧
      (fields s).Fit ∧ (fields s).In next := by
  obtain rfl := no_inputs rfl ran
  have opened : (ledger s).cells.lookup "opened" = some (.bool s.opened) := rfl
  open_entry ran
  refine ⟨(), rfl, trivial, by rw [outputs_are]; rfl, fit s small, ?_⟩
  rw [after_is]
  exact held s

theorem look_rule (ctx : Noctium.EvalContext) (field : ctx.modulus = Noctium.Field.modulus)
    (law : OpenZeppelinPort.ConfidentialTokenNative.Coordinates ctx) (hash : Hash) (s : State)
    (small : s.level ≤ 255) (run : Run) : Runs LookBytes.circuit ctx hash (nodes s) run ↔
      run = ⟨[], holds (nodes s), [bit s.opened], publicView (nodes s) (nodes s)⟩ := by
  have accepts : ∃ result, look.run ctx [] (ledger s) = .ok result := by
    have opened : (ledger s).cells.lookup "opened" = some (.bool s.opened) := rfl
    accept_entry
  have call := exactCall (hash := hash) (before := ledger s) (run := run) s field law rfl
    (start s small)
  rw [circuit_rule call
    (fun _ : Unit => []) (fun _ => True) (fun _ => fields s) (fun _ => [.bool s.opened])
    (fun _ => rfl) (fun _ => declared s) (succeeds small) (fun _ _ => accepts)]
  exact ⟨fun ⟨_, _, same⟩ => same, fun same => ⟨(), trivial, same⟩⟩

run_cmd CellTrace.checkAxioms [``exactCall, ``look_rule]

end SwitchProof.Look
```

**No arguments, with an assert.** `Unit` describes the input. `True` says every state allows the call. For unsubscribe, replace `True` in both `succeeds` and `circuit_rule` with `s.promotions = true`. Use `checked_1` in place of `trivial`. Give `accepts` the same condition as a hypothesis and pass `(fun _ h => accepts h)`. Keep the condition on the right of `↔` alongside the equation for `run`.

For two flags, drop the numeric bound `small` and the last `decide` in `fit`. The [entry](../../tests/CellUnsubscribe/Contract.lean) checks `assert enabled == true, "already unsubscribed"` and sets `write promotions := false`. Write the expected next state yourself as `⟨false, s.deliveries⟩`. Use its fields in `succeeds` and `circuit_rule` and its nodes for the new state in `holds` and `publicView`.

Try adding `write deliveries := false` to the entry. Regenerate the bytes and check the proof again. The circuit still matches the source, but `succeeds` now needs `s.deliveries = false`. Customers with delivery alerts on would lose them. Remove the extra write, regenerate the bytes and rerun the check.

**Numbers.** [The gate contract](../../tests/CellGate/Contract.lean) counts visits with these two lines:

```text
assert boolAnd(persistentHash32(code) == expected, before < 1000), "wrong code or gate closed"
let next := cast(UInt 32, add(before, uint(1)))
```

`uint(1)` is a number in the contract text. A sum is wider than its parts: the largest `UInt 32` plus 1 is 4294967296, so the sum needs `cast` to fit into a `UInt 32` again. In [its proof](../../tests/CellGate/Proof.lean) `accepts` therefore gives the range three times with `fits_number`: for the old number and for the new one with the maximum 4294967295, and for the sum with 4294967296.

**Asserts.** `accept_entry` needs each condition in the form of the contract. For the assert above that is

```text
((H code).bytes == s.lock.bytes && decide (s.visits < 1000)) = true
```

and for `persistentHash32(code) == expected` alone `((H code).bytes == s.lock.bytes) = true`. If your rule says `s.visits ≤ 999`, first prove `s.visits < 1000` with `omega`. In the other direction `open_entry` gives you plain facts: `(H code).bytes = s.lock.bytes` and `s.visits < 1000`.

To show that a wrong code is refused, use `same_code`: two codes with the same private input are the same code. The gate does this in `wrong_code_refused`.

### What it covers

One entry at a time. The contract may have others. The entry takes private inputs only, reads cells first and then writes, and writes each cell at most once. Asserts, `let`, arithmetic and `persistentHash32` are fine. Cells are `Bool`, `UInt`, `Native` or `Bytes32`, and the contract has at most 15 state fields.

Other entries are refused by name:

| Message | What to do |
| --- | --- |
| `it stands under a 'when'` | Decide with an assert, or write the old value back. |
| `only cells and asserts are covered` | An entry that uses a map, counter or list needs another method. |
| `a second write to this cell`, `it comes after a write` | Compute the last value first and write once at the end. |
| `public circuit input`, `public circuit output` | Not covered. |
| `a constant Bytes32 is not covered` | Set it in the constructor. |
| `an entry that does not use a Bytes32 input is not covered` | Remove the input. |
| `the circuit has no rows for it` | Check the bytes against the entry you named. |
| `a circuit constraint the proof does not cover` | Find the named operation or wire in the circuit. Check the bytes before changing your rule. |

Repeat the byte writer command with `--check` at the end. If the bytes differ, regenerate them and rerun the proof. If they match, look for the named wire or operation. The proof method might lack a case.

A step number counts the reads, writes and asserts of the entry from the top. A `cast` that narrows a number counts as one more step, because it checks the range.

Do not write `open Noctium` in a proof file. It turns words such as `true`, `Bool` and `entry` into contract syntax, and Lean then says only `unexpected token`. Open single names.

[Next, require registration](calls.md)
