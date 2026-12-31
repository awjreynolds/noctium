import Noctium.Frontend
import Noctium.Verification.EntryTactic

open scoped Noctium
open Noctium Noctium.Verification.Entry

namespace EntryTacticTests

noctium_circuit moveInputs where
  public account : Native
  public amount : UInt 32
end

noctium_circuit secretInputs where
  public confirm : Bool
  private ticket : Native
  output doubled : UInt 32 := disclose(cast(UInt 32, add(cast(UInt 8, 4), cast(UInt 8, 3))))
  assert ticket == 73, "invalid ticket"
end

noctium_contract Store where
  cell left : UInt 32
  cell flag : Bool
  map balances : Native => UInt 32
  constructor() where
    initialize left := 5
    initialize flag := false
  end
  entry spend uses moveInputs where
    read left as before
    assert amount <= before, "too much"
    write left := cast(UInt 32, before - amount)
  end
  entry spendUnchecked uses moveInputs where
    read left as before
    when amount <= before write left := cast(UInt 32, before - amount)
  end
  entry spendTwice uses moveInputs where
    read left as before
    assert amount <= before, "too much"
    write left := cast(UInt 32, before - amount)
    read left as middle
    assert amount <= middle, "too much"
    write left := cast(UInt 32, middle - amount)
  end
  entry spendUnpaid uses moveInputs where
    read left as before
    assert amount <= before, "too much"
    write left := before
  end
  entry unlock uses secretInputs where
    write flag := confirm
  end
end

abbrev limit := 4294967295
abbrev spend := Store.entrypoints[0]'(by decide)
abbrev spendUnchecked := Store.entrypoints[1]'(by decide)
abbrev spendTwice := Store.entrypoints[2]'(by decide)
abbrev spendUnpaid := Store.entrypoints[3]'(by decide)
abbrev unlock := Store.entrypoints[4]'(by decide)

variable {ctx : EvalContext} {inputs outputs : EvalEnv} {before after : LedgerState}

def amountIn (inputs : EvalEnv) (amount : Nat) : Prop :=
  inputs.lookup "amount" = some (.uint limit amount)

def Takes (inputs : EvalEnv) (before after : LedgerState) : Prop :=
  ∃ held amount, before.cells.lookup "left" = some (.uint limit held) ∧
    amountIn inputs amount ∧ amount ≤ held ∧
    after.cells.lookup "left" = some (.uint limit (held - amount))

set_option hygiene false in
local macro "prove_takes" : tactic => `(tactic| (
  open_entry h
  exact ⟨_, _, before_stored, (ref_ok amount_given).1, checked_1, by simp [after_is]⟩))

theorem spend_takes (h : spend.run ctx inputs before = .ok (outputs, after)) :
    Takes inputs before after := by
  prove_takes

/--
error: unsolved goals
-/
#guard_msgs (error, substring := true) in
example (h : spendUnpaid.run ctx inputs before = .ok (outputs, after)) :
    Takes inputs before after := by
  prove_takes

theorem spendTwice_takes (h : spendTwice.run ctx inputs before = .ok (outputs, after)) :
    ∃ held amount, before.cells.lookup "left" = some (.uint limit held) ∧
      amountIn inputs amount ∧ 2 * amount ≤ held ∧
      after.cells.lookup "left" = some (.uint limit (held - 2 * amount)) := by
  open_entry h
  refine ⟨_, _, before_stored, (ref_ok amount_given).1, by omega, ?_⟩
  simp [after_is]
  omega

theorem unlock_needs_ticket (h : unlock.run ctx inputs before = .ok (outputs, after)) :
    inputs.lookup "ticket" = some (.native 73) ∧
      outputs.lookup "doubled" = some (.uint limit 7) := by
  open_entry h
  rw [← input_checked_1]
  exact ⟨(ref_ok ticket_given).1, by simp [outputs_are]⟩

theorem unchecked_has_two_cases
    (h : spendUnchecked.run ctx inputs before = .ok (outputs, after)) :
    ∃ held next, before.cells.lookup "left" = some (.uint limit held) ∧
      after.cells.lookup "left" = some (.uint limit next) ∧ next ≤ held := by
  open_entry h
  case left_active =>
    exact ⟨_, before_value - amount_value, before_stored, by simp [after_is], Nat.sub_le _ _⟩
  case left_inactive =>
    exact ⟨_, _, before_stored, by simpa [after_is] using before_stored, Nat.le_refl _⟩

def stub : EvalContext where
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused"

def fiveLeft : LedgerState where
  cells := [("left", .uint limit 5), ("flag", .bool _root_.Bool.false)]
  maps := [("balances", [])]

def sixAsked : EvalEnv := [("account", .native 1), ("amount", .uint limit 6)]

theorem unchecked_does_not_need_enough : ¬ ∀ {ctx inputs before outputs after},
    spendUnchecked.run ctx inputs before = .ok (outputs, after) →
      ∃ held amount, before.cells.lookup "left" = some (.uint limit held) ∧
        amountIn inputs amount ∧ amount ≤ held := by
  intro rule
  have accepted : (spendUnchecked.run stub sixAsked fiveLeft).isOk = _root_.Bool.true := by
    decide +kernel
  cases ran : spendUnchecked.run stub sixAsked fiveLeft with
  | error => simp [ran, Except.isOk, Except.toBool] at accepted
  | ok =>
    obtain ⟨held, amount, stored, given, enough⟩ := rule ran
    cases stored
    cases given
    contradiction

/--
error: unsolved goals
-/
#guard_msgs (error, substring := true) in
example (h : spendUnchecked.run ctx inputs before = .ok (outputs, after)) :
    ∃ held amount, before.cells.lookup "left" = some (.uint limit held) ∧
      amountIn inputs amount ∧ amount ≤ held := by
  open_entry h
  case left_active => exact ⟨_, _, before_stored, (ref_ok amount_given).1, left_active⟩

elab "expect_goals " expected:num : tactic => do
  let found := (← Lean.Elab.Tactic.getGoals).length
  unless found == expected.getNat do throwError "expected {expected.getNat} goals, found {found}"

theorem siblings_stay_apart (h : spend.run ctx inputs before = .ok (outputs, after)) :
    True ∧ inputs = inputs := by
  constructor
  open_entry h
  expect_goals 2
  · trivial
  guard_target =ₛ inputs = inputs
  rfl

theorem cases_keep_the_sibling
    (h : spendUnchecked.run ctx inputs before = .ok (outputs, after)) :
    True ∧ inputs = inputs := by
  constructor
  open_entry h
  expect_goals 3
  · trivial
  · trivial
  guard_target =ₛ inputs = inputs
  rfl

/--
error: unsolved goals
-/
#guard_msgs (error, substring := true) in
example (h : spendUnchecked.run ctx inputs before = .ok (outputs, after)) : True ∧ False := by
  constructor
  open_entry h
  · trivial
  · trivial

theorem typed_hash_bytes {env : EvalEnv} {environment : Types.CompositeEnv}
    {type : Types.CompositeType} {values : List (Sigma Expr)} {bytes digest : List Nat}
    (encoded : persistentHashPreimage ctx env environment type values = .ok bytes)
    (hashed : (Expr.persistentHashFab environment type values).eval ctx env = .ok digest) :
    ctx.persistentHash32 bytes = .ok digest := by
  open_value hashed
  assumption

theorem sum_below_modulus {x y value : Nat} {env : EvalEnv}
    (first : (Expr.ref (ty := .uint limit) "x").eval ctx env = .ok x)
    (second : (Expr.ref (ty := .uint limit) "y").eval ctx env = .ok y)
    (sum : (Expr.uadd (m := limit) (n := limit) (.ref "x") (.ref "y")).eval ctx env =
      .ok value) : x + y < ctx.modulus := by
  open_value sum
  exact sum_fits.2

theorem product_below_modulus {x y value : Nat} {env : EvalEnv}
    (first : (Expr.ref (ty := .uint limit) "x").eval ctx env = .ok x)
    (second : (Expr.ref (ty := .uint limit) "y").eval ctx env = .ok y)
    (product : (Expr.umul (m := limit) (n := limit) (.ref "x") (.ref "y")).eval ctx env =
      .ok value) : x * y < ctx.modulus := by
  open_value product
  exact product_fits.2

def bare (effects : List Effect) : Entrypoint where
  name := "bare"
  circuit := {name := "bare"}
  effects := effects

theorem no_guard_list
    (h : (bare [.readCell "left" "before" (.uint limit)]).run ctx inputs before =
      .ok (outputs, after)) : ∃ held, before.cells.lookup "left" = some (.uint limit held) := by
  open_entry h
  exact ⟨_, before_stored⟩

theorem no_effects (h : (bare []).run ctx inputs before = .ok (outputs, after)) :
    after = before.resetCallEffects := by
  open_entry h
  exact after_is

def reading (effect : Effect) (guard : Option (Expr .bool)) : Entrypoint where
  name := "reading"
  circuit := {name := "reading", inputs := [⟨"key", .bytes 32, .«public», {}⟩]}
  effects := [.readCell "left" "before" (.uint limit), effect]
  effectGuards := [none, guard]

def counting := reading (.counterRead "visits" "seen" []) none

/--
error: open_entry stops at step 2 of 2, 'counterRead' of 'visits' as 'seen': no rule opens the effect 'counterRead'.
Prove what a successful 'counterRead' does and mark that theorem with @[entry_rule]. The theorems in Noctium/Verification/EntryValues.lean, EntrySteps.lean and EntryGuards.lean show the form.
The fact that is left to open:
  runEffectWithEnv ctx (Effect.counterRead "visits" "seen" [])
      (("before", Value.pack (Ty.uint 4294967295) before_value) :: inputs) before.resetCallEffects =
    Except.ok (middle_env, middle_state)
-/
#guard_msgs in
example (h : counting.run ctx inputs before = .ok (outputs, after)) : True := by
  open_entry h

def lookingWhen :=
  reading (.readMember "balances" "known" .native (.uint limit) (.native 1)) (some (.ref "ready"))

/--
error: open_entry stops at step 2 of 2, 'readMember' of 'balances' as 'known': no rule opens the effect 'readMember' under a 'when' condition.
Prove what a successful 'readMember' does and mark that theorem with @[entry_rule]. The theorems in Noctium/Verification/EntryValues.lean, EntrySteps.lean and EntryGuards.lean show the form.
The fact that is left to open:
  runEffectsWithGuardsAndEnv ctx [Effect.readMember "balances" "known" Ty.native (Ty.uint 4294967295) (Expr.native 1)]
      [some (Expr.ref "ready")] (("before", Value.pack (Ty.uint 4294967295) before_value) :: inputs)
      before.resetCallEffects =
    Except.ok (middle_env, middle_state)
-/
#guard_msgs in
example (h : lookingWhen.run ctx inputs before = .ok (outputs, after)) : True := by
  open_entry h

def firstByte := reading
  (.require (.eq (.bytesAt (length := 32) (.ref "key") 0) (.uint 255 1))) none

/--
error: open_entry stops at step 2 of 2, 'require' number 1: no rule opens the expression 'bytesAt' in
  (Expr.ref "key").bytesAt 0
Prove what a successful 'bytesAt' does and mark that theorem with @[entry_rule]. The theorems in Noctium/Verification/EntryValues.lean, EntrySteps.lean and EntryGuards.lean show the form.
The fact that is left to open:
  Expr.eval ctx (("before", Value.pack (Ty.uint 4294967295) before_value) :: inputs) ((Expr.ref "key").bytesAt 0) =
    Except.ok checked_1_x
-/
#guard_msgs in
example (h : firstByte.run ctx inputs before = .ok (outputs, after)) : True := by
  open_entry h

def flagAsNumber := reading
  (.require (.eq (.cast .native (.ref (ty := .bool) "key")) (.native 1))) none

/--
error: open_entry stops at step 2 of 2, 'require' number 1: no rule opens the expression 'cast' in
  Expr.cast Ty.native (Expr.ref "key")
Prove what a successful 'cast' does and mark that theorem with @[entry_rule]. The theorems in Noctium/Verification/EntryValues.lean, EntrySteps.lean and EntryGuards.lean show the form.
The fact that is left to open:
  Expr.eval ctx (("before", Value.pack (Ty.uint 4294967295) before_value) :: inputs)
      (Expr.cast Ty.native (Expr.ref "key")) =
    Except.ok checked_1_x
-/
#guard_msgs in
example (h : flagAsNumber.run ctx inputs before = .ok (outputs, after)) : True := by
  open_entry h

def unnamed := reading (.require (.ref "nobody")) none

/--
error: open_entry stops at step 2 of 2, 'require' number 1: no input or earlier step defines "nobody"
-/
#guard_msgs in
example (h : unnamed.run ctx inputs before = .ok (outputs, after)) : True := by
  open_entry h

/--
error: open_entry needs a fact about one successful call: call.run ctx inputs before = .ok (outputs, after)
-/
#guard_msgs in
example (h : inputs = outputs) : True := by
  open_entry h

/--
info: effects [readContractAddress,
 claimContractCall,
 claimShielded,
 mintShielded,
 mintUnshielded,
 incUnshieldedInputs,
 incUnshieldedOutputs,
 claimUnshieldedCoinSpend,
 requireContractCaller,
 checkpoint,
 readCaller,
 readTokenBalance,
 blockTimeCompare,
 emitEvent,
 readPath,
 memberPath,
 memberRecordSet,
 readRecordMap,
 readRecordMapComposite,
 memberRecordMap,
 writeRecordMap,
 writeRecordMapComposite,
 removeRecordMap,
 mapIsEmpty,
 mapSize,
 counterRead,
 counterLessThan,
 numberedInsert,
 counterBound,
 counterAdjust,
 counterReset,
 insertPath,
 writePath,
 readCompositePath,
 writeCompositePath,
 listLength,
 listHead,
 listPushFront,
 listPopFront,
 listReset,
 merkleTreeIsFull,
 merkleTreeCheckRoot,
 merkleTreeInsertHash,
 merkleTreeInsertHashIndex,
 merkleTreeReset,
 merkleTreeResetHistory,
 merkleTreeIsFullAt,
 merkleTreeCheckRootAt,
 merkleTreeInsertHashAt,
 merkleTreeInsertHashIndexAt,
 merkleTreeResetAt,
 merkleTreeResetHistoryAt,
 emptyMapPath,
 setInsert,
 setInsertRecord,
 removeRecordSet,
 removePath,
 shielded]
---
info: guards [readMember,
 readContractAddress,
 requireAbsent,
 claimContractCall,
 claimShielded,
 mintShielded,
 mintUnshielded,
 incUnshieldedInputs,
 incUnshieldedOutputs,
 claimUnshieldedCoinSpend,
 requireContractCaller,
 checkpoint,
 readCaller,
 readTokenBalance,
 blockTimeCompare,
 emitEvent,
 readPath,
 memberPath,
 memberRecordSet,
 readRecordMap,
 readRecordMapComposite,
 memberRecordMap,
 writeRecordMap,
 writeRecordMapComposite,
 removeRecordMap,
 mapIsEmpty,
 mapSize,
 counterRead,
 counterLessThan,
 numberedInsert,
 counterBound,
 counterAdjust,
 counterReset,
 insertPath,
 writePath,
 readCompositePath,
 writeCompositePath,
 listLength,
 listHead,
 listPushFront,
 listPopFront,
 listReset,
 merkleTreeIsFull,
 merkleTreeCheckRoot,
 merkleTreeInsertHash,
 merkleTreeInsertHashIndex,
 merkleTreeReset,
 merkleTreeResetHistory,
 merkleTreeIsFullAt,
 merkleTreeCheckRootAt,
 merkleTreeInsertHashAt,
 merkleTreeInsertHashIndexAt,
 merkleTreeResetAt,
 merkleTreeResetHistoryAt,
 emptyMapPath,
 setInsert,
 setInsertRecord,
 removeRecordSet,
 removePath,
 shielded]
---
info: values [bytesField,
 bytesAt,
 opaqueBytesProjection,
 opaqueStringProjection,
 opaqueBytesEmpty,
 opaqueStringEmpty,
 bytesLiteral,
 reverseBytes,
 sliceBytes,
 concatBytes,
 sha256,
 sha512,
 keccak256,
 keccak256Secp256k1Point,
 reverseBytes32,
 persistentHashVector32,
 persistentHashNative,
 persistentHashNativeVector,
 toBytes32,
 fromBytes32,
 fromBytes,
 jubjubScalarFromNative,
 jubjubScalarToNative,
 jubjubMulGenerator,
 jubjubMul,
 jubjubAdd,
 jubjubNeg,
 jubjubCoordinate,
 jubjubFromCoordinates,
 hashToCurve,
 hashToCurveFab,
 foreignBase,
 foreignScalar,
 foreignPoint,
 foreignEncodedField,
 foreignUnary,
 foreignBinary,
 foreignToBytes,
 foreignFromBytes,
 inv,
 poseidon2,
 transientHash,
 transientHashFab,
 sha512Fab,
 keccak256Fab,
 persistentCommitFab,
 transientCommitFab]
-/
#guard_msgs (whitespace := lax) in
run_cmd do
  let short (names : List Lean.Name) := names.map (·.componentsRev.head!)
  Lean.logInfo m!"effects {short (← Lean.Elab.Command.liftCoreM (withoutRule .effect))}"
  Lean.logInfo m!"guards {short (← Lean.Elab.Command.liftCoreM (withoutRule .guard))}"
  Lean.logInfo m!"values {short (← Lean.Elab.Command.liftCoreM (withoutRule .value))}"

run_cmd do
  for root in [``spend_takes, ``spendTwice_takes, ``unlock_needs_ticket,
      ``unchecked_has_two_cases, ``unchecked_does_not_need_enough, ``siblings_stay_apart,
      ``cases_keep_the_sibling, ``typed_hash_bytes, ``sum_below_modulus, ``product_below_modulus] do
    for used in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains used do
        throwError "unapproved axiom {used} in {root}"

end EntryTacticTests
