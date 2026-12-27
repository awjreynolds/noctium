import examples.BoundedScalars
import examples.openzeppelin.ConfidentialToken
import Noctium.Verification.ReuseApartLedger
import Noctium.Verification.ReuseEvaluator

/-! The shipped program against the program lowered with no reuse at all, on
contracts of this repository. -/
namespace ReuseFreeTests

-- Opening the namespace itself would activate the source DSL's keywords.
open Noctium (StateDecl Entrypoint Passes.pruneEntrypoint)
open Lean Noctium.Backend Noctium.Verification OpenZeppelinPort
open ReuseSemantics ReuseTwin ReuseEvaluator
open ShippedRewrites (defaultRewrites)

private def token (name : String) : Option Entrypoint :=
  ConfidentialToken.entrypoints.find? (·.name == name)

private def apply : Option Entrypoint := BoundedScalars.entrypoints.head?

private def planned (state : List StateDecl) (entry : Option Entrypoint) :
    Option (Entrypoint × Impact.Plan) := do
  let entry := Passes.pruneEntrypoint (← entry)
  return (entry, ← (Impact.lowerLedger state entry).toOption)

/-- The scope premise of `entrypoint_unshared`, for a call that a build accepts. -/
private def inScope (state : List StateDecl) (entry : Option Entrypoint) :
    Option _root_.Bool := do
  let _ ← (Zkir.lowerEntrypoint state (← entry) defaultRewrites).toOption
  let (pruned, plan) ← planned state entry
  return wellScoped .crypto pruned plan

#guard inScope BoundedScalars.state apply == some true
#guard inScope ConfidentialToken.state (token "burn") == some true
#guard inScope ConfidentialToken.state (token "transfer") == some true

private def guardedReads (entry : Option Entrypoint) : Option Nat := do
  let (_, plan) ← planned ConfidentialToken.state entry
  return plan.reads.countP (·.guard.isSome)

-- It also holds where a ledger read has a guard made from earlier reads.
#guard ["balanceOf", "allowance"].map (guardedReads ∘ token) == [some 1, some 2]
#guard inScope ConfidentialToken.state (token "balanceOf") == some true
#guard inScope ConfidentialToken.state (token "allowance") == some true

/-- A plan that lowers a guard before the read it names is out of scope. -/
private def misplaced : Option _root_.Bool := do
  let (entry, plan) ← planned ConfidentialToken.state (token "balanceOf")
  return wellScoped .crypto entry {plan with reads := plan.reads.reverse}

#guard misplaced == some false

section Rows

/-! The copy without reuse is not compiled code. The kernel evaluates it here,
and the rows it gives are read back as JSON for the executable evaluator. -/

/-- `BoundedScalars.apply` with no reuse. The kernel cannot finish evaluating
the plan of a token call, so this file compares rows for this contract alone. -/
private noncomputable def unshared : List Json := (do
  let (entry, plan) ← planned BoundedScalars.state apply
  return ((ReuseFree.lowerEntrypointBody entry plan).run {}).2.instructions.toList).getD []

private def headed (term : Lean.Expr) : MetaM (Name × Array Lean.Expr) := do
  let term ← ofExceptKernelException (Kernel.whnf (← getEnv) {} term)
  if let some number := term.rawNatLit? then return (.anonymous, #[mkRawNatLit number])
  let .const name _ := term.getAppFn | throwError "the kernel stopped at {term}"
  return (name, term.getAppArgs)

private def bytesOf (text : String) : List Nat := text.toByteArray.data.toList.map UInt8.toNat
private def numberOf (number : JsonNumber) : Nat := number.mantissa.toNat
private def itemsOf (items : Array Json) : List Json := items.toList
private def fieldsOf (fields : Std.TreeMap.Raw String Json compare) : List (String × Json) :=
  fields.toList
private def nameOf (field : String × Json) : String := field.1
private def valueOf (field : String × Json) : Json := field.2

private partial def readList (read : Lean.Expr → MetaM α) (term : Lean.Expr) :
    MetaM (List α) := do
  match ← headed term with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, head, tail]) => return (← read head) :: (← readList read tail)
  | (name, _) => throwError "{name} does not make a list"

private def readNat (term : Lean.Expr) : MetaM Nat := do
  match ← headed term with
  | (.anonymous, #[number]) => return number.rawNatLit?.getD 0
  | (``Nat.zero, _) => return 0
  | (name, _) => throwError "{name} does not make a number"

private def readText (term : Lean.Expr) : MetaM String := do
  let bytes ← readList readNat (.app (mkConst ``bytesOf) term)
  let some text := String.fromUTF8? ⟨(bytes.map UInt8.ofNat).toArray⟩ | throwError "not UTF-8"
  return text

private partial def readJson (term : Lean.Expr) : MetaM Json := do
  match ← headed term with
  | (``Json.null, _) => return .null
  | (``Json.str, #[text]) => return .str (← readText text)
  | (``Json.num, #[number]) => return .num (← readNat (.app (mkConst ``numberOf) number))
  | (``Json.arr, #[items]) =>
    return .arr (← readList readJson (.app (mkConst ``itemsOf) items)).toArray
  | (``Json.obj, #[fields]) =>
    return Json.mkObj (← readList (fun field =>
      return (← readText (.app (mkConst ``nameOf) field),
        ← readJson (.app (mkConst ``valueOf) field))) (.app (mkConst ``fieldsOf) fields))
  | (name, _) => throwError "{name} does not make a row of this program"

private def rows (rewrites : Zkir.Rewrites) : Option (List Json) := do
  let program ← (Zkir.lowerEntrypoint BoundedScalars.state (← apply) rewrites).toOption
  return (← (Native.arrayField program "instructions").toOption).toList

private def stoppedAt (program : List Json) (publicStream privateStream : List Nat)
    (opcode : String) (bits : Option Nat := none) : _root_.Bool :=
  match ({publicStream, privateStream} : Machine).run program with
  | .ok _ => false
  | .error index =>
    match program[index]? with
    | none => false
    | some row => row.getObjValD "op" == toJson opcode &&
        bits.all (fun width => row.getObjValD "bits" == toJson width)

private def accepted (program : List Json) (publicStream privateStream : List Nat) :
    _root_.Bool :=
  match ({publicStream, privateStream} : Machine).run program with
  | .ok last => accepts last.values program
  | .error _ => false

-- With no reuse the program has more rows than the compiler lowers, and more
-- than it ships. One evaluator accepts and rejects the same streams for each.
run_meta do
  let some lowered := rows .disabled | throwError "the baseline build is rejected"
  let some shipped := rows defaultRewrites | throwError "the ordinary build is rejected"
  let unshared ← readList readJson (mkConst ``unshared)
  unless [shipped, lowered, unshared].map List.length == [35, 37, 39] do
    throwError "row counts are {[shipped, lowered, unshared].map List.length}"
  for program in [shipped, lowered, unshared] do
    unless accepted program [300, 0] [100, 200] do throwError "a right sum is rejected"
    unless stoppedAt program [301, 0] [100, 200] "assert" do throwError "wrong sum refusal"
    unless stoppedAt program [300, 0] [256, 44] "constrain_bits" (some 8) do throwError "wide operand refusal"

end Rows

/-- An executable evaluator meets both rules, so the scope check is the only
premise left for an accepted call. `nativeRows` gives no result for curve and
hash rows, so for a token call it accepts no assignment of either program. -/
example {state : List StateDecl} {entry : Entrypoint} {program : Json}
    (accepted : Zkir.lowerEntrypoint state entry defaultRewrites = .ok program) :
    ∃ plan rows, Impact.lowerLedger state (Passes.pruneEntrypoint entry) = .ok plan ∧
      Native.arrayField program "instructions" = .ok rows ∧
      (wellScoped .crypto (Passes.pruneEntrypoint entry) plan = true →
        Unshared nativeRows rows.toList
          ((ReuseFree.lowerEntrypointBody (Passes.pruneEntrypoint entry) plan).run
            {}).2.instructions.toList) := by
  obtain ⟨plan, rows, planned, shipped, same⟩ := entrypoint_unshared accepted
  exact ⟨plan, rows, planned, shipped, fun inScope =>
    same inScope nativeRows nativeRows_lawful nativeRows_range⟩

/-- info: 'Noctium.Verification.ReuseTwin.circuit_unshared'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms circuit_unshared

/-- info: 'Noctium.Verification.ReuseTwin.entrypoint_unshared'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entrypoint_unshared

/-- info: 'Noctium.Verification.ReuseEvaluator.nativeRows_lawful'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nativeRows_lawful

end ReuseFreeTests
