import proofs.EffectCallRows
import proofs.ConfidentialTokenMintAssignment

open Noctium Noctium.Verification.NativeRelation OpenZeppelinPort OpenZeppelinPort.ConfidentialTokenNative
open ConfidentialTokenMintNativeMeaning (Witness littleEndian ValidPoint)

private instance {α : Type} [DecidableEq α] (r : Except String α) (a : α) :
    Decidable (r = .ok a) := by
  cases r with
  | error => exact isFalse (by intro h; contradiction)
  | ok b =>
    exact if eq : b = a then isTrue (by rw [eq]) else isFalse (by intro h; cases h; contradiction)

private instance (ctx : EvalContext) (p : Nat × Nat) : Decidable (ValidPoint ctx p) := by
  unfold ValidPoint
  infer_instance

private instance (ctx : EvalContext) (w : Witness) (s : Step) :
    Decidable (Holds ctx (fun _ => zero) w s) := by
  cases s with
  | guardedInput => exact isTrue trivial
  | base r =>
    cases r <;> unfold Holds ConfidentialTokenBurnFrom.Relation.Holds <;> infer_instance

private instance (w : Witness) (s : Step) : Decidable (Tested w s) := by
  cases s with
  | guardedInput => unfold Tested; infer_instance
  | base r =>
    cases r <;> try exact isTrue trivial
    case shared r =>
      cases r <;> try exact isTrue trivial
      case scalar i => cases i <;> unfold Tested <;> infer_instance

private def identityPoint (p : Nat × Nat) : Except String (Nat × Nat) :=
  if p = (0, 1) then .ok p else .error "outside identity probe"

private def ctx : EvalContext where
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused"
  persistentHash32 := fun bytes =>
    if bytes = List.replicate 32 0 then
      .ok (littleEndian 73096749128902868514139628699825908059138759393165817866082543087809882214 31 ++ [37])
    else .error "outside zero block probe"
  jubjub := {
    pointValid := fun p => (identityPoint p).map fun _ => ()
    fromCoordinates := fun x y => identityPoint (x, y)
    mulGenerator := fun k => identityPoint (k, 1)
    mul := fun p k => if k = 0 then identityPoint p else .error "outside zero scalar probe"
    add := fun p q => (identityPoint p).bind fun _ => identityPoint q
    neg := identityPoint }

private def rowAccepts (values : List (String × Nat)) (rows : Array Lean.Json) :
    Except String _root_.Bool := do
  let steps ← EffectCall.decodeRows 0 [] [] rows.toList
  let valueAt := fun name => (values.lookup name).getD 0
  let digest := if (values.lookup "%lo").isSome then littleEndian (valueAt "%lo") 31 ++ [valueAt "%hi"]
    else littleEndian (valueAt "%x") 32
  let w : Witness := ⟨fun name => scalar (valueAt name), fun _ => (0,1),
    fun _ => ⟨valueAt "%x" % Jubjub.scalarOrder, Nat.mod_lt _ (by decide)⟩, fun _ => digest⟩
  return steps.all fun s => decide (Holds ctx (fun _ => zero) w s ∧ Tested w s)

private def families := ["bits", "wide", "not", "and", "or", "xor", "encode", "cond_select",
  "test_eq", "less_than", "mul", "add", "neg", "assert", "boolean", "scalar", "bytes",
  "impact", "guarded", "public_input", "conditional", "hash", "curve"]

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected row corpus")
  let lines ← IO.FS.lines path
  let mut passed := 0
  let mut seen := []
  for line in lines do
    let [family, assignment, raw, expected] := line.splitOn "\t" | throw (IO.userError "bad row case")
    let some values := (assignment.splitOn ",").mapM (fun pair => do
      let [name, n] := pair.splitOn "=" | none
      return (name, ← n.toNat?)) | throw (IO.userError "bad wire assignment")
    let rows ← IO.ofExcept ((Lean.Json.parse raw).bind Lean.Json.getArr?)
    let result := rowAccepts values rows
    if family != "bits" then
      if let .error reason := result then throw (IO.userError s!"{family} {assignment} is unread: {reason}")
    let accepted := result.toOption.getD _root_.Bool.false
    if toString accepted != expected then throw (IO.userError s!"{family} {assignment} VM={expected} Lean={repr result}")
    unless seen.contains (family, accepted) do seen := (family, accepted) :: seen
    if accepted then passed := passed + 1
  for family in families do
    for outcome in [Bool.true, Bool.false] do
      unless seen.contains (family, outcome) do throw (IO.userError s!"missing {family} {outcome}")
  IO.println s!"ZKIR {families.length} families, accepted {passed}, refused {lines.size - passed}, differences 0"
