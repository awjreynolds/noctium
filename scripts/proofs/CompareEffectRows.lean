import Noctium.Zkir.Meaning
import Noctium.Zkir.Row.Read

open Noctium Noctium.Verification.NativeRelation
open Zkir (Constraint Witness littleEndian ValidPoint ValidDigest)
open Zkir.Constraint (Holds Tested)

private instance {α : Type} [DecidableEq α] (r : Except String α) (a : α) :
    Decidable (r = .ok a) := by
  cases r with
  | error => exact isFalse (by intro h; contradiction)
  | ok b =>
    exact if eq : b = a then isTrue (by rw [eq]) else isFalse (by intro h; cases h; contradiction)

private instance (ctx : EvalContext) (p : Nat × Nat) : Decidable (ValidPoint ctx p) := by
  unfold ValidPoint
  infer_instance

private instance (bytes : List Nat) : Decidable (ValidDigest bytes) := by
  unfold ValidDigest
  infer_instance

private instance (packed : Option (List Nat)) (ctx : EvalContext) (digest : List Nat) :
    Decidable (∃ bytes, packed = some bytes ∧
      ctx.persistentHash32 bytes = .ok digest ∧ ValidDigest digest) := by
  cases packed with
  | none => exact isFalse (by rintro ⟨_, eq, _⟩; contradiction)
  | some found =>
    exact if h : ctx.persistentHash32 found = .ok digest ∧ ValidDigest digest then
      isTrue ⟨found, rfl, h⟩ else isFalse (by rintro ⟨_, eq, valid⟩; cases eq; exact h valid)

private instance (ctx : EvalContext) (w : Witness) (s : Constraint) :
    Decidable (Holds ctx (fun _ => zero) w s) := by
  cases s <;> unfold Holds <;> infer_instance

private instance (w : Witness) (s : Constraint) : Decidable (Tested w s) := by
  unfold Tested
  split <;> infer_instance

private def identityPoint (p : Nat × Nat) : Except String (Nat × Nat) :=
  if p = (0, 1) then .ok p else .error "outside identity probe"

private def ctx : EvalContext where
  modulus := Field.modulus
  poseidon2 := fun domain a b =>
    if (domain, a, b) = (1, 2, 3) then
      .ok 16323296787651812390833595953902584438731345731750798730514972659803187358587
    else if (domain, a, b) = (1, Field.modulus - 1, 3) then
      .ok 20090382441786648079153164946143886139146131373915799024781785042204135269804
    else if (domain, a, b) = (2 ^ 64 + 1, 2, 3) then
      .ok 13818309409594261254216237887941328612046894201225632520597308487865984926402
    else .error "outside ordered triple probe"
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
  let steps ← Zkir.resolveRows 0 [] (← rows.toList.mapM Zkir.Row.read)
  let valueAt := fun name => (values.lookup name).getD 0
  let digest := if (values.lookup "%lo").isSome then littleEndian (valueAt "%lo") 31 ++ [valueAt "%hi"]
    else littleEndian (valueAt "%x") 32
  let w : Witness := ⟨fun name => scalar (valueAt name), fun _ => (0,1),
    fun _ => ⟨valueAt "%x" % Jubjub.scalarOrder, Nat.mod_lt _ (by decide)⟩, fun _ => digest⟩
  return steps.all fun s => decide (Holds ctx (fun _ => zero) w s ∧ Tested w s)

private def families := ["bits", "wide", "not", "and", "or", "xor", "encode", "cond_select",
  "test_eq", "less_than", "mul", "add", "neg", "assert", "boolean", "scalar", "bytes",
  "impact", "guarded", "public_input", "conditional", "hash", "transient_hash", "literal_bool", "curve"]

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
