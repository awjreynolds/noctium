import Noctium.EntryPointHash
import Noctium.Zkir.Meaning
import Noctium.Zkir.Row.Read

open Noctium Noctium.Verification.NativeRelation Lean
open Zkir (Constraint Kind Kinds Witness ValidPoint ValidDigest)
open Zkir.Constraint (Holds)

private def p := Field.modulus
private def d := 0x2a9318e74bfa2b48f5fd9207e6bd7fd4292d7f6d37579d2601065fd6d6343eb1

private def inverse (a : Nat) : Nat := Id.run do
  let mut (result, square) := (1, a)
  for i in [0:256] do
    if (p - 2).testBit i then result := result * square % p
    square := square * square % p
  return result

private def sum (a b : Nat × Nat) : Nat × Nat :=
  let c := d * (a.1 * b.1 % p) % p * (a.2 * b.2 % p) % p
  ((a.1 * b.2 + a.2 * b.1) % p * inverse ((1 + c) % p) % p,
    (a.2 * b.2 + a.1 * b.1) % p * inverse ((1 + p - c) % p) % p)

private def times (a : Nat × Nat) (n : Nat) : Nat × Nat := Id.run do
  let mut (result, double) := ((0, 1), a)
  for i in [0:n.log2 + 1] do
    if n.testBit i then result := sum result double
    double := sum double double
  return result

private def generator := times
  (0x62edcbb8bf3787c88b0f03ddd60a8187caf55d1b29bf81afe4b3d35df1a7adfe, 11) 8

private def point (a : Nat × Nat) : Except String (Nat × Nat) :=
  if Jubjub.pointValid a.1 a.2 then .ok a else .error "no point of the subgroup"

private def ctx (transient : Nat) : EvalContext where
  modulus := p
  poseidon2 _ _ _ := .ok transient
  persistentHash32 input :=
    .ok ((EntryPointHash.sha256Bytes ⟨(input.map UInt8.ofNat).toArray⟩).map UInt8.toNat)
  jubjub := {
    pointValid := fun a => (point a).map fun _ => ()
    fromCoordinates := fun x y => point (x, y)
    mulGenerator := fun n => .ok (times generator n)
    mul := fun a n => .ok (times a n)
    add := fun a b => .ok (sum a b)
    neg := fun a => .ok ((p - a.1) % p, a.2) }

private instance {α : Type} [DecidableEq α] (r : Except String α) (a : α) :
    Decidable (r = .ok a) := by
  cases r with
  | error => exact isFalse (by intro h; contradiction)
  | ok b =>
    exact if eq : b = a then isTrue (by rw [eq]) else isFalse (by intro h; cases h; contradiction)

private instance (packed : Option (List Nat)) (accepts : List Nat → Prop) [DecidablePred accepts] :
    Decidable (∃ bytes, packed = some bytes ∧ accepts bytes) := by
  cases packed with
  | none => exact isFalse (by rintro ⟨_, eq, _⟩; contradiction)
  | some found =>
    exact if h : accepts found then isTrue ⟨found, rfl, h⟩
      else isFalse (by rintro ⟨_, eq, holds⟩; cases eq; exact h holds)

private instance (ctx : EvalContext) (hash : Hash) (w : Witness) (row : Constraint) :
    Decidable (Holds ctx hash w row) := by
  cases row <;> unfold Holds <;> (try unfold ValidPoint) <;> (try unfold ValidDigest) <;>
    infer_instance

private def kindOf : String → Except String Kind
  | "Scalar<BLS12-381>" => .ok .field
  | "Bool" => .ok .bool
  | "Point<Jubjub>" => .ok .point
  | "Scalar<Jubjub>" => .ok .exponent
  | "Bytes<32>" => .ok .digest
  | other => .error s!"no kind for {other}"

private def resolved (kinds : Kinds) : List (Zkir.Row Zkir.Operand) → Except String (List Constraint)
  | [] => .ok []
  | row :: rest => do
    let (found, next) ← row.resolve kinds
    return found ++ (← resolved next rest)

private def decide? (json : Json) : Except String _root_.Bool := do
  let mut kinds : Kinds := []
  for input in (← (← json.getObjVal? "inputs").getArr?) do
    let #[name, type] := (← fromJson? input : Array String) | throw "an input is a name and a type"
    kinds ← kinds.define (← kindOf type) name
  let rows ← (← (← json.getObjVal? "rows").getArr?).toList.mapM Zkir.Row.read
  let steps ← resolved kinds rows
  let wires ← (← (← json.getObjVal? "wires").getObj?).toList.mapM fun (name, value) => do
    let cells ← (← (fromJson? value : Except String (List String))).mapM fun text =>
      text.toNat?.elim (throw s!"{name} is no number") pure
    return (name, cells)
  let some transient := (← json.getObjValAs? String "transient").toNat? | throw "no transient hash"
  let cell := fun name index => ((wires.lookup name).getD []).getD index 0
  let equal := steps.filterMap fun
    | .testEq (.reference a) (.reference b) dst => some (dst, bit (cell a 0 = cell b 0))
    | _ => none
  let helper := fun name => if name.startsWith "xor:" then equal.lookup name else none
  let w : Witness := {
    native := fun name => (helper name).getD (scalar (cell name 0))
    point := fun name => (cell name 0, cell name 1)
    exponent := fun name => ⟨cell name 0 % Jubjub.scalarOrder, Nat.mod_lt _ (by decide)⟩
    digest := fun name => (wires.lookup name).getD [] }
  return steps.all fun row => decide (Holds (ctx transient) (fun _ => scalar transient) w row)

private structure Tally where
  allowed : Nat := 0
  refused : Nat := 0
  different : Nat := 0

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the output of row_constraints")
  let mut kinds : List (String × Tally) := []
  for line in ← IO.FS.lines path do
    let json ← IO.ofExcept (Json.parse line)
    let text := fun name => IO.ofExcept (json.getObjValAs? String name)
    let truth := fun name => IO.ofExcept (json.getObjValAs? _root_.Bool name)
    let (kind, label) := (← text "kind", ← text "case")
    let holds ← match decide? json with
      | .ok holds => pure holds
      | .error reason => throw (IO.userError s!"{kind}, {label}: {reason}")
    let (accepted, expected) := (← truth "accepted", ← truth "expected")
    let old := (kinds.lookup kind).getD {}
    let mut new := old
    if holds != expected || accepted != expected then
      new := { old with different := old.different + 1 }
      IO.eprintln s!"DIFFERENCE {kind}, {label}: expected {expected}, Holds {holds}, constraints {accepted}"
    else if expected then new := { old with allowed := old.allowed + 1 }
    else new := { old with refused := old.refused + 1 }
    kinds := kinds.filter (·.1 != kind) ++ [(kind, new)]
  IO.println "| Row | Both allow | Both refuse | Difference |"
  IO.println "| --- | --- | --- | --- |"
  for (kind, tally) in kinds do
    IO.println s!"| {kind} | {tally.allowed} | {tally.refused} | {tally.different} |"
  let wrong := kinds.filter (·.2.different != 0)
  IO.println s!"{kinds.length - wrong.length} kinds agree, {wrong.length} do not"
  if kinds.isEmpty || !wrong.isEmpty then throw (IO.userError "the comparison failed")
