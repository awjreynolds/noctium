import examples.EitherKey.Contract
import tests.EitherKey.Attempt
import tests.EitherKey.Control

namespace EitherKeyHostile

open EitherKeyRules EitherKeyTest Lean
open Noctium (EvalContext)
open Noctium.Verification.NativeRelation (Hash Scalar one scalar zero)
open Noctium.EffectCall (execute published unsharedRows)
open Noctium.Zkir (Constraint)
open Noctium.Zkir.Constraint (Holds)
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness littleEndian)

def covered : Constraint → Bool
  | .fromCoordinates .. | .intoCoordinates .. | .scalarFromNative .. | .mulGenerator ..
  | .pointMul .. | .pointAdd .. | .pointNeg .. | .pointTest .. | .toBytes ..
  | .encode .. | .poseidon .. => false
  | _ => true

theorem decided_covered {ctx : EvalContext} {hash : Hash} {w : Witness} {row : Constraint}
    (inside : covered row = true)
    (other : ∀ alignment inputs dst, row ≠ .persistentHash alignment inputs dst) :
    ∃ decided, decided? ctx hash w row = some decided := by
  cases row with
  | persistentHash alignment inputs dst => exact absurd rfl (other alignment inputs dst)
  | _ => first
    | exact ⟨_, rfl⟩
    | exact absurd inside Bool.false_ne_true

theorem holds_accepts {ctx : EvalContext} {hash : Hash} {w : Witness} {row : Constraint}
    (inside : covered row = true) (holds : Holds ctx hash w row) :
    accepts ctx hash w row = true := by
  unfold accepts
  split
  · obtain ⟨bytes, found, hashed, valid⟩ := holds
    simp only [found, hashed, decide_eq_true_eq]
    exact ⟨trivial, valid⟩
  · rename_i other
    obtain ⟨decided, found⟩ := decided_covered (ctx := ctx) (hash := hash) (w := w) inside other
    rw [found]
    exact @decide_eq_true _ decided holds

theorem accepts_iff {ctx : EvalContext} {hash : Hash} {w : Witness} {row : Constraint}
    (inside : covered row = true) : accepts ctx hash w row = true ↔ Holds ctx hash w row :=
  ⟨accepts_holds, holds_accepts inside⟩

abbrev Wires := Std.HashMap String (Array Nat)

def hexadecimal (text : String) : Except String Nat :=
  text.foldl (init := .ok 0) fun total digit => do
    let place := "0123456789abcdef".toList.idxOf digit
    if place < 16 then return (← total) * 16 + place else throw s!"not a digit in {text}"

def wires (json : Json) : Except String (List (String × Array Nat)) := do
  (← json.getObj?).toList.mapM fun (name, value) =>
    return (name, ← (← value.getArr?).mapM fun item => item.getStr? >>= hexadecimal)

def witness (w : Wires) : Witness where
  native name := scalar ((w.getD name #[]).getD 0 0)
  point _ := (0, 0)
  exponent _ := ⟨0, by decide⟩
  digest name := (w.getD name #[]).toList

def transient : Hash := fun _ => one

def refusedRows (rows : List Constraint) (w : Wires) : List Nat :=
  let w := witness w
  (rows.zipIdx.filter fun (row, _) => !accepts (context sha256) transient w row).map (·.2)

deriving instance BEq for Noctium.EffectCall.Node, Noctium.EffectCall.Machine

def fingerprint (w : Wires) (name : String) : Except String Bytes32 := do
  let some high := (w.get? s!"%input__noctium_bytes_{name}_0").bind (·[0]?) | throw "no high limb"
  let some low := (w.get? s!"%input__noctium_bytes_{name}_1").bind (·[0]?) | throw "no low limb"
  let bytes := littleEndian low 31 ++ [high]
  unless (packed bytes).bytes == bytes do throw s!"{name} is no fingerprint"
  return packed bytes

def startState (w : Wires) : Except String Switch := do
  match w.get? "%input_already" with
  | some #[0] => return ⟨← fingerprint w "a", ← fingerprint w "b", false⟩
  | some #[1] => return ⟨← fingerprint w "a", ← fingerprint w "b", true⟩
  | _ => throw "the start state is not a flag"

def ledgerStep (rows : List Constraint) (start : Switch) (w : Wires) : String :=
  match execute (published (witness w) rows) (machine start) with
  | none => "refused"
  | some final => if final == machine start.stop then "stops" else "another end state"

def scenario (rows : List Constraint) (json : Json) : Except String Json := do
  let base := Std.HashMap.ofList (← wires (← json.getObjVal? "wires"))
  let start ← startState base
  let verdicts ← (← (← json.getObjVal? "cases").getArr?).mapM fun case => do
    let changed ← wires (← case.getObjVal? "changed")
    unless changed.all fun (name, _) => base.contains name do throw "an unknown wire"
    let w := base.insertMany changed
    let refused := refusedRows rows w
    let step := if refused.isEmpty then ledgerStep rows start w else "not asked"
    return Json.mkObj [("rows", toJson refused), ("ledger", step)]
  return .arr verdicts

def emission (name : String) : Except String Noctium.Verification.ArtifactBytes.Bytes := do
  let contract := if name == "EitherKey" then EitherKey else EitherKeyControl
  unless contract.name == name do throw s!"no contract {name}"
  let [call] := contract.entrypoints | throw "one export expected"
  emitted contract call

def judge (json : Json) : Except String Json := do
  let name ← json.getObjValAs? String "contract"
  let circuit ← emission name
  let digest ← json.getObjValAs? String "digest"
  unless Noctium.EntryPointHash.sha256Hex ⟨circuit.toArray⟩ == digest do
    throw s!"{name}: the harness read another file"
  let rows ← unsharedRows circuit
  unless rows.all covered do throw s!"{name}: a row without a decision"
  unless rows.length == (← (← json.getObjVal? "rows").getArr?).size do throw "another row count"
  let scenarios ← (← (← json.getObjVal? "scenarios").getArr?).mapM (scenario rows)
  return Json.mkObj [("contract", name), ("digest", digest), ("refused", .arr scenarios)]

#eval show IO Unit from do
  let some file ← IO.getEnv "EITHER_KEY_HOSTILE" | throw (IO.userError "no report to judge")
  let report ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let judged ← IO.ofExcept do (← report.getArr?).mapM judge
  IO.FS.writeFile (file ++ ".lean") (Json.arr judged).compress

run_cmd do
  for used in ← collectAxioms ``accepts_iff do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains used do
      throwError "unapproved axiom {used}"

end EitherKeyHostile
