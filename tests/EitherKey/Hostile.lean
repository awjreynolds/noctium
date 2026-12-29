import examples.EitherKey.Contract
import tests.EitherKey.Attempt
import tests.EitherKey.Control

namespace EitherKeyHostile

open EitherKeyRules EitherKeyTest Lean
open Noctium (EvalContext)
open Noctium.Verification.NativeRelation (Hash Scalar one scalar zero)
open Noctium.EffectCall (unsharedRows)
open OpenZeppelinPort.ConfidentialTokenNative (Holds Step)
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness)

def covered : Step → Bool
  | .base (.shared (.scalar _)) | .base (.shared (.guardedImpact ..))
  | .base (.shared (.persistentHash ..)) | .base (.shared (.bytesIntoNatives ..))
  | .guardedInput .. => true
  | _ => false

theorem holds_accepts {ctx : EvalContext} {hash : Hash} {w : Witness} {row : Step}
    (inside : covered row = true) (holds : Holds ctx hash w row) :
    accepts ctx hash w row = true := by
  unfold covered at inside
  split at inside <;> try contradiction
  · exact decide_eq_true (holds :)
  · exact decide_eq_true (holds :)
  · obtain ⟨bytes, found, hashed, valid⟩ := holds
    simp only [accepts, found, hashed, decide_eq_true_eq]
    exact ⟨trivial, valid⟩
  · exact decide_eq_true (holds :)
  · rfl

theorem accepts_iff {ctx : EvalContext} {hash : Hash} {w : Witness} {row : Step}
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

def refusedRows (rows : List Step) (w : Wires) : List Nat :=
  let w := witness w
  (rows.zipIdx.filter fun (row, _) => !accepts (context sha256) transient w row).map (·.2)

def scenario (rows : List Step) (json : Json) : Except String Json := do
  let base := Std.HashMap.ofList (← wires (← json.getObjVal? "wires"))
  let verdicts ← (← (← json.getObjVal? "cases").getArr?).mapM fun case => do
    let changed ← wires (← case.getObjVal? "changed")
    unless changed.all fun (name, _) => base.contains name do throw "an unknown wire"
    return toJson (refusedRows rows (base.insertMany changed))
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
