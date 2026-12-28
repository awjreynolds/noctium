import Noctium.Backend.Impact
import Noctium.Semantics
import Noctium.Verification.ImpactPreviewGas

open Noctium
open Noctium.Backend.Impact

private def boundaryState : List StateDecl :=
  [{name := "cell", kind := .cell .native}]

private def boundaryEntry : Entrypoint := {
  name := "boundaryEntry"
  circuit := {
    name := "boundaryEntry"
    inputs := [{name := "enabled", ty := .bool, visibility := .«public»}]}
  effects := [
    .readCell "cell" "before" .native,
    .require (.bool true),
    .writeCell "cell" .native (.native 2)]
  effectGuards := [none, none, some (.ref "enabled")]
}

example (state : List StateDecl) (entry : Entrypoint) :
    lower state entry = (lowerWithEffectBoundaries state entry).map Prod.fst := rfl

#guard match lowerWithEffectBoundaries boundaryState boundaryEntry with
  | .ok (plan, boundaries) =>
    boundaries == [5, 5, 8] && plan.operations.length == 8 &&
      (match lower boundaryState boundaryEntry with
      | .ok ordinary => ordinary.operations.length == plan.operations.length
      | .error _ => false)
  | .error _ => false

private def guardName : Option (Expr .bool) → String
  | none => "-"
  | some (.ref name) => name
  | _ => "unexpected"

private def guardedRead : Entrypoint := {boundaryEntry with
  effects := [.readCell "cell" "before" .native, .checkpoint]
  effectGuards := [some (.ref "enabled"), none]}

#guard match lower boundaryState guardedRead with
  | .ok plan =>
    plan.activityGuards.map guardName == ["-", "-", "enabled", "enabled", "enabled", "-"] &&
    plan.reads.map (guardName ·.guard) == ["-", "enabled"] &&
    match plan.operations.drop 2 with
    | [.dup, .index 0 false, .popeq (.field (.ref "before")), .checkpoint] => true
    | _ => false
  | .error _ => false

#guard match lower boundaryState boundaryEntry with
  | .ok plan =>
    plan.activityGuards.map guardName == List.replicate 5 "-" ++ List.replicate 3 "enabled" &&
    match plan.operations.drop 5 with
    | [.push (.sized 1 (.native 0)) false, .push (.field _) true, .insert 1] => true
    | _ => false
  | .error _ => false

private def defaultsAgree (enabled : Bool) (value : Nat) (expected : Bool) : Bool := Id.run do
  let read : Read := {name := "before", ty := .native, guard := some (.ref "enabled")}
  let [check] := read.inactiveDefaultConstraints | return false
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "hash"}
  return match check.eval ctx [("before", .native value), ("enabled", .bool enabled)] with
    | .ok actual => actual == expected
    | .error _ => false

#guard defaultsAgree false 0 true && defaultsAgree false 9 false &&
  defaultsAgree true 9 true

private def recordRead : Read := {
  name := "pair", ty := .native, components := [("a", .native), ("b", .bytes 33)]
  guard := some (.ref "enabled"), schema := some .null}

#guard recordRead.scalarReads.map (guardName ·.guard) == ["enabled", "enabled"]
#guard recordRead.bindings == [("a", .native), ("_noctium_bytes_b_0", .uint 65535),
  ("_noctium_bytes_b_1", .uint (2^248-1))]

private def validationError (plan : Plan) : Option String :=
  match plan.validate boundaryEntry with
  | .error message => some message
  | .ok _ => none

#guard validationError {operations := [.dup], activityGuards := [none, none]} ==
  some "native activity guard schedule length mismatch"
#guard validationError {reads := [{recordRead with schema := none}]} ==
  some "native composite read schema/component metadata mismatch"
#guard validationError {reads := [{recordRead with components := [("x", .native), ("x", .bool)]}]} ==
  some "duplicate native composite read field binding"

open Noctium.Verification ImpactNoopPreview ImpactPreviewGas

private def skipWidths (op : Op) : List (Option Nat) :=
  op.fieldGroups.map fun fields => some fields.length

private def mapSkips := skipWidths (.mapSize 4 [.sized 1 (.native 6)] (.uint (2^64-1) 7))
private def listSkips := skipWidths (.listLength 2 [] (.uint (2^64-1) 9))

#guard mapSkips == [some 1, some 7, some 1, some 4]
#guard listSkips == [some 1, some 4, some 4, some 4]

#guard match previewProgram [Op.checkpoint] (mapSkips ++ listSkips ++ [none] ++ mapSkips) with
  | some entries@([.noop 26, .active .checkpoint, .noop 13]) =>
    checkedComputeTime ⟨3, 2⟩ 11 entries == some 95 &&
    checkedComputeTime ⟨3, 2⟩ (u64Max - 84) entries == some u64Max &&
    (checkedComputeTime ⟨3, 2⟩ (u64Max - 83) entries).isNone
  | _ => false
