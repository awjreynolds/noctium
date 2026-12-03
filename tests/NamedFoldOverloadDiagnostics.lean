import Noctium.Helpers

open Noctium Noctium.Helpers

private def parentStep : Declaration := {
  id := ⟨0, 0⟩
  name := "step"
  parameters := [⟨"acc", .bool⟩, ⟨"flag", .bool⟩]
  result := .scalar .bool
  body := [.return (some (.ref "acc"))]
}

private def childStep : Declaration := {
  id := ⟨1, 0⟩
  name := "step"
  parameters := [⟨"acc", .uint 255⟩, ⟨"flag", .bool⟩]
  result := .scalar (.uint 255)
  body := [.return (some (.ref "acc"))]
}

private def siblingStep : Declaration := {
  id := ⟨2, 0⟩
  name := "step"
  parameters := [⟨"acc", .native⟩, ⟨"flag", .bool⟩]
  result := .scalar .native
  body := [.return (some (.ref "acc"))]
}

private def scopedProgram (declarations : List Declaration) : Program := {
  scopes := [{id := 0}, {id := 1, parent := some 0}, {id := 2, parent := some 0}]
  declarations
}

private def invalidInputs : List ResultType := [.scalar (.bytes 1), .scalar .bool]

#guard match resolve (scopedProgram [siblingStep]) 1 "step" invalidInputs with
  | .error diagnostic => diagnostic.message == "no compatible helper overload 'step'"
  | .ok _ => false

#guard match resolve (scopedProgram [parentStep, siblingStep]) 1 "step" invalidInputs with
  | .error diagnostic => diagnostic.message == "no compatible helper overload 'step'"
  | .ok _ => false

#guard match resolve (scopedProgram [parentStep, childStep, siblingStep]) 1 "step" invalidInputs with
  | .error diagnostic => diagnostic.message ==
      "no compatible helper overload 'step' for (Bytes1, Bool); declared candidates: " ++
        "step(Bool, Bool), step(UIntRange<256>, Bool)"
  | .ok _ => false

#guard match resolve (scopedProgram [parentStep, childStep, siblingStep]) 1 "step"
    [.scalar .bool, .scalar .bool] with
  | .error _ => false
  | .ok declaration => declaration.id == parentStep.id
