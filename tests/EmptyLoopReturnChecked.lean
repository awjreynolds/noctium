import Noctium.Frontend

open Noctium Noctium.Helpers

private def returnSpan : SourceSpan :=
  {file := "tests/EmptyLoopReturnChecked.lean", line := 12, column := 5}

private def invalidProgram : Program := {
  declarations := [{
    id := ⟨0, 0⟩
    name := "emptyLoopReturn"
    span := returnSpan
    parameters := [⟨"value", .native⟩]
    result := .scalar .native
    body := [
      .forRange "i" 2 2 [
        .branch (.eq (.ref "value") (.native 7))
          [.return (some (.native 9))] []],
      .return (some (.ref "value"))]
  }]
  exports := [{name := "emptyLoopReturn", target := ⟨0, 0⟩, inputs := [
    {name := "value", ty := .native, visibility := .public}]}]
}

#guard match compile invalidProgram "emptyLoopReturn" with
  | .error diagnostic =>
      diagnostic.message == "return cannot escape a finite range body" &&
      diagnostic.span == returnSpan
  | .ok _ => _root_.Bool.false
