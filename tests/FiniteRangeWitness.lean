import Noctium.Frontend

open scoped Noctium
open Noctium Noctium.Helpers

private def finiteRangeProgramFor (start stop : Nat) : Program := {
  ledger := [{name := "total", kind := .cell .native}]
  witnesses := [{
    name := "step"
    operation := "noctium.range-step.v1"
    capability := "step"
    parameters := [
      {name := "index", type := .scalar .native},
      {name := "before", type := .scalar .native}]
    result := .scalar .native}]
  declarations := [{
    id := ⟨0, 0⟩
    name := "update"
    parameters := [⟨"enabled", .bool⟩, ⟨"expected", .native⟩]
    result := .scalar .native
    body := [
      .branch (.disclose {} (.ref "enabled")) [
        .forRange "index" start stop [
          .readCell "total" "before" .native,
          .bind "delta" (.scalar .native)
            (.witnessCall "range-step" "step" [.ref "index", .ref "before"]),
          .writeCell "total" .native
            (.disclose {} (.binary .add (.ref "before") (.ref "delta"))),
          .stage "private" "loop/last" (.scalar .native) (.ref "delta")]] [],
      .readCell "total" "after" .native,
      .assert (.eq (.ref "after") (.ref "expected")),
      .return (some (.ref "after"))]}]
  exports := [{name := "update", target := ⟨0, 0⟩, inputs := [
    {name := "enabled", ty := .bool, visibility := .private},
    {name := "expected", ty := .native, visibility := .public}]}]
}

def finiteRangeProgram : Program := finiteRangeProgramFor 1 4

noctium_contract FiniteRangeWitness where
  cell total : Native
  entry update from finiteRangeProgram entry "update" end
end

private def nonEmptyRangeProgram : Program := finiteRangeProgramFor 1 3
private def equalRangeProgram : Program := finiteRangeProgramFor 2 2

-- The final local value is 1025. Supplying 1025 fails only on the last
-- iteration. Neighboring 1026 succeeds and reaches the state write.
private def checkedRangeProgram : Program := {
  ledger := [{name := "total", kind := .cell .native}]
  declarations := [{
    id := ⟨0, 0⟩, name := "checkRange"
    parameters := [⟨"forbidden", .native⟩]
    result := .scalar .native
    body := [
      .forRange "index" 0 1025 [
        .bind "next" (.scalar .native) (.binary .add (.ref "index") (.native 1)),
        .assert (.eq (.eq (.ref "next") (.ref "forbidden")) (.bool Bool.false))],
      .writeCell "total" .native (.ref "forbidden"),
      .return (some (.ref "forbidden"))]}]
  exports := [{name := "checkRange", target := ⟨0, 0⟩, inputs := [
    {name := "forbidden", ty := .native, visibility := .public}]}]
}

noctium_contract FiniteRangeBoundaryControls where
  cell total : Native
  entry nonEmptyRange from nonEmptyRangeProgram entry "update" end
  entry equalRange from equalRangeProgram entry "update" end
  entry checkRange from checkedRangeProgram entry "checkRange" end
end

private def loopProgram (start stop : Nat) (body : List Statement) : Program := {
  declarations := [{
    id := ⟨0, 0⟩, name := "main", result := .unit,
    body := [.forRange "index" start stop body, .return none]}]
  exports := [{name := "main", target := ⟨0, 0⟩}]
}

#guard (Helpers.compile (loopProgram 0 0 [.assert (.bool Bool.false)]) "main").isOk
#guard (Helpers.compileWithLimits {maxExecutionSteps := 128}
  (loopProgram 0 8 []) "main").isOk
#guard (Helpers.compile (loopProgram (2^248-2) (2^248-1) []) "main").isOk
#guard !(Helpers.compile (loopProgram 0 (2^248) []) "main").isOk
#guard !(Helpers.compile (loopProgram 2 1 []) "main").isOk
#guard (Helpers.prepareProgramWithLimits {} (loopProgram 0 1024 [])).isOk
#guard (Helpers.compile (loopProgram 0 1025 []) "main").isOk
#guard !(Helpers.compile (loopProgram 0 0 [.return none]) "main").isOk
#guard match Helpers.compile (loopProgram 0 0 [.assert (.ref "missing")]) "main" with
  | .error diagnostic => diagnostic.message == "unknown helper value 'missing'"
  | .ok _ => Bool.false
#guard match Helpers.compile (loopProgram 2 2 [
    .branch (.bool Bool.true) [.forRange "j" 4 4 [.return none]] []]) "main" with
  | .error diagnostic => diagnostic.message == "return cannot escape a finite range body"
  | .ok _ => Bool.false
#guard !(Helpers.compile (loopProgram 0 1024
  [.forRange "inner" 0 1024 [.assert (.bool Bool.true)]]) "main").isOk

-- Each block binds a local, so this cannot use the flat assertion path.
private def generalRange : Program := loopProgram 7 1032 [
  .bind "local" (.scalar .native) (.ref "index"),
  .assert (.eq (.ref "local") (.ref "index"))]

private def generalIndex : Expr .bool → Option Nat
  | .letE _ (.letE index (.native value) (.letE alias (.ref source)
      (.assertE (.eq (.ref left) (.ref right)) (.bool Bool.true)))) (.bool Bool.true) =>
    if index == source && index == right && alias == left then some value else none
  | _ => none

#guard match Helpers.compile generalRange "main" with
  | .ok circuit =>
    circuit.constraints.length == 1026 &&
    (circuit.constraints.take 1025).zipIdx.all fun (condition, offset) =>
      generalIndex condition == some (7 + offset)
  | .error _ => Bool.false

#guard match Helpers.compileWithLimits {maxExpandedNodes := 1000} generalRange "main" with
  | .error diagnostic => diagnostic.message == "helper resource limit exceeded: expanded nodes"
  | .ok _ => Bool.false
#guard match Helpers.compileWithLimits {maxExpandedDepth := 4} generalRange "main" with
  | .error diagnostic => diagnostic.message == "helper resource limit exceeded: expanded depth"
  | .ok _ => Bool.false
#guard match Helpers.compileWithLimits {maxExecutionSteps := 100} generalRange "main" with
  | .error diagnostic => diagnostic.message == "helper resource limit exceeded: lowering steps"
  | .ok _ => Bool.false

private def indexDoesNotEscape : Program := {
  declarations := [{
    id := ⟨0, 0⟩, name := "main", result := .scalar .native,
    body := [.forRange "index" 0 1 [], .return (some (.ref "index"))]}]
  exports := [{name := "main", target := ⟨0, 0⟩}]
}

#guard !(Helpers.compile indexDoesNotEscape "main").isOk

-- Strict checks in one iteration must survive when the result uses no locals.
private def runScoped (body : List Statement) : Except String (Option Value) := do
  let program : Program := {
    declarations := [{
      id := ⟨0, 0⟩, name := "main", result := .scalar .native,
      body := body ++ [.return (some (.native 1))]}]
    exports := [{name := "main", target := ⟨0, 0⟩}]
  }
  let circuit ← (Helpers.compile program "main").mapError (·.message)
  let result ← circuit.run {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"} []
  pure (result.lookup "result")

private def checkedCastLoop (stop : Nat) : Statement :=
  .forRange "index" 0 stop [.evaluate (.cast (.uint 1) (.ref "index"))]

#guard (runScoped [checkedCastLoop 2]).toOption == some (some (.native 1))
#guard match runScoped [checkedCastLoop 3] with
  | .error message => message == "scalar conversion exceeds unsigned bound"
  | .ok _ => Bool.false
#guard match runScoped [.forRange "index" 0 2 [
    .bind "alias" (.scalar .native) (.ref "index"),
    .assert (.eq (.ref "alias") (.native 0))]] with
  | .error message => message == "helper assertion failed"
  | .ok _ => Bool.false

-- A manually authored branch with the same leading bind still returns early.
#guard (runScoped [.branch (.bool Bool.true) [
    .bind "index" (.scalar .native) (.native 4),
    .return (some (.ref "index"))] []]).toOption == some (some (.native 4))
