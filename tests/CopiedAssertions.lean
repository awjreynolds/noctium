import Noctium.Helpers

open Noctium Noctium.Helpers

namespace CopiedAssertions

private abbrev word : Ty := .uint 65535

/-- Returns a vector read that uses `name` three times and asserts that it is in range. -/
private def step (name : String) : Term :=
  .index (.composite (.vector 2 (.scalar word)) [.ref name, .ref name]) (.ref name)

/-- Returns the input that both programs read. -/
private def argument : Noctium.Input := {name := "x0", ty := word, visibility := .public}

/-- Returns a chain of `count` names that each read the one before, and `single` unread names. -/
private def boundProgram (count : Nat) (single := 0) : Program := {
  declarations := [{
    id := ⟨0, 0⟩, name := "bound", parameters := [⟨"x0", word⟩], result := .scalar word
    body := (List.range count).map (fun i =>
      .bind s!"x{i + 1}" (.scalar word) (step s!"x{i}")) ++ (List.range single).map (fun i =>
      .bind s!"y{i}" (.scalar word) (step "x1")) ++ [.return (some (.ref s!"x{count}"))]}]
  exports := [{name := "bound", target := ⟨0, 0⟩, inputs := [argument]}]}

/-- Returns `count` nested calls of a helper that uses its parameter three times. -/
private def calledProgram (count : Nat) : Program := {
  declarations := [
    {id := ⟨0, 0⟩, name := "called", parameters := [⟨"x0", word⟩], result := .scalar word
     body := [.return (some ((List.range count).foldl (fun value _ => .call "again" [value])
       (.ref "x0")))]},
    {id := ⟨0, 1⟩, name := "again", parameters := [⟨"y", word⟩], result := .scalar word
     body := [.return (some (step "y"))]}]
  exports := [{name := "called", target := ⟨0, 0⟩, inputs := [argument]}]}

/-- Returns the number of assertions in the compiled circuit. -/
private def assertions (program : Program) (name : String) : Except String Nat :=
  ((compile program name).map (·.constraints.length)).mapError (·.message)

/-- info: [Except.ok 6, Except.ok 27, Except.ok 294, Except.ok 900, Except.ok 18] -/
#guard_msgs in
#eval [1, 2, 4, 5, 6].map fun count => assertions (boundProgram count) "bound"

/-- info: [Except.ok 3, Except.ok 15, Except.ok 255, Except.ok 1023, Except.ok 18] -/
#guard_msgs in
#eval [1, 2, 4, 5, 6].map fun count => assertions (calledProgram count) "called"

/-- info: [Except.ok 1380, Except.ok 138] -/
#guard_msgs in
#eval [40, 41].map fun single => assertions (boundProgram 5 single) "bound"

end CopiedAssertions
