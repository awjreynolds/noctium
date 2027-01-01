import Noctium.Helpers

open Noctium Noctium.Helpers

namespace CopiedAssertions

private abbrev word : Ty := .uint 65535

/-- Returns a vector read that uses `name` three times and asserts that it is in range. -/
private def step (name : String) : Term :=
  .index (.composite (.vector 2 (.scalar word)) [.ref name, .ref name]) (.ref name)

/-- Returns the input that both programs read. -/
private def argument : Noctium.Input := {name := "x0", ty := word, visibility := .public}

/-- Returns a chain of `count` names that each read the one before, then `rest`. -/
private def boundProgram (count : Nat) (rest : List Statement := []) : Program := {
  declarations := [{
    id := ⟨0, 0⟩, name := "bound", parameters := [⟨"x0", word⟩], result := .scalar word
    body := (List.range count).map (fun i => .bind s!"x{i + 1}" (.scalar word) (step s!"x{i}")) ++
      rest ++ [.return (some (.ref s!"x{count}"))]}]
  exports := [{name := "bound", target := ⟨0, 0⟩, inputs := [argument]}]}

/-- Returns `count` names that read `x2` and that nothing reads. -/
private def unread (count : Nat) : List Statement :=
  (List.range count).map fun i => .bind s!"y{i}" (.scalar word) (step "x2")

/-- Returns `count` branches without statements. -/
private def branches (count : Nat) : List Statement :=
  List.replicate count (.branch (.eq (.ref "x0") (.uint 65535 0)) [] [])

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

/-- Returns the counts of `programs`, up to the first that makes the compiler allocate much. -/
private def affordable (programs : List Program) : IO (List (Except String Nat)) := do
  let mut counts := []
  for program in programs do
    let before ← IO.getNumHeartbeats
    let count ← IO.lazyPure fun _ => assertions program "bound"
    if (← IO.getNumHeartbeats) - before > 3000000 then return counts
    counts := counts ++ [count]
  return counts

/-- info: [Except.ok 6, Except.ok 27, Except.ok 294, Except.ok 900, Except.ok 18] -/
#guard_msgs in
#eval [1, 2, 4, 5, 6].map fun count => assertions (boundProgram count) "bound"

/-- info: [Except.ok 3, Except.ok 15, Except.ok 255, Except.ok 1023, Except.ok 18] -/
#guard_msgs in
#eval [1, 2, 4, 5, 6].map fun count => assertions (calledProgram count) "called"

/-- info: Except.ok 3 -/
#guard_msgs in
#eval assertions (boundProgram 0 [.evaluate (step "x0")]) "bound"

/-- info: [Except.ok 2148, Except.ok 114] -/
#guard_msgs in
#eval [32, 33].map fun count => assertions (boundProgram 5 (unread count)) "bound"

/-- info: [Except.ok 15, Except.ok 15] -/
#guard_msgs in
#eval affordable ([7, 11].map fun count => boundProgram 5 (branches count))

/-- info: [Except.ok 18, Except.ok 18] -/
#guard_msgs in
#eval affordable ([7, 11].map fun count =>
  boundProgram 5 (.bind "y" (.scalar word) (step "x5") :: branches count))

/-- info: [Except.ok 47] -/
#guard_msgs in
#eval affordable [boundProgram 5
  [.forRange "i" 0 32 [.assert (.eq (.ref "x5") (.ref "x5")) "same"]]]

end CopiedAssertions
