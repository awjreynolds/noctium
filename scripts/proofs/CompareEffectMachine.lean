import proofs.EffectCallMachine

open Noctium.EffectCall Noctium.Verification.NativeRelation

private def describe (c : Cell) : String :=
  String.intercalate "," (c.fields.map fun x => toString x.val)

private partial def render : Node → String
  | .null => "n"
  | .cell c => "c(" ++ describe c ++ ")"
  | .array a => "a[" ++ String.intercalate "|" (a.map render) ++ "]"
  | .map m =>
    let entries := m.map fun (key, v) => describe key ++ "=" ++ render v
    "m[" ++ String.intercalate "|" entries.mergeSort ++ "]"

private def outcome (groups : List (List Scalar)) : String := Id.run do
  let some m := execute groups ⟨[], [], 0⟩ | return "refused"
  if m.skip != 0 then return "refused"
  let stack := m.stack.map fun (strong, v) => (if strong then "1" else "0") ++ render v
  return String.intercalate "/" stack ++ "#" ++ String.intercalate "/" (m.events.map render)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected VM corpus")
  let mut differences := 0
  let mut accepted := 0
  let lines ← IO.FS.lines path
  if lines.isEmpty then throw (IO.userError "empty VM corpus")
  for line in lines do
    let [label, program, expected] := line.splitOn "\t" | throw (IO.userError "bad VM case")
    let some groups := (program.splitOn ";").mapM (fun row =>
      (row.splitOn ",").mapM fun v => v.toNat?.map scalar) | throw (IO.userError "bad field")
    let actual := outcome groups
    if expected != "refused" then accepted := accepted + 1
    if actual != expected then
      differences := differences + 1
      if differences ≤ 10 then
        IO.println s!"{label} {program.take 140} VM={expected.take 120} Lean={actual.take 120}"
  IO.println s!"VM accepted {accepted}, refused {lines.size - accepted}, differences {differences}"
  if differences != 0 then throw (IO.userError "VM differs from EffectCall")
