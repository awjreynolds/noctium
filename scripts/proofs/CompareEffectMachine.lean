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

private def outcome (groups : List (List Nat)) : String := Id.run do
  let some m := executeWritten groups ⟨[], [], 0⟩ | return "refused"
  if m.skip != 0 then return "refused"
  let stack := m.stack.map fun (strong, v) => (if strong then "1" else "0") ++ render v
  return String.intercalate "/" stack ++ "#" ++ String.intercalate "/" (m.events.map render)

private def compareSizes (path : String) : IO Unit := do
  let lines ← IO.FS.lines path
  unless lines.size = 547 do throw (IO.userError "wrong size corpus length")
  for line in lines do
    let [raw, size, dataSize, recordSize] := line.splitOn "\t" | throw (IO.userError "bad size case")
    let some fields := (raw.splitOn ",").mapM (fun v => v.toNat?.bind shortForm)
      | throw (IO.userError "bad size field")
    let some (c, []) := takeCell fields | throw (IO.userError "bad size cell")
    unless toString c.serializedSize == size do throw (IO.userError s!"cell size {line}")
    unless toString c.logSize == dataSize do throw (IO.userError s!"log size {line}")
    unless toString (c.recordSize ⟨[scalar 4], [scalar 1]⟩ ⟨[scalar 1], [scalar 1]⟩) == recordSize do throw (IO.userError s!"record size {line}")
  IO.println s!"Matched cell, log data and record sizes for {lines.size} cells"

def main (args : List String) : IO Unit := do
  if let ["--sizes", path] := args then return ← compareSizes path
  let [path] := args | throw (IO.userError "expected VM corpus")
  let mut differences := 0
  let mut accepted := 0
  let mut outside := 0
  let lines ← IO.FS.lines path
  if lines.isEmpty then throw (IO.userError "empty VM corpus")
  for line in lines do
    let [label, program, expected] := line.splitOn "\t" | throw (IO.userError "bad VM case")
    let some groups := (program.splitOn ";").mapM (fun row =>
      (row.splitOn ",").mapM (·.toNat?)) | throw (IO.userError "bad field")
    let actual := outcome groups
    if expected != "refused" then accepted := accepted + 1
    let covered := !label.startsWith "outside-"
    if !covered then
      if expected == "refused" then throw (IO.userError s!"the VM refuses {label}")
      outside := outside + 1
    if actual != (if covered then expected else "refused") then
      differences := differences + 1
      if differences ≤ 10 then
        IO.println s!"{label} {program.take 140} VM={expected.take 120} Lean={actual.take 120}"
  IO.println s!"VM accepted {accepted}, refused {lines.size - accepted}, outside the model {outside}, differences {differences}"
  if differences != 0 then throw (IO.userError "VM differs from EffectCall")
