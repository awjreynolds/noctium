import Noctium.Backend.Impact

open Lean Noctium.Backend.Impact

structure DepthCase where
  op : String
  keys : Nat
  fields : Nat
  logical : Nat
  physical : Nat
  nested : Bool
  deriving FromJson

def checkDepth (row : DepthCase) : Except String Unit := do
  let keys := List.replicate row.keys (Aligned.bit false)
  let (op, base) ← match row.op with
    | "listPushFront" => pure (Op.listPushFront 0 keys .null [], 0x90)
    | "mapRemove" => pure (Op.mapRemove 0 keys, 0x90)
    | "treeResetHistory" => pure (Op.merkleTreeResetHistoryAt 0 8 keys, 0xa0)
    | _ => throw "unknown operation"
  let plan : Plan := {operations := [op]}
  let some (.native logical) := plan.fieldGroups.flatten.getLast? | throw "missing logical Ins"
  unless logical == base + row.logical do throw "wrong logical Ins"
  let extra := (rootPath row.fields 0).length - 1
  unless row.logical + extra == row.physical do throw "wrong physical depth"
  let nested := plan.nestRoot row.fields
  unless nested.isOk == row.nested do throw "unexpected nesting result"
  if let .ok placed := nested then
    let some (.native physical) := placed.fields.getLast? | throw "missing physical Ins"
    unless physical == base + row.physical do throw "wrong physical Ins"
  let insert : Plan := {operations := [.insert row.logical]}
  if row.fields > rootSegmentLength then
    unless (insert.nestRoot row.fields).isOk == (row.physical < 16) do
      throw "wrong nested insertion limit"

def main : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile "tests/boundaries/depth.json"))
  let cases ← IO.ofExcept (fromJson? (α := Array DepthCase) json)
  unless cases.size == 12 do throw (IO.userError "missing depth cases")
  for row in cases do
    if let .error reason := checkDepth row then
      throw (IO.userError s!"{row.op} {row.keys} keys in {row.fields} fields: {reason}")
  IO.println s!"passed {cases.size} insertion depths"
