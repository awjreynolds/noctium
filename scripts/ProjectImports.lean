import Lean

open Lean

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected project root")
  let mut pending := #[]
  for file in ← (System.FilePath.mk root).readDir do
    if file.path.extension == some "lean" then pending := pending.push file.path.fileStem.get!
  let mut seen := Std.HashSet.emptyWithCapacity
  let mut rows := #[]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let relative := name.replace "." "/" ++ ".lean"
    let path := System.FilePath.mk root / relative
    unless ← path.pathExists do continue
    let (imports, _, errors) ← Elab.parseImports (← IO.FS.readFile path) path.toString
    if errors.hasErrors then throw (IO.userError s!"invalid imports in {relative}")
    let deps := imports.map (·.module.toString)
    pending := pending ++ deps
    rows := rows.push (name, toJson deps)
  IO.println (Json.mkObj rows.toList).compress
