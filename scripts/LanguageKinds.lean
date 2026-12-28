import Noctium.Frontend

open Lean Elab Command
open scoped Noctium

namespace LanguageReference

def kindName (k : Name) : String :=
  if k.getPrefix == `Noctium then k.getString! else k.toString

def eventField (field : String × Noctium.EventFieldType) : String :=
  field.1 ++ " " ++ match field.2 with
    | .flag => "Bool"
    | .amount => "UInt 128"
    | .bytes n => s!"Bytes {n}"

def grammar (env : Environment) : List (Name × Name) :=
  (Parser.parserExtension.getState env).categories.foldl (fun acc cat spec =>
    spec.kinds.foldl (fun rows kind _ =>
      if cat.toString.startsWith "nl" || cat.toString.startsWith "noctium_" ||
          (cat == `command && (`Noctium).isPrefixOf kind) then (cat, kind) :: rows else rows) acc) []

def examples (env : Environment) (kinds : List (Name × Name)) (file : String) : IO Unit := do
  let src ← IO.FS.readFile file
  let input := Parser.mkInputContext src file
  let (_, start, _) ← Parser.parseHeader input
  let mut parser := start
  repeat
    let (cmd, next, found) := Parser.parseCommand input {env, options := {}} parser {}
    if Parser.isTerminalCommand cmd then break
    parser := next
    if found.hasErrors || !kinds.contains (`command, cmd.getKind) then continue
    let mut todo := #[cmd]
    while !todo.isEmpty do
      let node := todo.back!
      todo := todo.pop ++ node.getArgs
      if let some span := node.getRange? then
        if (`Noctium).isPrefixOf node.getKind then
          let line := (input.fileMap.toPosition span.start).line
          let piece := String.Pos.Raw.extract src span.start span.stop
          IO.println ("example " ++ (toJson [file, toString line, kindName node.getKind, piece]).compress)

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let kinds := grammar env
  for (cat, k) in kinds do
    IO.println ("kind " ++ (toJson [cat.toString, kindName k]).compress)
  let events : List (String × Noctium.EventKind) :=
    [("ShieldedSpend", .shieldedSpend),
     ("ShieldedReceive", .shieldedReceive),
     ("ShieldedMint", .shieldedMint),
     ("ShieldedBurn", .shieldedBurn),
     ("UnshieldedSpend", .unshieldedSpend),
     ("UnshieldedReceive", .unshieldedReceive),
     ("UnshieldedMint", .unshieldedMint),
     ("UnshieldedBurn", .unshieldedBurn),
     ("Paused", .paused),
     ("Unpaused", .unpaused),
     ("Misc", .misc)]
  for (name, event) in events do
    let fields := String.intercalate ", " (event.fields.map eventField)
    IO.println ("event " ++ (toJson [name, fields, toString event.payloadSize]).compress)
  if let some paths ← IO.getEnv "NOCTIUM_LANGUAGE_SOURCES" then
    for file in paths.splitOn "\n" do
      unless file.isEmpty do examples env kinds file

end LanguageReference
