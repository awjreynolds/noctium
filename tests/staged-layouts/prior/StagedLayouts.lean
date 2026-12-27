import Noctium.Frontend

open Lean Elab Command
open scoped Noctium

noctium_circuit updateInputs where
  public value : UInt 8
end

private def cells (count : Nat) : List String :=
  (List.range count).map fun index => s!"cell c{index} : UInt 8"

private def contractSource (name : String) (fields : List String) (written : List Nat) : String :=
  let line := fun indent text => indent ++ text ++ "\n"
  s!"noctium_contract {name} where\n" ++ String.join (fields.map (line "  ")) ++
    (if name == "LayoutOpaque" then
      "  constructor(memo : OpaqueBytes) where initialize note := memo end\n" else "") ++
    "  entry update uses updateInputs where\n    assert eq(value, uint(14)), \"wrong layout value\"\n" ++
    String.join (written.map fun index => line "    " s!"write c{index} := value") ++
    "  end\nend"

private def layouts : List String :=
  [15, 16, 17, 225, 226].map (fun count =>
    contractSource s!"Layout{count}" (cells count) [0, count / 2, count - 1]) ++
  [contractSource "LayoutOpaque" ((cells 3).insertIdx 1 "cell note : OpaqueBytes") [0, 1, 2]]

run_cmd
  for source in layouts do
    match Parser.runParserCategory (← getEnv) `command source with
    | .ok command => elabCommand command
    | .error reason => throwError reason
