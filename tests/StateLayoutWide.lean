import Noctium.Frontend

open Lean Elab Command Noctium

private def cellCount := 226
private def cellTypes := #["Bool", "UInt 64", "Bytes32"]
private def calledCells := [0, 1, 2, 112, 113, 114, 223, 224, 225]

private def lines (cells : List Nat) (line : Nat → String) : String :=
  "\n".intercalate (cells.map line)

private def cellType (index : Nat) : String := cellTypes[index % cellTypes.size]!

private def valuesSource : String := s!"noctium_circuit writtenValues where
{lines calledCells fun index => s!"  public v{index} : {cellType index}"}
end"

private def noValuesSource : String := "noctium_circuit noValues where\nend"

private def contractSource : String := s!"noctium_contract StateLayoutWide where
{lines (List.range cellCount) fun index => s!"  cell c{index} : {cellType index}"}
  constructor() where
  end
  entry put uses writtenValues where
{lines calledCells fun index => s!"    write c{index} := v{index}"}
  end
  entry get uses noValues where
{lines calledCells fun index => s!"    read c{index} as got{index}"}
{lines calledCells fun index => s!"    return out{index} : {cellType index} := got{index}"}
  end
end"

run_cmd
  for source in [valuesSource, noValuesSource, contractSource] do
    match Parser.runParserCategory (← getEnv) `command source with
    | .ok command => elabCommand command
    | .error reason => throwError reason
