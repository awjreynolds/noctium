import Noctium.Frontend

open Lean Elab Command Noctium

set_option maxRecDepth 100000

private structure FieldForm where
  kind : String
  declaration : String → String
  storing : String → String → String
  loading : String → String
  resultType : String

private def fieldKinds : List FieldForm := [
  {kind := "Cell", declaration := fun name => s!"cell {name} : UInt 16"
   storing := fun name value => s!"write {name} := {value}"
   loading := fun name => s!"read {name} as got_{name}", resultType := "UInt 16"},
  {kind := "Counter", declaration := fun name => s!"counter {name}"
   storing := fun name value => s!"increment {name} by {value}"
   loading := fun name => s!"read {name} as got_{name}", resultType := "UInt 64"},
  {kind := "Map", declaration := fun name => s!"map {name} : UInt 16 => UInt 16"
   storing := fun name value => s!"insert {name}[key] := {value}"
   loading := fun name => s!"read {name}[key] as got_{name}", resultType := "UInt 16"}]

private def lines (items : List α) (line : α → String) : String :=
  "\n".intercalate (items.map line)

private def limitsSource (contract : String) (total : Nat) (kinds : List FieldForm) : String :=
  let pads := List.range (total - 2 * kinds.length)
  let both := kinds.map (·, "first", "v") ++ kinds.map (·, "last", "w")
  let named := both.map fun (field, place, value) => (field, place ++ field.kind, value)
  s!"noctium_contract {contract} where
{lines (named.take kinds.length) fun (field, name, _) => "  " ++ field.declaration name}
{lines pads fun index => s!"  cell between{index} : Bool"}
{lines (named.drop kinds.length) fun (field, name, _) => "  " ++ field.declaration name}
  constructor() where
  end
  entry put uses limitValues where
{lines named fun (field, name, value) => "    " ++ field.storing name value}
  end
  entry putWhen uses limitChoice where
{lines named fun (field, name, value) => "    when enabled " ++ field.storing name value}
  end
  entry get uses limitKey where
{lines named fun (field, name, _) => "    " ++ field.loading name}
{lines named fun (field, name, _) => s!"    return {name}Out : {field.resultType} := got_{name}"}
  end
end"

run_cmd
  let circuits := [
    "noctium_circuit limitValues where\n  public key : UInt 16\n  public v : UInt 16\n  public w : UInt 16\nend",
    "noctium_circuit limitChoice where\n  public enabled : Bool\n  public key : UInt 16\n  public v : UInt 16\n  public w : UInt 16\nend",
    "noctium_circuit limitKey where\n  public key : UInt 16\nend"]
  let narrow := fieldKinds.map fun field => limitsSource s!"Limit257{field.kind}" 257 [field]
  for source in circuits ++ narrow ++ [limitsSource "Limit3375" 3375 fieldKinds] do
    match Parser.runParserCategory (← getEnv) `command source with
    | .ok command => elabCommand command
    | .error reason => throwError reason
