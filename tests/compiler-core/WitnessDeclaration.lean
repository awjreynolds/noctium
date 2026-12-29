import Noctium.Compiler
open scoped Noctium
open Noctium Noctium.Helpers

def innerProgram : Program := {
  witnesses := [{
    name := "choose", operation := "noctium.choose.v1", capability := "choose"
    result := .scalar .native}]
  declarations := [{
    id := ⟨0, 0⟩, name := "pick", result := .scalar .native
    body := [
      .bind "chosen" (.scalar .native) (.witnessCall "site" "choose" []),
      .return (some (.disclose {} (.ref "chosen")))]}]
  exports := [{name := "pick", target := ⟨0, 0⟩}]}

def innerCircuit : Circuit :=
  match Witness.prepare innerProgram "pick" "pick" with
  | .ok prepared => prepared.circuit
  | .error _ => {name := "refused"}

def Inner : Contract := {
  name := "Inner", state := [{name := "saved", kind := .cell .native}], «constructor» := some {}
  entrypoints := [{
    name := "run", circuit := innerCircuit
    effects := [.writeCell "saved" .native (.ref "result")]}]}

open Lean Elab Command in
run_cmd do
  let own := moduleCircuitDeclName `Inner "pick"
  elabCommand (← `(def $(mkIdent own) : Circuit := innerCircuit))
  modifyEnv fun env => circuitRegistry.addEntry env
    {declName := own, inputs := [], publicInputs := [], outputs := [("result", .native)]}
  modifyEnv fun env => witnessRegistry.addEntry env
    {circuitName := `pick, declaration := own, sourceName := ``innerProgram, exportName := "pick"}
  modifyEnv fun env => contractRegistry.addEntry env `Inner

noctium_circuit pick where
  public amount : Native
  public pair : [UInt 8, Bool]
  assert eq(amount, amount), "held"
  output given : Native := 7
end

noctium_contract Outer where
  cell saved : Native
  entry put uses pick where
    write saved := given
  end
end
