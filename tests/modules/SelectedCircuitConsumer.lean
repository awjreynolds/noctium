import SelectedCircuitLibrary
import Noctium.Frontend

open Noctium
open scoped Noctium

def selectedCircuitConsumerModule : Modules.Definition := {
  imports := [{
    viewName := "selected"
    target := `selectedCircuitLibraryModule
    selections := [{sourceName := "selected", localName := "chosen"}]}]
  members := [{id := 0, name := "run", kind := .entrypoint, visibility := .«public»}]
  entrypoints := [{
    «member» := 0
    name := "run"
    circuit := .importedMember "selected" "chosen"
    returns := [{name := "observed", ty := .native, value := .ref "result"}]}]
  exports := [{name := "run", target := .localMember 0}]}

noctium_module from selectedCircuitConsumerModule

def selectedCircuitRequest : Modules.Request := {
  sourceName := `selectedCircuitConsumerModule
  arguments := []}

noctium_module_contract ImportedCircuitVisibilityContract from selectedCircuitRequest

#guard match ImportedCircuitVisibilityContract.entrypoints with
  | [{name := "run", circuit := circuit, ..}] =>
    circuit.inputs.map (·.name) == ["value"] &&
    circuit.outputs.map (·.name) == ["result"]
  | _ => _root_.Bool.false
