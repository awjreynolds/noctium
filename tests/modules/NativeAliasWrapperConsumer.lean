import NativeAliasWrapperLibrary
import Noctium.Frontend

open Noctium
open scoped Noctium

def nativeAliasWrapperConsumer : Modules.Definition := {
  imports := [{
    viewName := "wrapper"
    target := `nativeAliasWrapperModule
    selections := [{sourceName := "addPoints", localName := "addPoints"}]}]
  members := [{id := 0, name := "run", kind := .entrypoint, visibility := .public}]
  entrypoints := [{
    «member» := 0
    name := "run"
    circuit := .importedMember "wrapper" "addPoints"
    returns := [{name := "observed", ty := .jubjubPoint, value := .ref "result"}]}]
  exports := [{name := "run", target := .localMember 0}]}

noctium_module from nativeAliasWrapperConsumer

def nativeAliasWrapperRequest : Modules.Request := {
  sourceName := `nativeAliasWrapperConsumer
  arguments := []}

noctium_module_contract NativeAliasWrapperContract from nativeAliasWrapperRequest

#guard match NativeAliasWrapperContract.entrypoints with
  | [{name := "run", circuit := circuit, ..}] =>
    circuit.inputs.map (fun input => (input.name, input.ty)) ==
      [("left", .jubjubPoint), ("right", .jubjubPoint)] &&
    circuit.outputs.map (fun item => (item.name, item.ty)) ==
      [("result", .jubjubPoint)]
  | _ => _root_.Bool.false
