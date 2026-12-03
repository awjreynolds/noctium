import Noctium.Frontend
import Noctium.Modules

open Noctium Noctium.Helpers.Specialization
open scoped Noctium

def nativeAliasWrapperProgram : Program := {
  declarations := [{
    id := ⟨0, 0⟩
    name := "addPoints"
    values := [("left", .jubjubPoint), ("right", .jubjubPoint)]
    result := .jubjubPoint
    body := [.return (some (.curve .add [.ref "left", .ref "right"]))]}]
  exports := [{
    name := "addPoints"
    target := ⟨0, 0⟩
    inputs := [
      {name := "left", type := .jubjubPoint, visibility := .public},
      {name := "right", type := .jubjubPoint, visibility := .public}]}]}

def nativeAliasWrapperModule : Modules.Definition := {
  members := [{
    id := 0
    name := "addPoints"
    kind := .circuit
    visibility := .public
    sourceExport? := some {
      program := `nativeAliasWrapperProgram
      exportName := "addPoints"}}]
  exports := [{name := "addPoints", target := .localMember 0}]}

noctium_module from nativeAliasWrapperModule
