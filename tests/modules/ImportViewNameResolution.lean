import ImportViewLeft
import ImportViewRight
import Noctium.Frontend

open Noctium
open scoped Noctium

def importViewNameResolutionModule : Modules.Definition := {
  imports := [
    {viewName := "left", target := `importViewLeftModule,
      selections := [{sourceName := "offset", localName := "offset"}]},
    {viewName := "right", target := `importViewRightModule,
      selections := [{sourceName := "offset", localName := "offset"}]}]
  members := [
    {id := 0, name := "chooseLeft", kind := .entrypoint, visibility := .public},
    {id := 1, name := "chooseRight", kind := .entrypoint, visibility := .public}]
  entrypoints := [
    {«member» := 0, name := "chooseLeft", circuit := .importedMember "left" "offset",
      returns := [{name := "observed", ty := .native, value := .ref "result"}]},
    {«member» := 1, name := "chooseRight", circuit := .importedMember "right" "offset",
      returns := [{name := "observed", ty := .native, value := .ref "result"}]}]
  exports := [
    {name := "chooseLeft", target := .localMember 0},
    {name := "chooseRight", target := .localMember 1}]}

noctium_module from importViewNameResolutionModule

private def importViewRegistry : Modules.Registry := {
  modules := [
    {sourceName := `importViewLeftModule, definition := importViewLeftModule},
    {sourceName := `importViewRightModule, definition := importViewRightModule},
    {sourceName := `importViewNameResolutionModule, definition := importViewNameResolutionModule}]}

private def importViewDeclarationsAreDistinct : _root_.Bool :=
  match Modules.expand importViewRegistry `importViewNameResolutionModule [] with
  | .error _ => _root_.Bool.false
  | .ok expansion => Id.run do
    let some root := expansion.findInstance expansion.root
      | return _root_.Bool.false
    let some left := root.imports.find? (·.name == "left")
      | return _root_.Bool.false
    let some right := root.imports.find? (·.name == "right")
      | return _root_.Bool.false
    let some leftOffset := left.members.find? (·.name == "offset")
      | return _root_.Bool.false
    let some rightOffset := right.members.find? (·.name == "offset")
      | return _root_.Bool.false
    return leftOffset.identity != rightOffset.identity

#guard importViewDeclarationsAreDistinct

def importViewNameResolutionRequest : Modules.Request := {
  sourceName := `importViewNameResolutionModule
  arguments := []}

noctium_module_contract ImportViewNameResolutionContract from importViewNameResolutionRequest

#guard ImportViewNameResolutionContract.entrypoints.map (·.name) ==
  ["chooseLeft", "chooseRight"]
