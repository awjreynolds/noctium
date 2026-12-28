import Noctium.Compiler
open scoped Noctium
open Noctium Noctium.Helpers

def oversized : Program := {
  ledger := [{name := "saved", kind := .cell .native}]
  witnesses := [{
    name := "choose", operation := "noctium.choose.v1",
    capability := "choose", result := .scalar .native}]
  declarations := [{
    id := ⟨0, 0⟩, name := "pick"
    parameters := [⟨"first", .bytes 1024⟩, ⟨"second", .bytes 1024⟩]
    result := .scalar .native
    body := [
      .bind "chosen" (.scalar .native) (.witnessCall "pick-value" "choose" []),
      .return (some (.disclose {} (.ref "chosen")))]}]
  exports := [{name := "pick", target := ⟨0, 0⟩, inputs := [
    {name := "first", ty := .bytes 1024, visibility := .private},
    {name := "second", ty := .bytes 1024, visibility := .private}]}]
}
