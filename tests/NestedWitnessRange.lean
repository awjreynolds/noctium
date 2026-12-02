import Noctium.Frontend

open Noctium Noctium.Helpers

private def selected (row column : Term) : Term :=
  .orElse
    (.andThen (.eq row (.native 0))
      (.orElse (.eq column (.native 0)) (.eq column (.native 2))))
    (.andThen (.eq row (.native 1)) (.eq column (.native 1)))

private def visitBody : List Statement := [
  .readCell "total" "before" .native,
  .bind "value" (.scalar .native)
    (.ite (selected (.ref "row") (.ref "column"))
      (.witnessCall "nested-visit" "visit" [.ref "row", .ref "column"])
      (.native 0)),
  .assert (.eq (.ref "value")
    (.ite (selected (.ref "row") (.ref "column"))
      (.binary .add (.binary .mul (.ref "row") (.native 10))
        (.binary .add (.ref "column") (.native 1)))
      (.native 0))),
  .writeCell "total" .native
    (.disclose {} (.binary .add (.ref "before") (.ref "value")))]

private def rangeBody (innerStop : Nat) : List Statement := [
  .writeCell "total" .native (.native 0),
  .forRange "row" 0 2 [.forRange "column" 0 innerStop visitBody],
  .readCell "total" "after" .native,
  .return (some (.ref "after"))]

private def rangeProgram (name : String) (innerStop : Nat) : Program := {
  ledger := [{name := "total", kind := .cell .native}]
  witnesses := [{
    name := "visit"
    operation := "noctium.nested-visit.v1"
    capability := "visit"
    parameters := [
      {name := "row", type := .scalar .native},
      {name := "column", type := .scalar .native}]
    result := .scalar .native}]
  declarations := [
    {id := ⟨0, 0⟩, name := name, result := .scalar .native,
      body := rangeBody innerStop}]
  exports := [{name := name, target := ⟨0, 0⟩}]
}

def nestedWitnessRangeProgram : Program := rangeProgram "selected" 3
def emptyNestedWitnessRangeProgram : Program := rangeProgram "emptyInner" 0

noctium_contract NestedWitnessRange where
  cell total : Native
  entry selected from nestedWitnessRangeProgram entry "selected" end
  entry emptyInner from emptyNestedWitnessRangeProgram entry "emptyInner" end
end
