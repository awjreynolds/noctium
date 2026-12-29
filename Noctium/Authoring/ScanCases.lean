import Noctium.Authoring

open scoped Noctium

namespace Noctium.Authoring.Internal.ScanCases
open Lean Elab Command

private def emptyNatives : Helpers.Wire.Codec :=
  {payload := .vector 0 (.scalar .native), frameBytes := 0}

noctium_witness scannedNatives(values : Payload emptyNatives) : Native

private def stored (form : Surface.Form Surface.Tree) : Surface.Tree :=
  (List.range 40).foldl (init := .node default form) fun inner _ =>
    .node default (.control (.disclose inner))

run_cmd do
  let name := mkIdent `held
  let held := Surface.readTree (← `(nlexpr| $name:ident))
  let equality := stored (.number (.equal held held))
  let compares := hasShapeEqualityUse
  unless compares ["held"] equality && !compares ["other"] equality do
    throwError "the shape scan does not follow the stored children"
  let call := stored (.control (.witness (mkIdent `scannedNatives) [held]))
  let types ← expectedVectorWitnessArguments ["held"] call
  unless types == [.composite emptyNatives.payload] do
    throwError "the witness scan does not follow the stored children"

end Noctium.Authoring.Internal.ScanCases
