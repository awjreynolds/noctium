import proofs.SDKPairArgumentsFrame
import proofs.SDKPairNativeJoin

namespace Noctium.SDKPairLinkedFrameControls

open Verification.NativeRelation
open SDKPairArgumentsFrame (project)
open SDKPairNativeJoin (check emit legs)

private def exercise : Except String Unit := do
  let oracle : Hash := fun _ => one
  let route := List.range 32
  let expected : Fin 256 := 7
  let fixed := emit route ⟨one, ⟨1, Bool.false⟩, expected⟩ one
  let mut linked := 0
  for amount in [:256] do
    for flag in [Bool.false, Bool.true] do
      let header := [scalar amount, bit flag]
      let recomputed := emit route ⟨one, ⟨Fin.ofNat 256 amount, flag⟩, expected⟩ one
      let crossed := {fixed with header}
      let env : EvalEnv := [
        ("expected", .uint 255 expected.val),
        ("request.amount", .native amount),
        ("request.okay", .native flag.toNat),
        ("$helper7", .native expected.val),
        ("$helper8", .native 1)]
      let input := s!"amount {amount}, flag {flag}"
      unless project recomputed.calleeTape recomputed.header == some env &&
          project crossed.calleeTape crossed.header == some env do
        throw s!"wrong projected frame for {input}"
      unless legs oracle recomputed && legs oracle crossed &&
          oracle crossed.callerTape.privateValues == crossed.commitment &&
          oracle crossed.preimage == crossed.commitment do
        throw s!"local checks or commitment comparison failed for {input}"
      unless check oracle oracle recomputed do
        throw s!"recomputed pair failed to link for {input}"
      let accepted := check oracle oracle crossed
      unless accepted == (amount == 1 && !flag) do
        throw s!"unexpected link result with the fixed caller for {input}"
      if accepted then linked := linked + 1
  unless linked == 1 do
    throw s!"expected one linked header for the fixed caller, found {linked}"

end Noctium.SDKPairLinkedFrameControls

def main (args : List String) : IO Unit := do
  unless args.isEmpty do throw (IO.userError "expected no arguments")
  IO.ofExcept Noctium.SDKPairLinkedFrameControls.exercise
  IO.println "Recomputed callers linked all 512 projected headers. The fixed caller linked one."
