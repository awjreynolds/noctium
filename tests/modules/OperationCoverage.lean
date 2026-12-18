import tests.modules.Native
import Noctium.Verification

open Noctium.Modules

-- The manifest has visible names and circuit references. Check origin and
-- specialization independently against the registered source definitions.
private def moduleOrigins : Bool := Id.run do
  let registry : Registry := {modules := [
    {sourceName := `genericLedgerModule, definition := genericLedgerModule},
    {sourceName := `moduleContractRoot, definition := moduleContractRoot}]}
  let .ok expansion := expand registry moduleContractRequest.sourceName moduleContractRequest.arguments
    | return false
  let .ok plan := expansion.contractPlan expansion.root | return false
  let [reader, again, different, first] := plan.entrypoints | return false
  return plan.entrypoints.map (·.name) == ModuleLedger.entrypoints.map (·.name) &&
    ModuleLedger.constructor.isNone &&
    reader.identity.module == expansion.root && reader.identity.member == 1 &&
    reader.stateIdentities == again.stateIdentities &&
    again.identity == first.identity && again.circuit == first.circuit &&
    again.stateIdentities == first.stateIdentities &&
    again.identity.module.arguments == [.natural 2, .type (.scalar .native)] &&
    different.identity.module.arguments == [.natural 3, .type (.scalar (.uint 255))] &&
    [again, different].all fun entry =>
      entry.identity.module.sourceName == `genericLedgerModule && entry.identity.member == 2 &&
      entry.circuit.module == entry.identity.module && entry.circuit.member == 1 &&
      entry.stateIdentities == [⟨entry.identity.module, 0, .state⟩]

#guard moduleOrigins
#noctium_source_proof_coverage ModuleLedger
