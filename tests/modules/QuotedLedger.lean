import tests.modules.Native
import Noctium.Verification

-- Start with the production declaration, before importing any policy or model.
open Noctium Noctium.Authoring.QuoteModule
open scoped Noctium

example : ModuleLedger.entrypoints.length = 4 := rfl
#guard (contractValue? ModuleLedger).isSome
#guard (contractValue? {ModuleLedger with state := []}).isNone
#guard (contractValue? {ModuleLedger with state := [{name := "p", kind := .cell .jubjubPoint}]}).isNone
example : (step? (.claimContractCall (.ref "a") (.ref "e") (.ref "h"))).isNone = .true := by rfl
example : (body? {ModuleLedger with «constructor» := some {parameters := [{name := "seed", type := .scalar .native}]}}).isNone = .true := by rfl
example : (entry? {ModuleLedger.entrypoints[0] with callInputs := ["value"]}).isNone = .true := by rfl
example : (cell? {ModuleLedger.state[0] with «sealed» := .true}).isNone = .true := by rfl

namespace ModuleLedgerQuote
noctium_module_contract ScopedLedger from _root_.moduleContractRequest
example : ScopedLedger.entrypoints = ModuleLedger.entrypoints := rfl
example : ScopedLedger.name = "ModuleLedgerQuote.ScopedLedger" := rfl
end ModuleLedgerQuote

#noctium_source_proof_coverage ModuleLedger
