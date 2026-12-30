import examples.CellProof.Contract
import examples.CellProof.InspectBytes
import proofs.CellCall

namespace LampProof

def inspectLamp := Lamp.entrypoints[0]'(by decide)
def nodes (lit : Bool) := [EitherKeyRules.flagCell lit]
def ledger (lit : Bool) : Noctium.LedgerState := { cells := [("lit", .bool lit)] }

theorem start (lit : Bool) :
    Noctium.EffectCall.encodeState Lamp.state (ledger lit) = some (nodes lit) := rfl

prove_cell_call Lamp inspectLamp against InspectBytes.circuit on Bool using nodes
  starting start

theorem reads_lamp (lit : Bool) (ctx : Noctium.EvalContext)
    (field : ctx.modulus = Noctium.Field.modulus)
    (law : OpenZeppelinPort.ConfidentialTokenNative.Coordinates ctx)
    (hash : Noctium.Verification.NativeRelation.Hash) (run : EitherKeyRules.Run) :
    CellTrace.Runs InspectBytes.circuit ctx hash (nodes lit) run ↔
      ∃ env results next ys, inspectLamp.run ctx env (ledger lit) = .ok (results, next) ∧
        Noctium.EffectCall.encodeState Lamp.state next = some ys ∧
        run = ⟨[], CellTrace.holds ys,
          results.flatMap (fun r => Noctium.EffectCall.valueFields r.2),
          publicView (nodes lit) ys⟩ :=
  exactCall lit field law rfl (start lit)

run_cmd CellTrace.checkAxioms [``reads_lamp]

end LampProof
