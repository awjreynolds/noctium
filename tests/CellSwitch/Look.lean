import tests.CellSwitch.State
import tests.CellSwitch.LookBytes

namespace SwitchProof.Look
open EitherKeyRules (Run)
open Noctium.Verification.NativeRelation (Hash bit)
open CellTrace

def look := Switch.entrypoints[1]'(by decide)

prove_cell_call Switch look against LookBytes.circuit on State using nodes

theorem succeeds {ctx : Noctium.EvalContext} {s : State} (small : s.level ≤ 255) {env results next}
    (ran : look.run ctx env (ledger s) = .ok (results, next)) :
    ∃ _sent : Unit, env = [] ∧ True ∧ results.map Prod.snd = [.bool s.opened] ∧
      (fields s).Fit ∧ (fields s).In next := by
  obtain rfl := no_inputs rfl ran
  have opened : (ledger s).cells.lookup "opened" = some (.bool s.opened) := rfl
  open_entry ran
  refine ⟨(), rfl, trivial, by rw [outputs_are]; rfl, fit s small, ?_⟩
  rw [after_is]
  exact start s

theorem look_rule (ctx : Noctium.EvalContext) (field : ctx.modulus = Noctium.Field.modulus)
    (law : OpenZeppelinPort.ConfidentialTokenNative.Coordinates ctx) (hash : Hash) (s : State)
    (small : s.level ≤ 255) (run : Run) : Runs LookBytes.circuit ctx hash (nodes s) run ↔
      run = ⟨[], holds (nodes s), [bit s.opened], publicView (nodes s) (nodes s)⟩ := by
  have accepts : ∃ result, look.run ctx [] (ledger s) = .ok result := by
    have opened : (ledger s).cells.lookup "opened" = some (.bool s.opened) := rfl
    accept_entry
  have call := exactCall (hash := hash) (before := ledger s) (run := run) s field law rfl
    (encode_fields (declared s) (fit s small) (start s))
  rw [circuit_rule call
    (fun _ : Unit => []) (fun _ => True) (fun _ => fields s) (fun _ => [.bool s.opened])
    (fun _ => rfl) (fun _ => declared s) (succeeds small) (fun _ _ => accepts)]
  exact ⟨fun ⟨_, _, same⟩ => same, fun same => ⟨(), trivial, same⟩⟩

run_cmd CellTrace.checkAxioms [``exactCall, ``look_rule]

end SwitchProof.Look
