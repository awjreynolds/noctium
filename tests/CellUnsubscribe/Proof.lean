import tests.CellUnsubscribe.Contract
import tests.CellUnsubscribe.UnsubscribeBytes
import proofs.CellCall

namespace MailProof
open EitherKeyRules (Run)
open Noctium.Verification.NativeRelation (Hash)
open CellTrace

structure State where
  promotions : Bool
  deliveries : Bool

def fields (s : State) : Fields :=
  [("promotions", .bool s.promotions), ("deliveries", .bool s.deliveries)]

def nodes (s : State) := (fields s).nodes

def ledger (s : State) : Noctium.LedgerState where
  cells := [("promotions", .bool s.promotions), ("deliveries", .bool s.deliveries)]

theorem declared (s : State) : (fields s).Declared MailPrefs.state := rfl

theorem fit (s : State) : (fields s).Fit := by
  simp [Fields.Fit, fields, Held.Fits]

theorem start (s : State) :
    Noctium.EffectCall.encodeState MailPrefs.state (ledger s) = some (nodes s) := by
  apply encode_fields (declared s) (fit s)
  simp [Fields.In, fields, Held.In, ledger, List.lookup]

def unsubscribe := MailPrefs.entrypoints[0]'(by decide)

prove_cell_call MailPrefs unsubscribe against UnsubscribeBytes.circuit on State using nodes
  starting start

def stopped (s : State) : State := ⟨false, s.deliveries⟩

theorem succeeds {ctx : Noctium.EvalContext} {s : State} {env results next}
    (ran : unsubscribe.run ctx env (ledger s) = .ok (results, next)) :
    ∃ _sent : Unit, env = [] ∧ s.promotions = true ∧ results.map Prod.snd = [] ∧
      (fields (stopped s)).Fit ∧ (fields (stopped s)).In next := by
  obtain rfl := no_inputs rfl ran
  have stored : (ledger s).cells.lookup "promotions" = some (.bool s.promotions) := rfl
  have alerts : (ledger s).cells.lookup "deliveries" = some (.bool s.deliveries) := rfl
  open_entry ran
  refine ⟨(), rfl, checked_1, by rw [outputs_are]; rfl, fit _, ?_⟩
  rw [after_is]
  simp [Fields.In, fields, Held.In, stopped, alerts]

theorem unsubscribe_rule (ctx : Noctium.EvalContext) (field : ctx.modulus = Noctium.Field.modulus)
    (law : OpenZeppelinPort.ConfidentialTokenNative.Coordinates ctx) (hash : Hash) (s : State)
    (run : Run) : Runs UnsubscribeBytes.circuit ctx hash (nodes s) run ↔
      s.promotions = true ∧
      run = ⟨[], holds (nodes (stopped s)), [], publicView (nodes s) (nodes (stopped s))⟩ := by
  have accepts (enabled : s.promotions = true) :
      ∃ result, unsubscribe.run ctx [] (ledger s) = .ok result := by
    have stored : (ledger s).cells.lookup "promotions" = some (.bool s.promotions) := rfl
    accept_entry
  have call := exactCall (hash := hash) (before := ledger s) (run := run) s field law rfl (start s)
  rw [circuit_rule call
    (fun _ : Unit => []) (fun _ => s.promotions = true) (fun _ => fields (stopped s)) (fun _ => [])
    (fun _ => rfl) (fun _ => declared _) succeeds (fun _ h => accepts h)]
  exact ⟨fun ⟨_, h, same⟩ => ⟨h, same⟩, fun ⟨h, same⟩ => ⟨(), h, same⟩⟩

run_cmd CellTrace.checkAxioms [``exactCall, ``succeeds, ``unsubscribe_rule]

run_cmd
  let original := String.fromUTF8! (ByteArray.mk UnsubscribeBytes.circuit.toArray)
  let select := "\"bit\": \"0x00\",\n   \"b\": \"0x00\",\n   \"a\": \"0x01\""
  for wrong in ["\"bit\": \"0x00\",\n   \"b\": \"0x01\",\n   \"a\": \"0x00\"",
                "\"bit\": \"%input_enabled\",\n   \"b\": \"0x00\",\n   \"a\": \"0x01\""] do
    let bytes := (original.replace select wrong).toUTF8.data.toList
    if bytes == UnsubscribeBytes.circuit then throwError "missing unsubscribe selection"
    if Noctium.EffectCall.check MailPrefs.state unsubscribe bytes then
      throwError "accepted a different value for promotions: {wrong}"
    let reason := Noctium.EffectCall.checkFailure MailPrefs.state unsubscribe bytes
    unless reason == some "accounts: Impact rows" do throwError "unexpected refusal: {repr reason}"

end MailProof
