import Proof
import proofs.EffectCallPlan

namespace Noctium.OwnedCalls

open Verification NativeRelation EffectCall Mine.Accounting

variable {circuit impact : ArtifactBytes.Bytes} {ctx : EvalContext} {hash : Hash}
  {state : LedgerState} {xs : List Node} {out : Outcome} {book : Book} {issued : Nat}

theorem transfer_bytes (checked : check Mine.state transfer circuit = Bool.true)
    (planned : checkPlan `Mine Mine.constructor Mine.state transfer circuit impact = Bool.true)
    (sound : Sound state book issued) (encoded : encodeState Mine.state state = some xs)
    (native : Accepted circuit ctx hash xs state.events out) :
    Builds `Mine Mine.constructor Mine.state transfer circuit impact ctx hash state xs out ∧
    ∃ env next a b n book', CalledWith Mine.state transfer ctx state env out ∧
      encodeState Mine.state next = some out.state ∧ sender.eval ctx env = .ok a ∧
      receiver.eval ctx env = .ok b ∧ amount.eval ctx env = .ok n ∧ a ≠ b ∧
      n ≤ balance book a ∧ Sound next book' issued ∧ balance book' a = balance book a - n ∧
      balance book' b = balance book b + n ∧
      ∀ who, who ≠ a → who ≠ b → balance book' who = balance book who := by
  refine ⟨accepted_builds checked planned encoded native, ?_⟩
  obtain ⟨env, called⟩ := to_called checked encoded native
  obtain ⟨made, final, results, next, log, ran, _, _, _, _, after, _⟩ := id called
  obtain ⟨a, b, n, book', moves⟩ := transferMoves sound ran
  exact ⟨env, next, a, b, n, book', called, after, moves⟩

theorem mint_bytes (checked : check Mine.state mint circuit = Bool.true)
    (planned : checkPlan `Mine Mine.constructor Mine.state mint circuit impact = Bool.true)
    (sound : Sound state book issued) (encoded : encodeState Mine.state state = some xs)
    (native : Accepted circuit ctx hash xs state.events out) :
    Builds `Mine Mine.constructor Mine.state mint circuit impact ctx hash state xs out ∧
    ∃ env next s owner n book', CalledWith Mine.state mint ctx state env out ∧
      encodeState Mine.state next = some out.state ∧ secret.eval ctx env = .ok s ∧
      ctx.persistentHash32 s = .ok owner ∧
      state.cells.lookup "owner" = some (.bytes 32 owner) ∧ amount.eval ctx env = .ok n ∧
      Sound next book' (issued + n) := by
  refine ⟨accepted_builds checked planned encoded native, ?_⟩
  obtain ⟨env, called⟩ := to_called checked encoded native
  obtain ⟨made, final, results, next, log, ran, _, _, _, _, after, _⟩ := id called
  obtain ⟨s, owner, given, hashed, stored⟩ := mintAuthorized ran
  obtain ⟨book', n, asked, kept⟩ := mintSound sound ran
  exact ⟨env, next, s, owner, n, book', called, after, given, hashed, stored, asked, kept⟩

run_cmd do
  for root in [``transfer_bytes, ``mint_bytes] do
    for used in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains used do
        throwError "unapproved axiom {used} in {root}"

#eval show IO Unit from do
  let some directory ← IO.getEnv "EFFECT_CALL_ARTIFACTS"
    | throw (IO.userError "EFFECT_CALL_ARTIFACTS must name the artifact directory")
  for call in [transfer, mint] do
    let emitted (suffix : String) := return (← IO.FS.readBinFile
      (System.FilePath.mk directory / s!"Mine.{call.name}.{suffix}")).data.toList
    let circuit ← emitted "zkir"
    unless check Mine.state call circuit do
      throw (IO.userError s!"{call.name}: the circuit failed its check")
    unless checkPlan `Mine Mine.constructor Mine.state call circuit (← emitted "impact.json") do
      throw (IO.userError s!"{call.name}: the plan failed its check")
    IO.println s!"Owned {call.name}: both premises hold for the emitted files"

end Noctium.OwnedCalls
