import Proof
import proofs.EffectCallKernel

namespace Noctium.OwnedKernel

open Verification NativeRelation EffectCall Mine.Accounting

artifact_bytes mintCircuit "EFFECT_CALL_ARTIFACTS" "Mine.mint.zkir"
artifact_bytes mintPlan "EFFECT_CALL_ARTIFACTS" "Mine.mint.impact.json"
artifact_bytes transferCircuit "EFFECT_CALL_ARTIFACTS" "Mine.transfer.zkir"
artifact_bytes transferPlan "EFFECT_CALL_ARTIFACTS" "Mine.transfer.impact.json"

theorem mint_checked : check Mine.state mint mintCircuit = Bool.true := by
  rw [fast.Noctium.EffectCall.check.equal]
  decide +kernel

theorem mint_agreed : checkAgreed Mine.state mint mintCircuit mintPlan = Bool.true := by
  rw [fastPlan.Noctium.EffectCall.checkAgreed.equal]
  decide +kernel

theorem transfer_checked : check Mine.state transfer transferCircuit = Bool.true := by
  rw [fast.Noctium.EffectCall.check.equal]
  decide +kernel

theorem transfer_agreed :
    checkAgreed Mine.state transfer transferCircuit transferPlan = Bool.true := by
  rw [fastPlan.Noctium.EffectCall.checkAgreed.equal]
  decide +kernel

variable {ctx : EvalContext} {hash : Hash} {state : LedgerState} {xs : List Node}
  {out : Outcome} {book : Book} {issued : Nat}

theorem mint_file_iff (modulus : ctx.modulus = Field.modulus)
    (law : OpenZeppelinPort.ConfidentialTokenNative.Coordinates ctx) (hash : Hash)
    (encoded : encodeState Mine.state state = some xs) :
    Accepted mintCircuit ctx hash xs state.events out ↔ Called Mine.state mint ctx state out :=
  iff_source mint_checked modulus law hash encoded

theorem transfer_file_iff (modulus : ctx.modulus = Field.modulus)
    (law : OpenZeppelinPort.ConfidentialTokenNative.Coordinates ctx) (hash : Hash)
    (encoded : encodeState Mine.state state = some xs) :
    Accepted transferCircuit ctx hash xs state.events out ↔
      Called Mine.state transfer ctx state out :=
  iff_source transfer_checked modulus law hash encoded

theorem mint_file (sound : Sound state book issued)
    (encoded : encodeState Mine.state state = some xs)
    (native : Accepted mintCircuit ctx hash xs state.events out) :
    FollowedBy Mine.state mint mintCircuit mintPlan ctx hash state xs out ∧
    ∃ env next s owner n book', CalledWith Mine.state mint ctx state env out ∧
      encodeState Mine.state next = some out.state ∧ secret.eval ctx env = .ok s ∧
      ctx.persistentHash32 s = .ok owner ∧
      state.cells.lookup "owner" = some (.bytes 32 owner) ∧ amount.eval ctx env = .ok n ∧
      Sound next book' (issued + n) := by
  refine ⟨accepted_followed mint_checked mint_agreed encoded native, ?_⟩
  obtain ⟨env, called⟩ := to_called mint_checked encoded native
  obtain ⟨made, final, results, next, log, ran, _, _, _, _, after, _⟩ := id called
  obtain ⟨s, owner, given, hashed, stored⟩ := mintAuthorized ran
  obtain ⟨book', n, asked, kept⟩ := mintSound sound ran
  exact ⟨env, next, s, owner, n, book', called, after, given, hashed, stored, asked, kept⟩

theorem transfer_file (sound : Sound state book issued)
    (encoded : encodeState Mine.state state = some xs)
    (native : Accepted transferCircuit ctx hash xs state.events out) :
    FollowedBy Mine.state transfer transferCircuit transferPlan ctx hash state xs out ∧
    ∃ env next a b n book', CalledWith Mine.state transfer ctx state env out ∧
      encodeState Mine.state next = some out.state ∧ sender.eval ctx env = .ok a ∧
      receiver.eval ctx env = .ok b ∧ amount.eval ctx env = .ok n ∧ a ≠ b ∧
      n ≤ balance book a ∧ Sound next book' issued ∧ balance book' a = balance book a - n ∧
      balance book' b = balance book b + n ∧
      ∀ who, who ≠ a → who ≠ b → balance book' who = balance book who := by
  refine ⟨accepted_followed transfer_checked transfer_agreed encoded native, ?_⟩
  obtain ⟨env, called⟩ := to_called transfer_checked encoded native
  obtain ⟨made, final, results, next, log, ran, _, _, _, _, after, _⟩ := id called
  obtain ⟨a, b, n, book', moves⟩ := transferMoves sound ran
  exact ⟨env, next, a, b, n, book', called, after, moves⟩

run_cmd do
  for root in [``mint_file_iff, ``transfer_file_iff, ``mint_file, ``transfer_file] do
    let used ← Lean.collectAxioms root
    for used in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains used do
        throwError "unapproved axiom {used} in {root}"
    Lean.logInfo m!"{root}: {used}"

end Noctium.OwnedKernel
