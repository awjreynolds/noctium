import proofs.SDKInitializerBridge
import proofs.SDKInitializerVerification

namespace Noctium.SDKInitializerVerification

open Lean SDKInitializerRelation

theorem soundness : Soundness := by
  intro raw ok ctx modulus args host success
  obtain ⟨n, encoded, rfl⟩ := (initialize_iff raw ok args host).mp success
  exact ⟨n, encoded, (accepted ctx modulus n.val _).mpr ⟨n, rfl, rfl⟩, slots_match n, rfl⟩

theorem completeness : Completeness := by
  intro raw ok ctx modulus seed source success
  obtain ⟨n, rfl, rfl⟩ := (accepted ctx modulus seed source).mp success
  exact ⟨n, rfl, rfl, (initialize_iff raw ok _ _).mpr ⟨n, rfl, rfl⟩, slots_match n⟩

theorem overflow_rejected (raw : Json) (ok : checked raw = Bool.true)
    (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (seed : Nat) (large : 65535 < seed) :
    evaluate ctx seed = .error "noncanonical value 'seedValue'" ∧
    initializeState raw (arguments seed) = none :=
  ⟨rejected ctx modulus seed large, overflow raw ok seed large⟩

end Noctium.SDKInitializerVerification
