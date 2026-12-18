import proofs.SDKConstructorInspectBridge
import proofs.SDKConstructorInspectVerification

namespace Noctium.SDKConstructorInspectVerification

theorem soundness : Soundness := by
  intro raw call matched checked hash ctx modulus allow amount spent obs after sat
  have verified := (native_iff raw call matched checked hash allow amount spent obs after).mp sat
  exact ⟨(accepted ctx modulus allow amount spent _ _).mpr
    ⟨verified.1, verified.2.1, rfl, rfl⟩, verified⟩

theorem completeness : Completeness := by
  intro raw call matched checked hash ctx modulus allow amount spent out after success
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (accepted ctx modulus allow amount spent out after).mp success
  exact ⟨rfl, rfl, rfl, (native_iff raw call matched checked hash _ amount _ _ _).mpr
    ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

end Noctium.SDKConstructorInspectVerification
