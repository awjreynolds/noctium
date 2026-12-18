import proofs.SDKPairArgumentsBridge
import proofs.SDKPairArgumentsVerification

namespace Noctium.SDKPairArgumentsVerification

theorem soundness : Soundness := by
  intro raw call matched checked hash ctx modulus r old given proposed header returns after aligned native
  obtain ⟨args, valid, returned, inputEq, writeEq, finalEq⟩ :=
    (native_iff raw call matched checked hash r old given proposed header returns after).mp ⟨aligned, native⟩
  exact ⟨(accepted ctx modulus r old _ _).mpr ⟨valid, rfl, rfl⟩,
    args, (return_iff _ _).mpr returned, returned, inputEq, writeEq, finalEq⟩

theorem completeness : Completeness := by
  intro raw call matched checked hash ctx modulus r old out after source
  obtain ⟨valid, rfl, rfl⟩ := (accepted ctx modulus r old out after).mp source
  obtain ⟨header, native⟩ := (native_iff raw call matched checked hash r old _ _ _ _ _).mpr
    ⟨rfl, valid, rfl, rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, header, (return_iff _ _).mpr rfl, native⟩

end Noctium.SDKPairArgumentsVerification
