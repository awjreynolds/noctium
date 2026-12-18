import proofs.SDKPairWitnessBridge
import proofs.SDKPairWitnessVerification

namespace Noctium.SDKPairWitnessVerification

theorem soundness : Soundness := by
  intro raw call matched checked hash ctx modulus r old given proposed after native
  obtain ⟨valid, inputEq, writeEq, finalEq⟩ :=
    (native_iff raw call matched checked hash r old given proposed after).mp native
  exact ⟨(accepted ctx modulus r old _ _).mpr ⟨valid, rfl, rfl⟩, inputEq, writeEq, finalEq⟩

theorem completeness : Completeness := by
  intro raw call matched checked hash ctx modulus r old out after source
  obtain ⟨valid, returned, written⟩ := (accepted ctx modulus r old out after).mp source
  exact ⟨returned, written, (native_iff raw call matched checked hash r old _ _ _).mpr
    ⟨valid, rfl, rfl, rfl⟩⟩

end Noctium.SDKPairWitnessVerification
