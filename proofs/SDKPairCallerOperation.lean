import proofs.SDKPairCallerBridge
import proofs.SDKPairCallerVerification

namespace Noctium.SDKPairCallerVerification

open SDKPairCallerImpact (trace)

theorem soundness : Soundness := by
  intro raw call matched checked hash ctx modulus route ok f agree obs sat
  have canonical := (native_iff raw call matched checked hash route ok f obs).mp sat
  subst obs
  obtain ⟨_, inspected, refused⟩ := functional.2.2.2.2.2 ctx modulus f route ok
  exact ⟨(inspected _ _ _).mpr ⟨rfl, rfl, agree, (hash (privateFields f)).isLt⟩,
    rfl, fields_exact f, refused⟩

theorem completeness : Completeness := by
  intro raw call matched checked hash ctx modulus route ok f agree target op digest success
  obtain ⟨_, inspected, _⟩ := functional.2.2.2.2.2 ctx modulus f route ok
  obtain ⟨addr, sel, computed, _⟩ := (inspected target op digest).mp success
  have same : (hash (privateFields f)).val = digest := Except.ok.inj (agree.symm.trans computed)
  exact ⟨trace route (hash (privateFields f)),
    (native_iff raw call matched checked hash route ok f _).mpr rfl, addr.symm, sel.symm, same⟩

end Noctium.SDKPairCallerVerification
