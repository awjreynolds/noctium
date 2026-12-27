import proofs.SDKScalarRelation
import proofs.SDKPairWitnessRelation
import proofs.SDKConstructorInspectRelation
import proofs.SDKPairCallerRelation
import proofs.SDKPairArgumentsRelation
import proofs.GuardedWitnessRelation
import proofs.SDKInitializerRelation

namespace Noctium

open Lean Verification

theorem SDKScalarRelation.checked_iff (raw : Json) :
    SDKScalarRelation.checked raw = Bool.true ↔ SDKScalarRelation.decode raw = .ok SDKScalarRelation.program := by
  cases h : SDKScalarRelation.decode raw <;> simp [SDKScalarRelation.checked, h]

#guard SDKScalarRelation.checked (NativeRelationJson.encode SDKScalarRelation.program)

theorem SDKPairWitnessRelation.checked_iff (raw : Json) :
    SDKPairWitnessRelation.checked raw = Bool.true ↔ NativeRelationJson.decode raw = .ok SDKPairWitnessRelation.program := by
  cases h : NativeRelationJson.decode raw <;> simp [SDKPairWitnessRelation.checked, h]

#guard SDKPairWitnessRelation.checked (NativeRelationJson.encode SDKPairWitnessRelation.program)

theorem SDKConstructorInspectRelation.checked_iff (raw : Json) :
    SDKConstructorInspectRelation.checked raw = Bool.true ↔ NativeRelationJson.decode raw = .ok SDKConstructorInspectRelation.program := by
  cases h : NativeRelationJson.decode raw <;> simp [SDKConstructorInspectRelation.checked, h]

#guard SDKConstructorInspectRelation.checked (NativeRelationJson.encode SDKConstructorInspectRelation.program)

theorem SDKPairCallerRelation.checked_iff (raw : Json) :
    SDKPairCallerRelation.checked raw = Bool.true ↔ NativeRelationJson.decode raw = .ok SDKPairCallerRelation.program := by
  cases h : NativeRelationJson.decode raw <;> simp [SDKPairCallerRelation.checked, h]

#guard SDKPairCallerRelation.checked (NativeRelationJson.encode SDKPairCallerRelation.program)

theorem SDKPairArgumentsRelation.checked_iff (raw : Json) :
    SDKPairArgumentsRelation.checked raw = Bool.true ↔ NativeRelationJson.decodeScalarCall raw = .ok SDKPairArgumentsRelation.call := by
  cases h : NativeRelationJson.decodeScalarCall raw <;> simp [SDKPairArgumentsRelation.checked, h]

theorem GuardedWitnessRelation.checked_iff (raw : Json) :
    GuardedWitnessRelation.checked raw = Bool.true ↔ GuardedWitnessRelation.decode raw = .ok GuardedWitnessRelation.program := by
  cases h : GuardedWitnessRelation.decode raw <;> simp [GuardedWitnessRelation.checked, h]

theorem SDKInitializerRelation.checked_iff (raw : Json) :
    SDKInitializerRelation.checked raw = Bool.true ↔ SDKInitializerRelation.decode raw = .ok SDKInitializerRelation.plan := by
  cases h : SDKInitializerRelation.decode raw <;> simp [SDKInitializerRelation.checked, h]

end Noctium
