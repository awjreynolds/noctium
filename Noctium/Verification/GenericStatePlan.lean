import Noctium.Backend.PlanJson
import Noctium.Verification.GenericStateLowering

namespace Noctium.Verification.GenericStatePlan
open Lean Backend

/-- The complete JSON tree at the compiler's pure native-plan seam.
Constructor validation, byte serialization and file IO are separate gates. -/
def actualTree (profile : TargetProfile) (contractName : Name)
    (state : List StateDecl) (ctor : Option Constructor) (ep : Entrypoint)
    (plan : Impact.Plan) (standaloneFile : _root_.Bool) (inputViews : List CallInputView)
    (declaration : Name := ep.circuit.name.toName) :
    Json :=
  Compiler.nativePlanJson profile contractName state ctor (Passes.pruneEntrypoint ep)
    plan standaloneFile inputViews declaration

structure Certificate (profile : TargetProfile) (contractName : Name)
    (state : List StateDecl) (ctor : Option Constructor) (ep : Entrypoint)
    (standaloneFile : _root_.Bool) (inputViews : List CallInputView)
    (relationJson planJson : Json) (plan : Impact.Plan)
    (expected : Native.Expected) (declaration : Name := ep.circuit.name.toName) : Prop where
  lowered : Zkir.lowerEntrypoint state ep = .ok relationJson
  planAccepted : Impact.lower state (Passes.pruneEntrypoint ep) = .ok plan
  expectedAccepted : Native.expectedEntrypoint state
    (Passes.pruneEntrypoint ep) = .ok expected
  nativeGate : Native.validate expected relationJson = .ok ()
  exactTree : planJson = actualTree profile contractName state ctor ep plan
    standaloneFile inputViews declaration

/-- A producer-accepted relation has a certificate for the exact plan tree
computed at the production compiler seam. External plan bytes must be bound
to this tree by a separate parser or artifact attestation. -/
theorem of_lowered (profile : TargetProfile) (contractName : Name)
    (state : List StateDecl) [FlatRoot state] (ctor : Option Constructor) (ep : Entrypoint)
    (standaloneFile : _root_.Bool) (inputViews : List CallInputView) (relationJson : Json)
    (declaration : Name := ep.circuit.name.toName)
    (lowered : Zkir.lowerEntrypoint state ep = .ok relationJson) :
    ∃ planJson plan expected, Certificate profile contractName state ctor ep
      standaloneFile inputViews relationJson planJson plan expected declaration := by
  obtain ⟨plan, expected, planAccepted, expectedAccepted, nativeGate, _⟩ :=
    GenericStateLowering.lowerEntrypoint_validated state ep relationJson lowered
  exact ⟨actualTree profile contractName state ctor ep plan standaloneFile inputViews
    declaration,
    plan, expected, ⟨lowered, planAccepted, expectedAccepted, nativeGate, rfl⟩⟩

/-- The accepted JSON tree is exactly the production serializer applied to
the accepted Impact plan. This projection deliberately retains the full tree. -/
theorem exact (certificate : Certificate profile contractName state ctor ep
    standaloneFile inputViews relationJson planJson plan expected declaration) :
    planJson = Compiler.nativePlanJson profile contractName state ctor
      (Passes.pruneEntrypoint ep) plan standaloneFile inputViews declaration :=
  certificate.exactTree

end Noctium.Verification.GenericStatePlan
