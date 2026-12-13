import proofs.ConfidentialTokenMintNativeMeaning
import proofs.ConfidentialTokenMintRunExamples

namespace OpenZeppelinPort.ConfidentialTokenMintOracles
open Noctium ConfidentialTokenMintNativeMeaning

/-- The source may already have a validated point where the native relation
reads two coordinates. Decoding preserves those coordinates in both directions.
Successful source evaluation checks output ranges and digest sizes locally. -/
structure Laws (ctx : EvalContext) : Prop where
  modulus : ctx.modulus = Field.modulus
  roundtrip : ∀ {p}, ValidPoint ctx p → ctx.jubjub.fromCoordinates p.1 p.2 = .ok p
  coordinates : ∀ {x y p}, ctx.jubjub.fromCoordinates x y = .ok p → p = (x, y)

theorem example_laws : Laws ConfidentialTokenMintRunExamples.testContext :=
  ⟨rfl, fun _ => rfl, fun h => (Except.ok.inj h).symm⟩

end OpenZeppelinPort.ConfidentialTokenMintOracles
