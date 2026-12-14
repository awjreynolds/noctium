import Noctium.Verification.GenericStateReadTape

namespace Noctium.Verification.GenericStateGuardTape
open Backend

private def absenceName (ordinal : Nat) : String := s!"_noctium_absence_{ordinal}"

/-- The actual source effect's guard contribution at the live read count. -/
def effectGuardChunk (effect : Effect) (ordinal : Nat) : List (Expr .bool) :=
  match effect with
  | .require condition => [condition]
  | .requireAbsent .. =>
    [.eq (.ref (absenceName ordinal) : Expr .bool)
      (.bool false)]
  | _ => []

def guardChunks : List Effect → Nat → List (List (Expr .bool))
  | [], _ => []
  | effect :: rest, ordinal =>
    effectGuardChunk effect ordinal ::
      guardChunks rest (ordinal + (GenericStateReadTape.effectReadChunk effect ordinal).length)

end Noctium.Verification.GenericStateGuardTape
