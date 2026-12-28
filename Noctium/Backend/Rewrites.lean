import Noctium.Backend.RangeDedup
import Noctium.Backend.NativeExpected

namespace Noctium.Backend.Zkir

open Lean

inductive Rewrites where
  | disabled
  | rangeAndAssertions
  | includingComparisons
  deriving BEq

def optimizedInstructions (rewrites : Rewrites) (instructions : Array Json) : Array Json :=
  match rewrites with
  | .disabled => instructions
  | .rangeAndAssertions => RangeDedup.removeDuplicateAssertions (RangeDedup.run instructions)
  | .includingComparisons =>
    RangeDedup.removeDuplicateAssertions (RangeDedup.reuseComparisons (RangeDedup.run instructions))

def optimizedExpected (rewrites : Rewrites) (expected : Native.Expected) : Native.Expected :=
  if rewrites == .disabled then expected
  else {expected with assertions := expected.assertions.eraseDups}

end Noctium.Backend.Zkir
