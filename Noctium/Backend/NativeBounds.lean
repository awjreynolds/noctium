import Noctium.Backend.NativeMeaning

namespace Noctium.Backend.Native

def missingBound (bounds : List (Term × Nat)) : String :=
  if bounds.any fun
    | (.constant value, maximum) => maximum < value
    | _ => false
  then "constant violates native range/equality constraint"
  else "typed source range/Boolean requirement is absent from native constraints"

end Noctium.Backend.Native
