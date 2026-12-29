import Noctium.AddressRole
import Noctium.Frontend.Core.Expression.Shared
import Noctium.Frontend.Surface.Aggregates
import Noctium.GuardedExpression

namespace Noctium.Frontend.Core.Internal
open Lean Elab Command Surface

def lowerAggregate (scope : NameScope) (site : Tree) :
    Aggregate Tree → CommandElabM (Reading Checked)
  | .defaultScalar target => withoutFields scope site fun scope => scope.read fun mode _ => do
    let target ← readTypeIn target mode
    if let (.uint, none) := (mode, target.2) then
      throwErrorAt site "nominal UInt values require an explicit cast before this operation"
    if let .bytes length := target.1 then
      if length > maxByteLiteralLength then
        throwErrorAt site "byte default exceeds the materialization budget"
    let term ← `(Noctium.GuardedExpression.zeroValue $(← tyTerm target.1))
    pure (.named target term {leaf := .raw})
  | .branch .. | .either .. | .present _ | .absentScalar _ | .absentNamed _ | .absentPayload _
  | .defaultPayload _ | .record .. | .sequence .. | .payloadVector .. | .slice .. | .field ..
  | .element .. | .enumTag _ | .enumMember .. | .enumCast .. | .enumDecode .. | .codec .. =>
    throwErrorAt site "unsupported Noctium expression"

def aggregateMayFail : Aggregate Tree → _root_.Bool
  | .defaultScalar _ | .branch .. | .either .. | .present _ | .absentScalar _ | .absentNamed _
  | .absentPayload _ | .defaultPayload _ | .record .. | .sequence .. | .payloadVector ..
  | .slice .. | .field .. | .element .. | .enumTag _ | .enumMember .. | .enumCast ..
  | .enumDecode .. | .codec .. => Bool.false

end Noctium.Frontend.Core.Internal
