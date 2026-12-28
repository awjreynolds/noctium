import Noctium.AddressRole
import Noctium.Frontend.Core.Expression.Shared
import Noctium.Frontend.Surface.Aggregates
import Noctium.GuardedExpression

namespace Noctium.Frontend.Core.Internal
open Lean Elab Command Surface

def lowerAggregate (site : TSyntax `nlexpr) :
    Aggregate (TSyntax `nlexpr) → CommandElabM (Ty × TSyntax `term)
  | .defaultScalar target => do
    let target ← readTy target
    if let .bytes length := target then
      if length > maxByteLiteralLength then
        throwErrorAt site "byte default exceeds the materialization budget"
    pure (target, ← `(Noctium.GuardedExpression.zeroValue $(← tyTerm target)))
  | .branch .. | .either .. | .present _ | .absentScalar _ | .absentNamed _ | .absentPayload _
  | .defaultPayload _ | .record .. | .sequence .. | .payloadVector .. | .slice .. | .field ..
  | .element .. | .enumTag _ | .enumMember .. | .enumCast .. | .enumDecode .. | .codec .. =>
    throwErrorAt site "unsupported Noctium expression"

def aggregateMayFail : Aggregate (TSyntax `nlexpr) → _root_.Bool
  | .defaultScalar _ | .branch .. | .either .. | .present _ | .absentScalar _ | .absentNamed _
  | .absentPayload _ | .defaultPayload _ | .record .. | .sequence .. | .payloadVector ..
  | .slice .. | .field .. | .element .. | .enumTag _ | .enumMember .. | .enumCast ..
  | .enumDecode .. | .codec .. => Bool.false

def aggregateTrace : Aggregate (TSyntax `nlexpr) → CommandElabM (LeafTrace × Option Ty)
  | .defaultScalar target =>
    return (.raw, some (← readCircuitSourceType target Bool.true Bool.true).type)
  | .branch .. | .either .. | .present _ | .absentScalar _ | .absentNamed _ | .absentPayload _
  | .defaultPayload _ | .record .. | .sequence .. | .payloadVector .. | .slice .. | .field ..
  | .element .. | .enumTag _ | .enumMember .. | .enumCast .. | .enumDecode .. | .codec .. =>
    pure (.undetermined, none)

end Noctium.Frontend.Core.Internal
