import Noctium.Authoring.Expression.Shared
import Noctium.Frontend.Surface.Aggregates

namespace Noctium.Authoring.Internal
open Lean Elab Command Surface
open Noctium.Helpers

def selectedCodec (name : TSyntax `ident) : ExprM (Helpers.Wire.Codec × String) := do
  let some ((_, codec), index) := (← get).codecs.zipIdx.find? (fun (candidate, _) => candidate.1 == name.getId)
    | throwErrorAt name s!"add codec '{name.getId}' to the circuit's using clause"
  pure (codec, Helpers.Wire.codecName index)

def lowerProjection (stx : Syntax) (value : Lowered)
    (projection : Types.Projection) : ExprM Lowered := do
  let .composite parent := value.type | throwErrorAt stx "projection requires an aggregate value"
  let composites := (← get).composites
  let span ← spanValue stx
  let child ← match Helpers.projectedType composites span parent projection with
    | .ok child => pure child
    | .error diagnostic => throwErrorAt stx diagnostic.message
  match projection, child with
  | .field _, .scalar .jubjubPoint
  | .field _, .scalar (.foreign (.point _)) =>
    modify fun state => {state with requiresOutputViews := _root_.Bool.true}
  | _, _ => pure ()
  let segment? : Option String := match projection with
    | .field name => some name
    | .tupleIndex index | .vectorIndex index => some (toString index)
    | .enumField _ name => some name
    | .byteIndex index => some (toString index)
    | .enumTag => none
  let (nominalUInt, nominalUIntFields) := match segment? with
    | some segment => selectNominalUIntFields value.nominalUIntFields segment
        (Helpers.resultTypeOfComposite child)
    | none => (none, [])
  pure {value with
    type := Helpers.resultTypeOfComposite child
    term := namedUIntTerm nominalUInt (.project value.term projection)
    nominalUInt
    nominalUIntFields}

def payloadLeaves (site : Syntax) (value : Lowered) (layout : Types.Layout)
    (reference : Helpers.Term) : ExprM (List Helpers.Term) := do
  match Helpers.Iteration.flattenResult (← liftM (spanValue site)) value.type layout (value.rawUIntTerm reference) with
  | .ok leaves => pure leaves
  | .error diagnostic => throwErrorAt site diagnostic.message

def stageValues (context : LowerContext) (site : Syntax) (values : List Lowered) :
    ExprM (List Statement × List Helpers.Term) := do
  let span ← liftM (spanValue site)
  let (before, references, _) ← stageIterationValues context.callPrefix context.env span values
  pure (before, references)

end Noctium.Authoring.Internal
