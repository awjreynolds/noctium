import Noctium.Authoring.Expression.Shared
import Noctium.Frontend.Surface.Aggregates

namespace Noctium.Authoring.Internal
open Lean Elab Command Surface
open Noctium.Helpers

def selectedCodec (name : TSyntax `ident) : ExprM (Helpers.Wire.Codec × String) := do
  let some ((_, codec), index) := (← get).codecs.zipIdx.find? (fun (candidate, _) => candidate.1 == name.getId)
    | throwErrorAt name s!"add codec '{name.getId}' to the circuit's using clause"
  pure (codec, Helpers.Wire.codecName index)

def prefixNominalUIntFields (segment : String)
    (fields : List (List String × NominalUIntType)) : List (List String × NominalUIntType) :=
  fields.map fun (path, nominalUInt) => (segment :: path, nominalUInt)

def loweredNominalUIntFields (value : Lowered) : List (List String × NominalUIntType) :=
  match value.type, value.nominalUInt with
  | .scalar (.uint _), some nominalUInt => [([], nominalUInt)]
  | _, _ => value.nominalUIntFields

def indexedNominalUIntFields (fields : List Lowered) :=
  fields.zipIdx.flatMap fun (field, index) =>
    prefixNominalUIntFields (toString index) (loweredNominalUIntFields field)

def selectNominalUIntFields (fields : List (List String × NominalUIntType))
    (segment : String) (child : ResultType) :
    Option NominalUIntType × List (List String × NominalUIntType) := Id.run do
  let selectedFields : List (List String × NominalUIntType) := fields.filterMap fun (path, nominalUInt) =>
    match path with
    | head :: rest => if head == segment then some (rest, nominalUInt) else none
    | [] => none
  let nominalUInt := match child with
    | .scalar (.uint _) => (selectedFields.find? fun (path, _) => path.isEmpty).map Prod.snd
    | _ => none
  let nestedFields := match child with
    | .scalar _ => []
    | _ => selectedFields.filterMap fun (path, nominalUInt) =>
        if path.isEmpty then none else some (path, nominalUInt)
  return (nominalUInt, nestedFields)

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
    term := .project value.term projection
    nominalUInt
    nominalUIntFields}

def payloadLeaves (site : Syntax) (value : Lowered) (layout : Types.Layout)
    (reference : Helpers.Term) : ExprM (List Helpers.Term) := do
  match Helpers.Iteration.flattenResult (← liftM (spanValue site)) value.type layout reference with
  | .ok leaves => pure leaves
  | .error diagnostic => throwErrorAt site diagnostic.message

def stageValues (context : LowerContext) (site : Syntax) (values : List Lowered) :
    ExprM (List Statement × List Helpers.Term) := do
  let span ← liftM (spanValue site)
  let (before, references, _) ← stageIterationValues context.callPrefix context.env span values
  pure (before, references)

end Noctium.Authoring.Internal
