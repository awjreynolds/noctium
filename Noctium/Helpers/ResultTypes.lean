import Noctium.Helpers.SourceLimits

namespace Noctium.Helpers

open Noctium.Helpers.Internal

def commonType : ResultType → ResultType → Option ResultType
  | .unit, .unit => some .unit
  | .scalar left, .scalar right => (.scalar ·) <$> Types.scalarLeastUpperBound? left right
  | .composite left, .composite right =>
    (.composite ·) <$> Types.CompositeType.leastUpperBound? left right
  | _, _ => none

def subtype (source target : ResultType) : Bool := commonType source target == some target

/-- Vector and tuple representations are interchangeable when lengths and
ordered element types agree. Nominal records still require the same identity. -/
partial def sequenceSubtype :
    Types.CompositeType → Types.CompositeType → Bool
  | .scalar (.uint _), .scalar .native => false
  | .tuple source, .tuple target =>
    source.length == target.length &&
      (source.zip target).all fun (source, target) =>
        sequenceSubtype source target
  | .vector sourceLength source, .vector targetLength target =>
    sourceLength == targetLength && sequenceSubtype source target
  | .vector length element, .tuple items =>
    length == items.length && length ≤ Types.defaultLimits.maxVectorLength &&
      items.all (sequenceSubtype element)
  | .tuple items, .vector length element =>
    length == items.length && length ≤ Types.defaultLimits.maxVectorLength &&
      items.all (fun item => sequenceSubtype item element)
  | source, target => source.isSubtype target

def BytesOp.acceptsAggregateBytes (operation : BytesOp) (expected : Ty)
    (actual : ResultType) : Bool :=
  match operation, expected, actual with
  | .fabDigest .., .bytes length, .composite (.bytes actualLength) => length == actualLength
  | .fabHashToCurve .., .bytes length, .composite (.bytes actualLength) => length == actualLength
  | _, _, _ => false

def Internal.scalar (span : SourceSpan) : ResultType → Except Diagnostic Ty
  | .scalar ty => pure ty
  | .unit => fail span "unit is not a scalar helper argument"
  | .composite _ => fail span "aggregate helper value is not a scalar"

def resultTypeOfComposite : Types.CompositeType → ResultType
  | .unit => .unit
  | .scalar type => .scalar type
  | type => .composite type

def indexResultType (span : SourceSpan) (parent index : ResultType) : Except Diagnostic ResultType := do
  let .composite (.vector length element) := parent
    | fail span "dynamic aggregate index requires a vector value"
  unless length > 0 do fail span "cannot dynamically index an empty aggregate vector"
  let indexType ← scalar span index
  unless indexType == .native || (match indexType with | .uint _ => true | _ => false) do
    fail span "aggregate index requires Native or UInt"
  pure (resultTypeOfComposite element)

def Internal.common (span : SourceSpan) (left right : Ty) : Except Diagnostic Ty := do
  if subtype (.scalar left) (.scalar right) then pure right
  else if subtype (.scalar right) (.scalar left) then pure left
  else fail span "incompatible helper scalar types"

end Noctium.Helpers
