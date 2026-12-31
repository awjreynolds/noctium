import Noctium.Frontend.Core.Operations

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

namespace Frontend.Core.Internal

partial def claimedCommitment (value : Tree) :
    Option (CallCommitment Tree × Tree) :=
  match value.form with
  | .control (.commitment form) => some (form, value)
  | .control (.disclose value) => claimedCommitment value
  | _ => none

def claimsByReference (value : Tree) : _root_.Bool :=
  match claimedCommitment value with
  | some ({callee := .reference, ..}, _) => Bool.true
  | _ => Bool.false

partial def wrapClaimDisclosures (source : TSyntax `nlexpr)
    (value : TSyntax `term) : CommandElabM (TSyntax `term) := do
  match (readTree source).form with
  | .control (.disclose inner) => do
    let value ← wrapClaimDisclosures inner.source value
    `(Noctium.Expr.disclose $(← spanTerm source) $value)
  | _ => pure value

end Frontend.Core.Internal

private def eventKind (name : TSyntax `ident) : CommandElabM (EventKind × TSyntax `term) := do
  match name.getId.toString with
  | "ShieldedSpend" => pure (.shieldedSpend, ← `(Noctium.EventKind.shieldedSpend))
  | "ShieldedReceive" => pure (.shieldedReceive, ← `(Noctium.EventKind.shieldedReceive))
  | "ShieldedMint" => pure (.shieldedMint, ← `(Noctium.EventKind.shieldedMint))
  | "ShieldedBurn" => pure (.shieldedBurn, ← `(Noctium.EventKind.shieldedBurn))
  | "UnshieldedSpend" => pure (.unshieldedSpend, ← `(Noctium.EventKind.unshieldedSpend))
  | "UnshieldedReceive" => pure (.unshieldedReceive, ← `(Noctium.EventKind.unshieldedReceive))
  | "UnshieldedMint" => pure (.unshieldedMint, ← `(Noctium.EventKind.unshieldedMint))
  | "UnshieldedBurn" => pure (.unshieldedBurn, ← `(Noctium.EventKind.unshieldedBurn))
  | "Paused" => pure (.paused, ← `(Noctium.EventKind.paused))
  | "Unpaused" => pure (.unpaused, ← `(Noctium.EventKind.unpaused))
  | "Misc" => pure (.misc, ← `(Noctium.EventKind.misc))
  | _ => throwErrorAt name "unknown standard event"

private def serializeEventField (env : Bindings) (source : TSyntax `nlexpr) :
    EventFieldType → CommandElabM (TSyntax `term)
  | .bytes length => checkedExpression env source (.bytes length)
  | .flag => do
    let value ← checkedExpression env source .bool
    `(Noctium.Wire.ScalarCodec.encode $(← wireCodecTerm .bool) $value)
  | .amount => do
    let ty := Ty.uint (2 ^ 128 - 1)
    let value ← checkedExpression env source ty
    `(Noctium.Wire.ScalarCodec.encode $(← wireCodecTerm ty) $value)

private partial def concatenateEventFields : List (Nat × TSyntax `term) →
    CommandElabM (TSyntax `term)
  | [] => `(Noctium.Expr.bytesLiteral 0 [])
  | [(_, field)] => pure field
  | fields => do
    -- A balanced tree keeps wide fields from being encoded after every small one.
    let middle := (fields.length + 1) / 2
    let leftFields := fields.take middle
    let rightFields := fields.drop middle
    let left ← concatenateEventFields leftFields
    let right ← concatenateEventFields rightFields
    `(Noctium.Expr.concatBytes
      (leftLength := $(quote (leftFields.map Prod.fst).sum))
      (rightLength := $(quote (rightFields.map Prod.fst).sum)) $left $right)

namespace Frontend.Core.Internal

def elaborateEvent (env : Bindings) (event : TSyntax `ident)
    (fields : Array (TSyntax `nleventfield)) : CommandElabM (TSyntax `term) := do
  let (kind, kindTerm) ← eventKind event
  let mut values : List (String × TSyntax `nlexpr) := []
  for field in fields do
    let `(nleventfield| $name:ident := $value:nlexpr) := field
      | throwErrorAt field "expected a named event field"
    let key := name.getId.toString
    unless (kind.fields.lookup key).isSome do
      throwErrorAt name "unknown field '{key}' for event '{event.getId}'"
    if (values.lookup key).isSome then
      throwErrorAt name "duplicate event field '{key}'"
    values := (key, value) :: values
  let encoded ← kind.fields.mapM fun (name, ty) => do
    let some value := values.lookup name | throwErrorAt event "missing event field '{name}'"
    pure (ty.width, ← serializeEventField env value ty)
  let payload ← concatenateEventFields encoded
  `(Noctium.Effect.emitEvent $kindTerm $payload)

end Frontend.Core.Internal

end Noctium
