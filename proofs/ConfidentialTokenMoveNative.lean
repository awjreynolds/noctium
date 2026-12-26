import proofs.ConfidentialTokenNativeExact

/-! The emitted circuit and Impact plan of `_move` accept exactly the source calls.
`check` runs on the emitted bytes, so no compiled artifact is trusted here. -/
namespace OpenZeppelinPort.ConfidentialTokenMove.Native

open Noctium Verification NativeRelation ConfidentialTokenNative
open ConfidentialTokenMintImpactMachine

def moveEntry : Entrypoint := OpenZeppelinPort.ConfidentialToken.entrypoints[4]'(by decide)

variable {ctx : EvalContext} {state : LedgerState} {xs : Ledger}
  {circuit impact : ArtifactBytes.Bytes} {streams : InputStreams} {prior : List Cell}
  {returned : List Scalar} {last : Machine}

/-- The circuit and plan bytes compute the source entrypoint. -/
abbrev checked (circuit impact : ArtifactBytes.Bytes) : _root_.Bool :=
  check moveEntry circuit impact

theorem source_to_native (ok : checked circuit impact = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState state = some xs)
    (source : Called moveEntry ctx state streams prior returned last) :
    Accepted moveEntry circuit impact ctx hash xs streams prior returned last :=
  to_accepted ok modulus law hash encoded source

theorem native_to_source (ok : checked circuit impact = Bool.true) {hash : Hash}
    (encoded : encodeState state = some xs)
    (native : Accepted moveEntry circuit impact ctx hash xs streams prior
      returned last) : Called moveEntry ctx state streams prior returned last :=
  to_called ok encoded native

theorem iff_source (ok : checked circuit impact = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState state = some xs) :
    Accepted moveEntry circuit impact ctx hash xs streams prior returned last ↔
      Called moveEntry ctx state streams prior returned last :=
  ConfidentialTokenNative.iff_source ok modulus law hash encoded

end OpenZeppelinPort.ConfidentialTokenMove.Native
