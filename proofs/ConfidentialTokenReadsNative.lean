import proofs.ConfidentialTokenNativeExact

/-! The emitted circuit and Impact plan of each read accept exactly the source calls and
return the same values. `check` runs on the emitted bytes, so no compiled artifact is
trusted here. -/
namespace OpenZeppelinPort.ConfidentialTokenReads.Native

open Noctium Verification NativeRelation ConfidentialTokenNative
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenBurnFrom.NativeEscrow (start)

def totalSupplyEntry : Entrypoint :=
  OpenZeppelinPort.ConfidentialToken.entrypoints[7]'(by decide)

def isRegisteredEntry : Entrypoint :=
  OpenZeppelinPort.ConfidentialToken.entrypoints[8]'(by decide)

def balanceOfEntry : Entrypoint :=
  OpenZeppelinPort.ConfidentialToken.entrypoints[9]'(by decide)

def pendingOfEntry : Entrypoint :=
  OpenZeppelinPort.ConfidentialToken.entrypoints[10]'(by decide)

def computeAccountIdEntry : Entrypoint :=
  OpenZeppelinPort.ConfidentialToken.entrypoints[11]'(by decide)

def allowanceEntry : Entrypoint :=
  OpenZeppelinPort.ConfidentialToken.entrypoints[13]'(by decide)

variable {ctx : EvalContext} {state : LedgerState} {xs : Ledger}
  {circuit impact : ArtifactBytes.Bytes} {streams : InputStreams} {prior : List Cell}
  {returned : List Scalar} {last : Machine}

/-- Accepted native reads of `call` are its successful source calls, with equal answers. -/
abbrev Exactly (call : Entrypoint) (ctx : EvalContext) (state : LedgerState) (xs : Ledger)
    (circuit impact : ArtifactBytes.Bytes) (hash : Hash) (streams : InputStreams)
    (prior : List Cell) (returned : List Scalar) (last : Machine) : Prop :=
  Accepted call circuit impact ctx hash xs streams prior returned last ↔
    Called call ctx state streams prior returned last

theorem totalSupply (ok : check totalSupplyEntry circuit impact = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState state = some xs) :
    Exactly totalSupplyEntry ctx state xs circuit impact hash streams prior returned last :=
  iff_source ok modulus law hash encoded

theorem isRegistered (ok : check isRegisteredEntry circuit impact = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState state = some xs) :
    Exactly isRegisteredEntry ctx state xs circuit impact hash streams prior returned last :=
  iff_source ok modulus law hash encoded

theorem balanceOf (ok : check balanceOfEntry circuit impact = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState state = some xs) :
    Exactly balanceOfEntry ctx state xs circuit impact hash streams prior returned last :=
  iff_source ok modulus law hash encoded

theorem pendingOf (ok : check pendingOfEntry circuit impact = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState state = some xs) :
    Exactly pendingOfEntry ctx state xs circuit impact hash streams prior returned last :=
  iff_source ok modulus law hash encoded

theorem computeAccountId (ok : check computeAccountIdEntry circuit impact = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState state = some xs) :
    Exactly computeAccountIdEntry ctx state xs circuit impact hash streams prior returned last :=
  iff_source ok modulus law hash encoded

theorem allowance (ok : check allowanceEntry circuit impact = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState state = some xs) :
    Exactly allowanceEntry ctx state xs circuit impact hash streams prior returned last :=
  iff_source ok modulus law hash encoded

end OpenZeppelinPort.ConfidentialTokenReads.Native
