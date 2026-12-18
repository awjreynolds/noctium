import proofs.OpaqueByteCellRoundtrip

/-! Independent statement roots for the OpaqueByteWitnessCell audit.
Export only these definitions and their dependencies. The policy observes
the public case, outputs and Cell on success. The host binds the typed reply
to its case. RawBinding supplies the full encoded atom, size bound and FAB
Compress result. These statements exclude provider traffic, error details,
timing, fees, proof metadata and authentication of the ledger. -/
namespace OpaqueByteWitnessPolicy

open Noctium Noctium.Verification
open OpaqueByteWitnessDisclosure (Canonical inputs publish readBytes written observe release allowed)
open OpaqueByteWitnessNative (Files Decoded RawBinding)

/-- The unconditional publish releases every canonical byte and its length.
An invalid reply has no chain observation. -/
def authorized : Prop :=
  ∀ {ctx : EvalContext} {id : Nat}, ctx.modulus = Field.modulus → id ≤ 255 →
    ∀ {state : LedgerState} {old : List Nat},
      state.cells.lookup "bytes" = some (.opaqueBytes old) → Canonical ctx old →
      ∀ (raw : Value),
        observe id (publish.run ctx (inputs id raw) state) = (release raw).map (allowed id)

/-- Initial Cell contents need not match. Equal authorized replies for the same
public case must give the same observation, including paired refusals. -/
def two_run : Prop :=
  ∀ {ctx : EvalContext} {id : Nat}, ctx.modulus = Field.modulus → id ≤ 255 →
    ∀ {left right : LedgerState} {l r : List Nat},
      left.cells.lookup "bytes" = some (.opaqueBytes l) → Canonical ctx l →
      right.cells.lookup "bytes" = some (.opaqueBytes r) → Canonical ctx r →
      ∀ {a b : Value}, release a = release b →
        observe id (publish.run ctx (inputs id a) left) =
          observe id (publish.run ctx (inputs id b) right)

open NativeRelation (Scalar Hash scalar)
open OpaqueByteWitnessNative (Accepted execute fields)

/-- Bind the published value to both checked transcripts, raw operations and
logical readback. The public field alone need not identify a unique atom. -/
def checked_roundtrip : Prop :=
  ∀ {f : Files} {d : Decoded} {x : Scalar} {ctx : EvalContext}
    {bs atom old : List Nat} {reply : Value} {id : Nat},
    OpaqueByteWitnessNative.check f = Bool.true → OpaqueByteWitnessNative.decode f = .ok d →
    ctx.modulus = Field.modulus → id ≤ 255 → RawBinding ctx reply atom bs x →
    ∀ {state : LedgerState},
      state.cells.lookup "bytes" = some (.opaqueBytes old) → Canonical ctx old →
      ∀ (hash : Hash),
        publish.run ctx (inputs id reply) state =
          .ok ([("disclosedBytes", .opaqueBytes bs)], written state bs) ∧
        (written state bs).cells.lookup "bytes" = some (.opaqueBytes bs) ∧
        readBytes.run ctx [] (written state bs) =
          .ok ([("payload", .opaqueBytes bs)], written state bs) ∧
        (Expr.opaqueBytesProjection (.ref "$helper2")).eval ctx (inputs id reply) = .ok x.val ∧
        Accepted hash d (scalar id) x (d.writeOps.map (fields (scalar id) x))
          (d.readOps.map (fields (scalar id) x)) [x] ∧
        execute d.writeOps (scalar id) atom old = some atom ∧
        execute d.readOps (scalar id) atom atom = some atom ∧
        decodeOpaqueBytes atom = some bs

open NativeState (Slot)
open OpaqueByteCellPreservation (Projection TargetUnbound Represents nativeWriteOperations
  nativeReadOperations sourceWriteState)
open OpaqueByteCellRoundtrip (AtomRepresents)

/-- For an ordinary unpaged slot, the source write, native write and encoded
atom agree. Reading leaves the updated state intact and appends its projection. -/
def write_read_roundtrip : Prop :=
  ∀ {f : Files} {d : Decoded},
    OpaqueByteWitnessNative.check f = Bool.true → OpaqueByteWitnessNative.decode f = .ok d →
    ∀ (ctx : EvalContext), ctx.modulus = Field.modulus →
    ∀ (id : Nat), id ≤ 255 →
    ∀ (name : String) (slot : Nat) (source : LedgerState) (nativeSlots : List Slot)
      (oldBytes newBytes oldAtom newAtom : List Nat)
      (oldProjection newProjection : Projection) (reads : List NativeState.Cell),
      AtomRepresents ctx name slot source nativeSlots oldBytes oldProjection oldAtom →
      RawBinding ctx (.opaqueBytes newBytes) newAtom newBytes newProjection →
      TargetUnbound ctx name → slot < Field.modulus →
      let env := ("disclosedBytes", Value.opaqueBytes newBytes) :: inputs id (.opaqueBytes newBytes)
      let updated := sourceWriteState source name newBytes
      let slots := nativeSlots.set slot (.cell (NativeState.field newProjection))
      runEffectsWithEnv ctx [.writeCell name .opaqueBytes (.ref "disclosedBytes")] env source =
        .ok (env, updated) ∧
      NativeState.run (nativeWriteOperations slot newProjection)
          ⟨[.vector nativeSlots], reads⟩ = some ⟨[.vector slots], reads⟩ ∧
      AtomRepresents ctx name slot updated slots newBytes newProjection newAtom ∧
      OpaqueByteWitnessNative.execute d.writeOps (NativeRelation.scalar id) newAtom oldAtom =
        some newAtom ∧
      OpaqueByteWitnessNative.execute d.readOps (NativeRelation.scalar id) newAtom newAtom =
        some newAtom ∧
      decodeOpaqueBytes newAtom = some newBytes ∧
      runEffectsWithEnv ctx [.readCell name "stored" .opaqueBytes] env updated =
        .ok (("stored", .opaqueBytes newBytes) :: env, updated) ∧
      NativeState.run (nativeReadOperations slot newProjection) ⟨[.vector slots], reads⟩ =
        some ⟨[.vector slots], reads ++ [NativeState.field newProjection]⟩ ∧
      Represents ctx name slot updated slots newBytes newProjection ∧
      (Expr.opaqueBytesProjection (.ref "$helper2")).eval ctx
        (inputs id (.opaqueBytes newBytes)) = .ok newProjection.val

end OpaqueByteWitnessPolicy
