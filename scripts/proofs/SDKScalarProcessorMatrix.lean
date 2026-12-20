import proofs.SDKScalarRegistration
import proofs.SDKScalarFinality

namespace SDKScalarProcessorMatrix

open Lean Noctium
open Noctium.SDKScalarControl
open Noctium.SDKScalarVerification (Request ledger subject)
open Noctium.SDKScalarFinality (Batch frozen)

private def replies (expected seed : Fin 256) (mask : Nat) : Request :=
  let reply (bit : Nat) (correct : Fin 256) :=
    if mask.testBit bit then correct + 1 else correct
  ⟨expected, seed, reply 0 1, reply 1 1, reply 2 expected,
    reply 3 1, reply 4 expected⟩

private def sourceContext : EvalContext :=
  { modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unexpected poseidon2" }

private def row (plan : Json) (expected seed : Fin 256) (mask : Nat) : Except String String := do
  let r := replies expected seed mask
  let label := s!"expected={expected.val} seed={seed.val} mask={mask}"
  let trace := providerTrace seed
  let waitAt (count : Nat) (site : String) : Outcome :=
    .waiting (trace.take count) [("cache/last", 1)] site
  let wanted :=
    if r.staged != 1 then waitAt 1 "read-after-stage"
    else if r.firstRead != 1 then waitAt 2 "read-cache"
    else if r.secondRead != 1 then waitAt 4 "read-cache"
    else if r.firstLookup != expected || r.secondLookup != expected then .failed trace
    else .completed trace [("cache/last", expected)] expected
  let some outcome := SDKScalarControl.run plan r
    | throw s!"{label}: registered control refused the bound plan"
  unless outcome == wanted do
    throw s!"{label}: expected {repr wanted}, got {repr outcome}"
  let (status, batch) : String × Option Batch := match outcome with
    | .waiting .. => ("waiting", none)
    | .failed .. => ("failed", none)
    | .completed .. => ("completed", some [("cache/last", toString expected.val)])
  unless frozen plan r == batch do
    throw s!"{label}: incorrect frozen batch"
  -- The source evaluator sees all replies at once, so pending reads reject there.
  match subject.entry.run sourceContext r.env (ledger seed) with
  | .ok (outputs, after) =>
    unless batch.isSome && outputs == [("result", .uint 255 expected.val)] &&
        after == ledger expected do
      throw s!"{label}: incorrect source result or ledger"
  | .error message =>
    unless batch.isNone do throw s!"{label}: source rejected a completed request: {message}"
  return String.intercalate "\t" [
    toString expected.val, toString seed.val, toString mask,
    toString r.staged.val, toString r.firstRead.val, toString r.firstLookup.val,
    toString r.secondRead.val, toString r.secondLookup.val,
    status, toString outcome.providerCalls.length]

def matrix : Except String (Array String) := do
  unless SDKScalarRegistration.checked do throw "scalar registration failed"
  let .ok compiled := Witness.compile TypedWitness.scalarProgram "scalar" "TypedWitness.scalarRelation" ""
    | throw "missing compiled scalar program"
  let .ok linked := SDKScalarRegistration.bindClaim compiled
    | throw "missing bound scalar claim"
  let samples : List (Fin 256) := [0, 1, 14, 255]
  let mut rows := #[]
  for expected in samples do
    for seed in samples do
      for mask in [:32] do
        rows := rows.push (← row linked.plan expected seed mask)
  return rows

end SDKScalarProcessorMatrix

def main : IO Unit := do
  for line in ← IO.ofExcept SDKScalarProcessorMatrix.matrix do
    IO.println line
