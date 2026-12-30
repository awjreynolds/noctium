import examples.EitherKey.Contract
import proofs.SlotTrace
import proofs.EitherKeyBytes

namespace EitherKeyKernel

open Noctium.Verification.NativeRelation (Operand Scalar one scalar zero)
open Noctium.EffectCall (check impactRow returnRow unsharedRows)
open OpenZeppelinPort.ConfidentialTokenNative (inputNames)
open Noctium.Zkir (Constraint)

def writeWire := "%v76"

def constantWrite : Constraint :=
  .select (.immediate one) (.immediate one) (.immediate zero) writeWire

def stop : Noctium.Entrypoint := EitherKey.entrypoints[0]'(by decide)

def plan := (SlotTrace.cellReads EitherKey.state stop).toOption.getD []

theorem every_read_planned : SlotTrace.cellReads EitherKey.state stop = .ok plan := by
  require_cell_reads

theorem checked : check EitherKey.state stop EitherKeyBytes.circuit = true := by decide +kernel

def impacts := SlotTrace.readImpacts plan ++ SlotTrace.writeImpacts 2 1 [writeWire]

def reads := SlotTrace.publicReadNames plan

theorem decoded : (match unsharedRows EitherKeyBytes.circuit with
    | .ok rows => decide (rows.filterMap impactRow = impacts ∧ inputNames .public rows = reads ∧
        constantWrite ∈ rows ∧ returnRow rows = [.immediate one])
    | .error _ => false) = true := by decide +kernel

end EitherKeyKernel
