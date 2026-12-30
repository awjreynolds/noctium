import tests.EitherKeyBlind.Contract
import proofs.EitherKeyKernel
import tests.EitherKeyBlind.Bytes

namespace BlindKernel

open EitherKeyKernel (constantWrite writeWire)
open Noctium.Verification.NativeRelation (Operand one)
open Noctium.EffectCall (check impactRow returnRow unsharedRows)
open OpenZeppelinPort.ConfidentialTokenNative (inputNames)

def stop : Noctium.Entrypoint := EmergencyStop.entrypoints[0]'(by decide)

def plan := (SlotTrace.cellReads EmergencyStop.state stop).toOption.getD []

theorem every_read_planned : SlotTrace.cellReads EmergencyStop.state stop = .ok plan := by
  require_cell_reads

theorem checked : check EmergencyStop.state stop BlindBytes.circuit = true := by decide +kernel

def impacts := SlotTrace.readImpacts plan ++ SlotTrace.writeImpacts 2 1 [writeWire]

def reads := SlotTrace.publicReadNames plan

theorem decoded : (match unsharedRows BlindBytes.circuit with
    | .ok rows => decide (rows.filterMap impactRow = impacts ∧ inputNames .public rows = reads ∧
        constantWrite ∈ rows ∧ returnRow rows = [.immediate one])
    | .error _ => false) = true := by decide +kernel

end BlindKernel
