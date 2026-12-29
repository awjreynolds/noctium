import tests.EitherKeyBlind.Contract
import proofs.EitherKeyKernel
import tests.EitherKeyBlind.Bytes

namespace BlindKernel

open EitherKeyKernel (always constantWrite)
open Noctium.Verification.NativeRelation (Operand one)
open Noctium.EffectCall (check impactRow returnRow unsharedRows)
open OpenZeppelinPort.ConfidentialTokenNative (inputNames)

def stop : Noctium.Entrypoint := EmergencyStop.entrypoints[0]'(by decide)

theorem checked : check EmergencyStop.state stop BlindBytes.circuit = true := by decide +kernel

def impacts : List (Operand × List Operand) := [
  always [0x30], always [0x50, 1, 1, 2],
  always [0x0c, 1, 1] ["%input_halted"],
  always [0x30], always [0x50, 1, 1, 0],
  always [0x0c, 1, 32] ["%input__noctium_bytes_first_0", "%input__noctium_bytes_first_1"],
  always [0x30], always [0x50, 1, 1, 1],
  always [0x0c, 1, 32] ["%input__noctium_bytes_second_0", "%input__noctium_bytes_second_1"],
  always [0x10, 1, 1, 1, 2], always [0x11, 1, 1, 1] ["%v76"], always [0x91]]

def reads : List (Option String × String) :=
  ["%input_halted", "%input__noctium_bytes_first_0", "%input__noctium_bytes_first_1",
    "%input__noctium_bytes_second_0", "%input__noctium_bytes_second_1"].map (none, ·)

theorem decoded : (match unsharedRows BlindBytes.circuit with
    | .ok rows => decide (rows.filterMap impactRow = impacts ∧ inputNames .public rows = reads ∧
        constantWrite ∈ rows ∧ returnRow rows = [.immediate one])
    | .error _ => false) = true := by decide +kernel

end BlindKernel
