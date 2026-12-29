import examples.EitherKey.Contract
import proofs.EffectCallExact
import proofs.EitherKeyBytes

namespace EitherKeyKernel

open Noctium.Verification.NativeRelation (Operand Scalar one scalar zero)
open Noctium.EffectCall (check impactRow returnRow unsharedRows)
open OpenZeppelinPort.ConfidentialTokenNative (inputNames)
open Noctium.Zkir (Constraint)

def stop : Noctium.Entrypoint := EitherKey.entrypoints[0]'(by decide)

theorem checked : check EitherKey.state stop EitherKeyBytes.circuit = true := by decide +kernel

def always (codes : List Nat) (wires : List String := []) : Operand × List Operand :=
  (.immediate one, codes.map (fun n => .immediate (scalar n)) ++ wires.map .reference)

def impacts : List (Operand × List Operand) := [
  always [0x30], always [0x50, 1, 1, 0],
  always [0x0c, 1, 32] ["%input__noctium_bytes_a_0", "%input__noctium_bytes_a_1"],
  always [0x30], always [0x50, 1, 1, 1],
  always [0x0c, 1, 32] ["%input__noctium_bytes_b_0", "%input__noctium_bytes_b_1"],
  always [0x30], always [0x50, 1, 1, 2],
  always [0x0c, 1, 1] ["%input_already"],
  always [0x10, 1, 1, 1, 2], always [0x11, 1, 1, 1] ["%v76"], always [0x91]]

def reads : List (Option String × String) :=
  ["%input__noctium_bytes_a_0", "%input__noctium_bytes_a_1", "%input__noctium_bytes_b_0",
    "%input__noctium_bytes_b_1", "%input_already"].map (none, ·)

def constantWrite : Constraint :=
  .select (.immediate one) (.immediate one) (.immediate zero) "%v76"

theorem decoded : (match unsharedRows EitherKeyBytes.circuit with
    | .ok rows => decide (rows.filterMap impactRow = impacts ∧ inputNames .public rows = reads ∧
        constantWrite ∈ rows ∧ returnRow rows = [.immediate one])
    | .error _ => false) = true := by decide +kernel

end EitherKeyKernel
