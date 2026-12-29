import tests.EitherKey.Literals

namespace EitherKeyControlKernel

open EitherKeyLiterals (control controlStop)
open Noctium.Verification.NativeRelation (Operand one scalar zero)
open Noctium.EffectCall (check impactRow returnRow unsharedRows)
open OpenZeppelinPort.ConfidentialTokenNative (Step inputNames instr row)

theorem checked : check EitherKeyControl.state controlStop control = true := by decide +kernel

def fields (codes : List Nat) (wires : List String := []) : List Operand :=
  codes.map (fun n => .immediate (scalar n)) ++ wires.map .reference

def before : List (List Operand) := [
  fields [0x30], fields [0x50, 1, 1, 0],
  fields [0x0c, 1, 32] ["%input__noctium_bytes_a_0", "%input__noctium_bytes_a_1"],
  fields [0x30], fields [0x50, 1, 1, 1],
  fields [0x0c, 1, 32] ["%input__noctium_bytes_b_0", "%input__noctium_bytes_b_1"],
  fields [0x30], fields [0x50, 1, 1, 2], fields [0x0c, 1, 1] ["%input_already"]]

def again : List (List Operand) :=
  [fields [0x30], fields [0x50, 1, 1, 2], fields [0x0c, 1, 1] ["%input_again"]]

def after (written : String) : List (List Operand) :=
  [fields [0x10, 1, 1, 1, 2], fields [0x11, 1, 1, 1] [written], fields [0x91]]

def always : Operand := .immediate one
def guarded : Operand := .reference "%v5"

def phraseFields : List Operand := [.immediate (scalar 0),
  .immediate (scalar 636449936915013824340599976237034494474330266633071838109793)]

def guardRows : List Step := [
  row (.persistentHash [.bytes32] phraseFields "%v0"), row (.bytesIntoNatives "%v0" "%v1" "%v2"),
  instr (.testEq (.reference "%input__noctium_bytes_a_0") (.reference "%v2") "%v3"),
  instr (.testEq (.reference "%input__noctium_bytes_a_1") (.reference "%v1") "%v4"),
  instr (.select (.reference "%v3") (.reference "%v4") (.immediate zero) "%v5"),
  instr (.select (.immediate one) (.immediate one) (.immediate zero) "%v84")]

def reads : List (Option String × String) :=
  ["%input__noctium_bytes_a_0", "%input__noctium_bytes_a_1", "%input__noctium_bytes_b_0",
    "%input__noctium_bytes_b_1", "%input_already"].map (none, ·) ++ [(some "%v5", "%input_again")]

theorem decoded : (match unsharedRows control with
    | .ok rows => decide (rows.filterMap impactRow =
        before.map (always, ·) ++ (again.map (guarded, ·) ++ (after "%v84").map (always, ·)) ∧
        inputNames .public rows = reads ∧ (∀ row ∈ guardRows, row ∈ rows) ∧
        returnRow rows = [.immediate one])
    | .error _ => false) = true := by decide +kernel

end EitherKeyControlKernel
