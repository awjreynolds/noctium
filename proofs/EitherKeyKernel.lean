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

set_option hygiene false in
macro "derive_stop_kernel " contract:ident " against " bytes:ident : command => do
  let declarations : Array Lean.Syntax := #[
    (← `(command|
      def stop : Noctium.Entrypoint := ($contract).entrypoints[0]'(by decide))).raw,
    (← `(command|
      def plan := (SlotTrace.cellReads ($contract).state stop).toOption.getD [])).raw,
    (← `(command|
      theorem every_read_planned : SlotTrace.cellReads ($contract).state stop = .ok plan := by
        require_cell_reads)).raw,
    (← `(command|
      check_emitted checked for $contract stop against $bytes)).raw,
    (← `(command|
      def impacts := SlotTrace.readImpacts plan ++ SlotTrace.writeImpacts 2 1 [writeWire])).raw,
    (← `(command|
      def reads := SlotTrace.publicReadNames plan)).raw,
    (← `(command|
      theorem decoded : (match unsharedRows $bytes with
          | .ok rows => decide (rows.filterMap impactRow = impacts ∧
              inputNames .public rows = reads ∧ constantWrite ∈ rows ∧
              returnRow rows = [.immediate one])
          | .error _ => false) = true := by decide +kernel)).raw]
  return ⟨Lean.mkNullNode declarations⟩

derive_stop_kernel EitherKey against EitherKeyBytes.circuit

end EitherKeyKernel
