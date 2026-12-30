import tests.EitherKeyBlind.Kernel
import proofs.EitherKeyCircuit
import proofs.EitherKeyRules

namespace BlindView

open EitherKeyView (digest flag writeSlot slots switchCells read_switch)
open EitherKeyRules
open Noctium.Verification.NativeRelation (Hash Operand Scalar bit one scalar zero)
open Noctium.EffectCall (Cell Machine Op decode execute execute_run impactRow published
  returnRow run run_append unsharedRows)
open OpenZeppelinPort.ConfidentialTokenNative (consumed inputNames)
open Noctium.Zkir (Constraint)
open Noctium.Zkir.Constraint (Holds)
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness)
open OpenZeppelinPort.ConfidentialTokenMintCreditCompleteness (high low)

derive_stop_view EmergencyStop against BlindBytes.circuit from BlindKernel

theorem c : EveryRunOnlyStops BlindBytes.circuit := by
  rintro H hash s run ⟨rows, w, found, holds, _, ran, returned, _⟩
  refine ⟨(fixed found holds ran).2.2, ?_⟩
  rw [returned, (shape found).2.2.2]
  rfl

theorem earlier_form : ViewDependsOnStateAlone BlindBytes.circuit := by
  refine ⟨view, ?_⟩
  rintro H hash s run ⟨rows, w, found, holds, _, ran, _, seen⟩
  exact seen.trans (fixed found holds ran).2.1

theorem d : ViewDependsOnStateForEachHash BlindBytes.circuit := earlier_form_suffices earlier_form

end BlindView
