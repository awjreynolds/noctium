import Noctium.Frontend
import Noctium.Verification.GenericStateAdmissionBridge
import Noctium.Verification.GenericStateAdmissionPrefix
import Noctium.Verification.GenericStateCellAdmission
import Noctium.Verification.GenericStateOps
import Noctium.Verification.GuardedEffectEvaluation
import Noctium.Verification.GuardedPlanActivity

open scoped Noctium
open Noctium
open Noctium.Verification
open Noctium.Verification.NativeRelation
open Noctium.Verification.NativeState

noctium_circuit guardedScalarCellInputs where
  public enabled : Bool
end

noctium_contract GuardedScalarCellAdmission where
  cell current : Native
  cell quantity : UInt 8
  entry update uses guardedScalarCellInputs where
    when enabled write current := 21
  end
  entry updateQuantity uses guardedScalarCellInputs where
    when enabled write quantity := 21
  end
end
