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

end BlindView
