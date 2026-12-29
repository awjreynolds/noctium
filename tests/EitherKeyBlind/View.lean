import tests.EitherKeyBlind.Kernel
import proofs.EitherKeyCircuit
import proofs.EitherKeyRules

namespace BlindView

open EitherKeyView (digest flag writeSlot slots switchCells read_switch)
open EitherKeyKernel (constantWrite writeWire)
open BlindBytes (circuit)
open BlindKernel EitherKeyRules
open Noctium.Verification.NativeRelation (Hash Operand Scalar bit one scalar zero)
open Noctium.EffectCall (Cell Machine Op decode execute execute_run impactRow published
  returnRow run run_append unsharedRows)
open OpenZeppelinPort.ConfidentialTokenNative (Holds Step consumed inputNames)
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness)
open OpenZeppelinPort.ConfidentialTokenMintCreditCompleteness (high low)

derive_stop_view

end BlindView
