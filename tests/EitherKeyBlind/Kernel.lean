import tests.EitherKeyBlind.Contract
import proofs.EitherKeyKernel
import tests.EitherKeyBlind.Bytes

namespace BlindKernel

open EitherKeyKernel (constantWrite writeWire)
open Noctium.Verification.NativeRelation (Operand one)
open Noctium.EffectCall (check impactRow returnRow unsharedRows)
open OpenZeppelinPort.ConfidentialTokenNative (inputNames)

derive_stop_kernel EmergencyStop against BlindBytes.circuit

end BlindKernel
