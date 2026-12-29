import tests.EitherKeyBlind.Contract
import proofs.EitherKeySource

namespace BlindSource

open EitherKeyRules EitherKeySource Noctium.Verification.Entry

derive_stop_source EmergencyStop returning "success"

end BlindSource
