import LooseQuota
import Quota
import Noctium.Verification.ShippedCertificate

namespace PairCertificates

open Noctium Verification Backend

private def covered (state : List StateDecl) (operation : Entrypoint) : _root_.Bool :=
  match Zkir.lowerEntrypoint state operation .rangeAndAssertions with
  | .ok circuit =>
    ShippedCertificate.check state operation (circuit.pretty ++ "\n").toUTF8.data.toList
  | .error _ => Bool.false

#guard LooseQuota.entrypoints.map (covered LooseQuota.state) == [Bool.true]
#guard Quota.entrypoints.map (covered Quota.state) == [Bool.true]

end PairCertificates
