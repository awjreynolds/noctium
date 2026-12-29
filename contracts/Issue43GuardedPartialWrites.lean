import Noctium.Backend.Impact
import Noctium.Backend.Zkir
import Noctium.Frontend
import Noctium.Verification.GuardedStatementConsumption
import Noctium.Verification.GuardedZkirArtifact
import Noctium.Verification.ImpactPlanStatementAgreement

open scoped Noctium
open Noctium

noctium_circuit issue43GuardedPartialWrites where
  private enabled : Bool
  private checkEnabled : Bool
  private left : UInt 8
  private right : UInt 8
  private wide : Native
  private approved : Bool
end

noctium_contract Issue43GuardedPartialWrites where
  cell underflowed : UInt 8
  cell narrowed : UInt 3
  cell asserted : UInt 3
  cell shadowed : UInt 8
  cell valid : Native
  entry update uses issue43GuardedPartialWrites where
    when disclose(enabled) write underflowed := disclose(sub(left, right))
    when disclose(enabled) write narrowed := disclose(cast(UInt 3, wide))
    when disclose(enabled) write asserted := disclose(assert(approved, "approved must hold", uint(7)))
    when disclose(enabled) write shadowed := disclose(let enabled := true in sub(left, right))
    when disclose(enabled) write valid := disclose(add(1, 2))
    when disclose(checkEnabled) assert assert(approved, "approved must hold", true), "approval required"
  end
end
