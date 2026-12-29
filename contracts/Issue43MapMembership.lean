import Noctium.Backend.Impact
import Noctium.Backend.Zkir
import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit issue43MapMembership where
  public account : Native
  public proposed : Native
end

noctium_contract Issue43MapMembership where
  map balances : Native => Native
  entry initOnce uses issue43MapMembership where
    insert balances[8] := 99
    member balances[account] as present
    when disclose(eq(present, false)) insert balances[account] := proposed
  end
end
