import Noctium.Frontend

open scoped Noctium

noctium_circuit shieldedMintTotalsInputs where
  public domain : Bytes32
  public otherDomain : Bytes32
  public first : UInt 64
  public second : UInt 64
  public other : UInt 64
  public enableFirst : Bool
  public enableOther : Bool
end

noctium_contract ShieldedMintTotals where
  entry accumulate uses shieldedMintTotalsInputs where
    when enableFirst mintShielded(domain, first)
    mintShielded(domain, second)
    when enableOther mintShielded(otherDomain, other)
  end
end
