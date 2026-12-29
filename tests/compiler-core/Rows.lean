import Noctium.Frontend

open scoped Noctium
open Noctium Noctium.Types

private def mixedEnv : CompositeEnv := {
  structures := [{id := "Mixed", fields := [
    {name := "prefix", type := .bytes 1},
    {name := "anchor", type := .scalar .native}]}]
}

private def mixedType : CompositeType := .structure "Mixed"
private def fieldType : CompositeType := .tuple [.scalar .native]

noctium_circuit rowForms where
  public lower : UInt 8
  public upper : UInt 8
  private tag : Bytes 1
  private anchor : Native
  assert lower < upper, "empty range"
  output mixed : Bytes 64 := disclose(sha512Fab(mixedEnv, mixedType, [tag, anchor]))
  output single : Bytes32 := disclose(keccak256Fab(mixedEnv, fieldType, [anchor]))
end

noctium_circuit noInputs where
end

noctium_witness chooseInitial(seed : Native) : Native

noctium_witness_circuit initializeWallet where
  public seed : Native
  let selected : Native := witness chooseInitial(seed)
  assert eq(selected, seed), "wrong seed"
  assert eq(selected, seed), "wrong seed again"
  output released : Native := disclose(selected)
end

noctium_contract RowContract where
  sealed cell marker : Native
  cell current : Native
  constructor(seed : Native) where
    let chosen : Native := witness initializeWallet
    initialize marker := chosen
  end
  entry update uses noInputs where
    when false write current := 21
  end
end
