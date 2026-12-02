import Noctium.Frontend

open scoped Noctium

noctium_witness observe(value : Native) : Native

noctium_witness_circuit discardedWitnessOrder where
  public seed : UInt 8
  let retained : UInt 8 :=
    let first := witness observe(cast(Native, seed)) in
    let second := witness observe(add(cast(Native, seed), 1)) in
    seed
  output result : UInt 8 := disclose(retained)
end

noctium_contract DiscardedWitnessOrder where
  entry ordered uses discardedWitnessOrder where
    return value : UInt 8 := result
  end
end
