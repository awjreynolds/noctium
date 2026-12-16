import Noctium.Frontend

open scoped Noctium

noctium_circuit rawPoseidonAuthored where
  public a : Native
  public b : Native
  public c : Native
  output lane0 : Native := poseidonPermutationV1(0, a, b, c)
  output lane1 : Native := poseidonPermutationV1(1, a, b, c)
  output lane2 : Native := poseidonPermutationV1(2, a, b, c)
end

noctium_contract RawPoseidonContract where
  cell lastLane : Native
  entry apply uses rawPoseidonAuthored where
    write lastLane := lane0
  end
end
