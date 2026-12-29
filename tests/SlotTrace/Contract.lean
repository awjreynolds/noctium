import Noctium.Frontend

open scoped Noctium

noctium_circuit delivery where
end

noctium_contract ParcelTally where
  counter parcels

  entry unloadPair uses delivery where
    increment parcels by 2
  end
end
