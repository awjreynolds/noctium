import Noctium.Compiler

open scoped Noctium
open Noctium

noctium_circuit rawClaimCoinInputs where
  private domain : Bytes32
  private amount : UInt 64
  private nonce : Bytes32
  private recipient : Bytes32
end

noctium_contract RawClaimCoins where
  entry mintOut uses rawClaimCoinInputs where
    mintCoinTo(disclose(domain), disclose(amount), disclose(nonce),
      contractOrUser(false, disclose(recipient))) as paid
  end
end
