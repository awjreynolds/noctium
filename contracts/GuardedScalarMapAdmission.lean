import Noctium.Frontend
import Noctium.Verification.GenericStateMapAdmission

open scoped Noctium
open Noctium
open Noctium.Verification
open Noctium.Verification.NativeRelation
open Noctium.Verification.NativeState

noctium_circuit guardedScalarMapInputs where
  private account : Native
  private amount : UInt 8
  public enabled : Bool
end

noctium_contract GuardedScalarMapAdmission where
  map balances : Native => UInt 8

  entry guardedRoundTrip uses guardedScalarMapInputs where
    when enabled insert balances[disclose(account)] := disclose(amount)
    when enabled read balances[disclose(account)] as saved
    return result : UInt 8 := saved
  end
end

noctium_circuit bytes32ScalarMapInputs where
  private key : Bytes32
end

noctium_contract Bytes32ScalarMapAdmission where
  map digests : Bytes32 => Bool

  entry readDigest uses bytes32ScalarMapInputs where
    read digests[disclose(key)] as found
    return result : Bool := found
  end
end
