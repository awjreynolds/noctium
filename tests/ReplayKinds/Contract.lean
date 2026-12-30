import Noctium
open scoped Noctium

noctium_circuit kindInputs where
  private point : JubjubPoint
  private scalar : JubjubScalar
  private base : Secp256k1Base
  private text : OpaqueString
  private blob : OpaqueBytes
  private empty : Bytes 0
  private only : UIntRange 1
end

noctium_contract Kinds where
  cell stored : Bool
  entry store uses kindInputs arguments [point, scalar, base, text, blob, empty, only] where
    write stored := true
  end
end
