import Noctium.Frontend

open scoped Noctium

noctium_circuit composedReceiveInputs where
  public firstColor : Bytes32
  public secondColor : Bytes32
  public firstAmount : UInt 128
  public secondAmount : UInt 128
  public secondEnabled : Bool
end

noctium_contract ComposedReceiveUnshielded where
  entry receive uses composedReceiveInputs where
    receiveUnshielded(firstColor, firstAmount)
    when secondEnabled receiveUnshielded(secondColor, secondAmount)
  end
end
