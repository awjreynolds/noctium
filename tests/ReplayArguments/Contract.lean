import Noctium
open scoped Noctium

noctium_circuit noteInputs where
  private secret : Bytes32
  private sender : Bytes32
  private tag : Bytes 3
  private memo : Bytes 64
  private hidden : Bytes 33
  private memo_call_chunk_0 : Bytes 3
  private empty : Bytes 0
  private only : UIntRange 1
  private memo_call_chunk_3 : UInt 8
  private amount : UInt 16
  private urgent : Bool
  private point : Native
  private pair : [UInt 8, Bool]
  output rank : UInt 8 := disclose(tupleAt(pair, 0))
  output mark : Bool := disclose(tupleAt(pair, 1))
end

noctium_contract Notes where
  map memos : Bytes32 => Bytes 64
  cell lastTag : Bytes 3
  cell copies : UInt 8
  cell total : UInt 16
  cell flagged : Bool
  cell place : Native
  cell level : UInt 8
  cell marked : Bool
  entry send uses noteInputs
      arguments [sender, tag, memo, hidden, memo_call_chunk_0, empty, only, memo_call_chunk_3,
        amount, urgent, point, pair] where
    assert eq(persistentHash32(secret), sender), "wrong sender"
    insert memos[disclose(sender)] := disclose(memo)
    write lastTag := disclose(tag)
    write copies := disclose(memo_call_chunk_3)
    write total := disclose(amount)
    write flagged := disclose(urgent)
    write place := disclose(point)
    write level := rank
    write marked := mark
  end
end
