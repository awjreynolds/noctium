import Noctium.Frontend
import Noctium.EntryPointHash

open scoped Noctium
open Noctium

noctium_function bidHash(amount : UInt 64, bidder : Bytes32) : Bytes32 where
  return persistentHash(tuple(amount, bidder))
end

noctium_function addOne(value : Native) : Native where
  return add(value, 1)
end

noctium_function quoteBid(amount : UInt 64, extra : Native, enabled : Bool) : Native with addOne where
  assert enabled, "disabled"
  return mul(addOne(extra), cast(Native, amount))
end

noctium_function difference(left : UInt 8, right : UInt 8) : UInt 8 where
  return left - right
end

noctium_function low(value : Native) : UInt 8 where
  return cast(UInt 8, value)
end

noctium_function smaller(x : UInt 8, y : UInt 8) : Bool where
  return x < y
end

noctium_function matching(a : Bytes32, b : Bytes32) : Bool where
  return a == b
end

noctium_function checkedId(value : Native) : Native where
  for i in 0 ..< 2 do
    assert value != i, "reserved id"
  end
  return value
end

noctium_function tag() : Bytes 4 where
  return bytes(4, "bid")
end

noctium_witness_circuit hashBid with bidHash where
  public amount : UInt 64
  public bidder : Bytes32
  output digest : Bytes32 := bidHash(amount, bidder)
end

noctium_witness_circuit price with quoteBid where
  public amount : UInt 64
  public extra : Native
  public enabled : Bool
  output total : Native := quoteBid(amount, extra, enabled)
end

noctium_contract Auction where
  entry commitBid uses hashBid where
    return commitment : Bytes32 := digest
  end
  entry calculate uses price where
    return value : Native := total
  end
end

private def context : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unexpected Poseidon call"
  persistentHash32 := fun bytes =>
    .ok ((EntryPointHash.sha256Bytes ⟨(bytes.map UInt8.ofNat).toArray⟩).map UInt8.toNat)
}

def main : IO Unit := do
  let mut seed := 743
  for i in List.range 68 do
    seed := (seed * 6364136223846793005 + 1442695040888963407) % (2^64)
    let amount := ([0, 1, 2^64-1, 2^64-1][i]?).getD seed
    let extra := ([0, Field.modulus-1, Field.modulus-2, 0][i]?).getD (seed^4 % Field.modulus)
    let bidder := (List.range 32).map fun j => (seed / 2^(j % 8 * 8) + j) % 256
    let args := [("amount", Value.uint (2^64-1) amount)]
    let .ok [(_, .bytes _ digest)] := hashBid.run context (args ++ [("bidder", .bytes 32 bidder)])
      | throw <| IO.userError "bidHash evaluation failed"
    let .ok [(_, .native total)] := price.run context (args ++ [("extra", .native extra), ("enabled", .bool Bool.true)])
      | throw <| IO.userError "quoteBid evaluation failed"
    IO.println (Lean.toJson [Lean.toJson (toString amount), Lean.toJson bidder,
      Lean.toJson (toString extra), Lean.toJson digest, Lean.toJson (toString total)]).compress
