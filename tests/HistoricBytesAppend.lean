import Noctium.Backend.Zkir
import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit historicBytes4 where
  private leaf : Bytes 4
end

noctium_circuit historicPrehash where
  private leafHash : Bytes32
end

noctium_circuit historicProbe where
  private digest : Native
end

noctium_circuit historicNoInputs where
end

noctium_contract HistoricBytesAppend where
  historicMerkleTree claims : 2 of Bytes 4

  entry appendTyped uses historicBytes4 where
    insertLeaf claims := disclose(leaf)
  end

  entry appendHash uses historicPrehash where
    insertHash claims := disclose(leafHash)
  end

  entry fullness uses historicNoInputs where
    isFull claims as full
    return fullStatus : Bool := full
  end

  entry inspect uses historicProbe where
    checkRoot claims against disclose(digest) as known
    return knownRoot : Bool := known
  end
end

private def typedBytes4Preimage : Except String (List (List Nat)) := do
  let some append := HistoricBytesAppend.entrypoints.find? (·.name == "appendTyped")
    | throw "missing typed append"
  let context : EvalContext := {
    modulus := Field.modulus,
    poseidon2 := fun _ _ _ => .error "unused",
    persistentHash32 := fun preimage =>
      pure (preimage ++ List.replicate (32 - preimage.length) 0)
  }
  let hashes := append.effects.filterMap fun effect => match effect with
    | .merkleTreeInsertHash _ hash => some hash
    | _ => none
  hashes.mapM fun hash => hash.eval context [("leaf", .bytes 4 [1, 2, 3, 4])]

#guard typedBytes4Preimage.toOption == some [
  [109, 100, 110, 58, 108, 104, 1, 2, 3, 4] ++ List.replicate 22 0]

#guard HistoricBytesAppend.entrypoints.length == 4
#guard HistoricBytesAppend.entrypoints.all fun entrypoint =>
  (Backend.Native.expectedEntrypoint HistoricBytesAppend.state entrypoint).isOk &&
    (Backend.Zkir.lowerEntrypoint HistoricBytesAppend.state entrypoint).isOk
