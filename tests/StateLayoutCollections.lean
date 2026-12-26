import Noctium.Frontend

/-! The same collections in a flat root and, behind twelve further fields, in a nested root.
The Rust test runs each entrypoint of both contracts and compares the fields. -/

open scoped Noctium

noctium_circuit collectionOwner where
  public owner : Bytes32
end

noctium_circuit collectionCoin where
  public owner : Bytes32
  public key : Bytes32
  public offered : OfferedCoin
end

noctium_circuit collectionUpdate where
  public enabled : Bool
  public owner : Bytes32
  public amount : Native
  public count : UInt 16
end

noctium_circuit collectionClear where
  public enabled : Bool
  public owner : Bytes32
end

noctium_contract FlatCollections where
  cell coinSlot : Coin
  tree coinMap : Bytes32 => Coin
  tree deepCoinMap : Bytes32 => Bytes32 => Bytes32 => Bytes32 => Coin
  set coinSet : Coin
  tree deepCoinSet : Bytes32 => Bytes32 => Bytes32 => Bytes32 => Set Coin
  list coinList : Coin
  tree deepCoinList : Bytes32 => Bytes32 => Bytes32 => Bytes32 => List Coin
  merkleTree claims : 4
  historicMerkleTree history : 4
  tree archives : Bytes32 => HistoricMerkleTree 4
  map plain : Bytes32 => Native
  tree nested : Bytes32 => Bytes32 => UInt 64
  list queue : Native
  counter total

  constructor() where
  end

  entry setup uses collectionOwner where
    reset deepCoinMap[owner]
    reset deepCoinMap[owner][owner]
    reset deepCoinMap[owner][owner][owner]
    reset deepCoinSet[owner]
    reset deepCoinSet[owner][owner]
    reset deepCoinSet[owner][owner][owner]
    reset deepCoinSet[owner][owner][owner][owner]
    reset deepCoinList[owner]
    reset deepCoinList[owner][owner]
    reset deepCoinList[owner][owner][owner]
    reset deepCoinList[owner][owner][owner][owner]
    reset archives[owner]
    insert nested[owner] := emptyMap
  end

  entry book uses collectionCoin where
    receiveCoin(offered, anyColor) as coin
    write coinSlot := coin
    insert coinMap[key] := coin
    insert deepCoinMap[owner][owner][owner][key] := coin
    insert coinSet[coin]
    insert deepCoinSet[owner][owner][owner][owner][coin]
    pushFront coinList := coin
    pushFront deepCoinList[owner][owner][owner][owner] := coin
    insertHash archives[owner] := key
  end

  entry update uses collectionUpdate where
    when enabled insertField claims := amount
    when enabled insertField history := amount
    when enabled insert plain[owner] := amount
    if enabled then {
      insert nested[owner][owner] := count
    } else {
    }
    when enabled pushFront queue := amount
    when enabled increment total by count
    isFull claims as full
    size plain as entries
    isEmpty queue as empty
    return fullOut : Bool := full
    return entriesOut : UInt 64 := entries
    return emptyOut : Bool := empty
  end

  entry clear uses collectionClear where
    when enabled remove nested[owner][owner]
    when enabled remove plain[owner]
    when enabled popFront queue
    when enabled reset claims
    when enabled resetHistory history
    when enabled reset coinSlot
    when enabled reset plain
    when enabled reset coinList
    when enabled reset deepCoinList[owner][owner][owner][owner]
    when enabled reset archives[owner]
    when enabled reset total
  end
end

noctium_contract NestedCollections where
  cell pad1 : Native
  cell pad2 : Native
  cell pad3 : Native
  cell pad4 : Native
  cell pad5 : Native
  cell pad6 : Native
  cell pad7 : Native
  cell pad8 : Native
  cell pad9 : Native
  cell pad10 : Native
  cell pad11 : Native
  cell pad12 : Native
  cell coinSlot : Coin
  tree coinMap : Bytes32 => Coin
  tree deepCoinMap : Bytes32 => Bytes32 => Bytes32 => Bytes32 => Coin
  set coinSet : Coin
  tree deepCoinSet : Bytes32 => Bytes32 => Bytes32 => Bytes32 => Set Coin
  list coinList : Coin
  tree deepCoinList : Bytes32 => Bytes32 => Bytes32 => Bytes32 => List Coin
  merkleTree claims : 4
  historicMerkleTree history : 4
  tree archives : Bytes32 => HistoricMerkleTree 4
  map plain : Bytes32 => Native
  tree nested : Bytes32 => Bytes32 => UInt 64
  list queue : Native
  counter total

  constructor() where
  end

  entry setup uses collectionOwner where
    reset deepCoinMap[owner]
    reset deepCoinMap[owner][owner]
    reset deepCoinMap[owner][owner][owner]
    reset deepCoinSet[owner]
    reset deepCoinSet[owner][owner]
    reset deepCoinSet[owner][owner][owner]
    reset deepCoinSet[owner][owner][owner][owner]
    reset deepCoinList[owner]
    reset deepCoinList[owner][owner]
    reset deepCoinList[owner][owner][owner]
    reset deepCoinList[owner][owner][owner][owner]
    reset archives[owner]
    insert nested[owner] := emptyMap
  end

  entry book uses collectionCoin where
    receiveCoin(offered, anyColor) as coin
    write coinSlot := coin
    insert coinMap[key] := coin
    insert deepCoinMap[owner][owner][owner][key] := coin
    insert coinSet[coin]
    insert deepCoinSet[owner][owner][owner][owner][coin]
    pushFront coinList := coin
    pushFront deepCoinList[owner][owner][owner][owner] := coin
    insertHash archives[owner] := key
  end

  entry update uses collectionUpdate where
    when enabled insertField claims := amount
    when enabled insertField history := amount
    when enabled insert plain[owner] := amount
    if enabled then {
      insert nested[owner][owner] := count
    } else {
    }
    when enabled pushFront queue := amount
    when enabled increment total by count
    isFull claims as full
    size plain as entries
    isEmpty queue as empty
    return fullOut : Bool := full
    return entriesOut : UInt 64 := entries
    return emptyOut : Bool := empty
  end

  entry clear uses collectionClear where
    when enabled remove nested[owner][owner]
    when enabled remove plain[owner]
    when enabled popFront queue
    when enabled reset claims
    when enabled resetHistory history
    when enabled reset coinSlot
    when enabled reset plain
    when enabled reset coinList
    when enabled reset deepCoinList[owner][owner][owner][owner]
    when enabled reset archives[owner]
    when enabled reset total
  end
end
