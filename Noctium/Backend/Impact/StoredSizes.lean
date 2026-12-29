import Noctium.Backend.Impact.FieldGroups

namespace Noctium.Backend.Impact

def Op.cells : Op → List Aligned
  | .push value _ | .popeq value => [value]
  | .mapIndex _ key => [key]
  | .numberedInsert _ keys key _ => key :: keys
  | .indexPath _ _ keys | .listLength _ keys _ | .mapSize _ keys _ | .mapIsEmpty _ keys _
  | .counterBound _ keys .. | .counterLessThan _ keys .. | .merkleTreeCheckRootAt _ _ _ keys ..
  | .merkleTreeInsertHashAt _ _ _ keys _ | .merkleTreeInsertHashIndexAt _ _ _ keys ..
  | .merkleTreeResetHistoryAt _ _ keys | .listPopFront _ keys | .listReset _ keys | .mapRemove _ keys
  | .merkleTreeIsFullAt _ _ keys _ | .merkleTreeResetAt _ _ _ keys _ | .indexRecordPath _ _ _ keys
  | .listHead _ keys .. | .listPushFront _ keys .. | .mapRemoveRecord _ _ keys _ => keys
  | .dup | .newMap | .pushFields .. | .popeqFields .. | .member | .insert _ | .addImmediate _
  | .subImmediate _ | .checkpoint | .claimContractCall .. | .claimShielded .. | .shielded ..
  | .mintShielded .. | .mintUnshielded .. | .incUnshieldedInputs .. | .incUnshieldedOutputs ..
  | .claimUnshieldedCoinSpend .. | .requireContractCaller _ | .readCaller _ | .readContractAddress _
  | .readTokenBalance .. | .blockTimeCompare .. | .emitEvent .. | .index .. | .merkleTreeCheckRoot ..
  | .merkleTreeInsertHash .. | .merkleTreeInsertHashIndex .. | .historicMerkleTreeCheckRoot ..
  | .historicMerkleTreeInsertHash .. | .historicMerkleTreeInsertHashIndex ..
  | .merkleTreeResetHistory .. | .merkleTreeIsFull .. | .merkleTreeReset .. | .historicMerkleTreeReset .. => []

def Op.records : Op → List (List LedgerFieldExpr)
  | .pushFields _ values _ | .popeqFields _ values | .indexRecordPath _ _ values _
  | .listHead _ _ _ values | .listPushFront _ _ _ values | .mapRemoveRecord _ _ _ values => [values]
  | .push .. | .popeq _ | .mapIndex .. | .numberedInsert .. | .indexPath .. | .listLength ..
  | .mapSize .. | .mapIsEmpty .. | .counterBound .. | .counterLessThan .. | .merkleTreeCheckRootAt ..
  | .merkleTreeInsertHashAt .. | .merkleTreeInsertHashIndexAt .. | .merkleTreeResetHistoryAt ..
  | .listPopFront .. | .listReset .. | .mapRemove .. | .merkleTreeIsFullAt .. | .merkleTreeResetAt ..
  | .dup | .newMap | .member | .insert _ | .addImmediate _
  | .subImmediate _ | .checkpoint | .claimContractCall .. | .claimShielded .. | .shielded ..
  | .mintShielded .. | .mintUnshielded .. | .incUnshieldedInputs .. | .incUnshieldedOutputs ..
  | .claimUnshieldedCoinSpend .. | .requireContractCaller _ | .readCaller _ | .readContractAddress _
  | .readTokenBalance .. | .blockTimeCompare .. | .emitEvent .. | .index .. | .merkleTreeCheckRoot ..
  | .merkleTreeInsertHash .. | .merkleTreeInsertHashIndex .. | .historicMerkleTreeCheckRoot ..
  | .historicMerkleTreeInsertHash .. | .historicMerkleTreeInsertHashIndex ..
  | .merkleTreeResetHistory .. | .merkleTreeIsFull .. | .merkleTreeReset .. | .historicMerkleTreeReset .. => []

private def countLimit : Nat := 2 ^ 32

private def Aligned.sizeFits : Aligned → Bool
  | .bytes length _ => length < countLimit
  | .nativeFields values => values.length < countLimit
  | .sized width _ => width < countLimit
  | .field _ | .foreignKey .. | .bit _ | .bitExpr _ | .bytes32 _ | .compress _ | .compressString _
  | .counter _ => true

private def recordSizeFits (values : List LedgerFieldExpr) : Bool :=
  values.all (fun value => match value with
    | .mk (.bytes length) _ => length < countLimit
    | _ => true) &&
  values.foldl (fun count value => count + ledgerFieldAtomCount value) 0 < countLimit

def Op.sizesFit (operation : Op) : Bool :=
  operation.cells.all Aligned.sizeFits && operation.records.all recordSizeFits

end Noctium.Backend.Impact
