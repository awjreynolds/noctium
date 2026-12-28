import Noctium.Backend.Impact
import Noctium.Verification.LedgerInstructionOperations

namespace Noctium.Verification.LedgerInstructionPlacement

open EvaluatedBounds LedgerInstructionCells LedgerInstructionLayouts LedgerInstructionOperations
open Backend Backend.Impact

def slots : Op → List Nat
  | .dup | .push .. | .newMap | .popeq _ | .pushFields .. | .popeqFields .. | .member | .insert _
  | .addImmediate _ | .subImmediate _ | .checkpoint | .claimContractCall .. | .claimShielded ..
  | .shielded .. | .mintShielded .. | .mintUnshielded .. | .incUnshieldedInputs ..
  | .incUnshieldedOutputs .. | .claimUnshieldedCoinSpend .. | .requireContractCaller _
  | .readCaller _ | .readContractAddress _ | .readTokenBalance .. | .blockTimeCompare ..
  | .emitEvent .. => []
  | .index slot _ | .merkleTreeCheckRoot slot .. | .merkleTreeInsertHash slot ..
  | .merkleTreeInsertHashIndex slot .. | .historicMerkleTreeCheckRoot slot ..
  | .historicMerkleTreeInsertHash slot .. | .historicMerkleTreeInsertHashIndex slot ..
  | .merkleTreeResetHistory slot _ | .merkleTreeIsFull slot .. | .merkleTreeReset slot _
  | .historicMerkleTreeReset slot _ | .mapIndex slot _ | .indexPath slot .. | .listLength slot ..
  | .mapSize slot .. | .mapIsEmpty slot .. | .counterBound slot .. | .counterLessThan slot ..
  | .merkleTreeCheckRootAt slot .. | .merkleTreeInsertHashAt slot ..
  | .merkleTreeInsertHashIndexAt slot .. | .merkleTreeResetHistoryAt slot .. | .listPopFront slot _
  | .listReset slot _ | .mapRemove slot _ | .merkleTreeIsFullAt slot .. | .merkleTreeResetAt slot ..
  | .numberedInsert slot .. | .indexRecordPath slot .. | .listHead slot .. | .listPushFront slot ..
  | .mapRemoveRecord slot .. => [slot]

def heights : Op → List Nat
  | .merkleTreeIsFull _ depth _ | .merkleTreeReset _ depth | .historicMerkleTreeReset _ depth
  | .merkleTreeIsFullAt _ depth .. | .merkleTreeResetAt _ depth .. => [depth]
  | .dup | .push .. | .newMap | .popeq _ | .pushFields .. | .popeqFields .. | .member | .insert _
  | .addImmediate _ | .subImmediate _ | .checkpoint | .claimContractCall .. | .claimShielded ..
  | .shielded .. | .mintShielded .. | .mintUnshielded .. | .incUnshieldedInputs ..
  | .incUnshieldedOutputs .. | .claimUnshieldedCoinSpend .. | .requireContractCaller _
  | .readCaller _ | .readContractAddress _ | .readTokenBalance .. | .blockTimeCompare ..
  | .emitEvent .. | .index .. | .merkleTreeCheckRoot .. | .merkleTreeInsertHash ..
  | .merkleTreeInsertHashIndex .. | .historicMerkleTreeCheckRoot .. | .historicMerkleTreeInsertHash ..
  | .historicMerkleTreeInsertHashIndex .. | .merkleTreeResetHistory .. | .mapIndex .. | .indexPath ..
  | .listLength .. | .mapSize .. | .mapIsEmpty .. | .counterBound .. | .counterLessThan ..
  | .merkleTreeCheckRootAt .. | .merkleTreeInsertHashAt .. | .merkleTreeInsertHashIndexAt ..
  | .merkleTreeResetHistoryAt .. | .listPopFront .. | .listReset .. | .mapRemove ..
  | .numberedInsert .. | .indexRecordPath .. | .listHead .. | .listPushFront .. | .mapRemoveRecord .. => []

def cells : Op → List Aligned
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

def records : Op → List (List LedgerFieldExpr)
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

def Narrow : Aligned → Prop
  | .sized width value => Fitting (.sized width value) ∧
      ∀ number, value = .native number → number < 256 ^ width
  | .field _ | .foreignKey .. | .bit _ | .bitExpr _ | .bytes32 _ | .bytes .. | .compress _
  | .compressString _ | .nativeFields _ | .counter _ => True

theorem slot_literal {slot : Nat} (small : slot < 256) : Narrow (slotKey slot) :=
  ⟨slot_fits small, fun _ same => Expr.native.inj same ▸ small⟩

def Small : Aligned → Prop
  | .bytes length _ => length < 2 ^ 32
  | .nativeFields values => values.length < 2 ^ 32
  | .field _ | .foreignKey .. | .bit _ | .bitExpr _ | .bytes32 _ | .compress _ | .compressString _
  | .counter _ | .sized .. => True

def Positioned (limit : Nat) (op : Op) : Prop :=
  (∀ slot ∈ slots op, slot < limit) ∧ (∀ height ∈ heights op, TreeHeight height) ∧
    ∀ value ∈ cells op, Narrow value

def Bounded (op : Op) : Prop :=
  (∀ value ∈ cells op, Small value) ∧ ∀ values ∈ records op, FittingRecord values

private theorem fitting {value : Aligned} (narrow : Narrow value) (small : Small value) : Fitting value := by
  cases value <;> first | exact narrow.1 | exact small | trivial

theorem placed_of {op : Op} (positioned : Positioned 256 op) (bounded : Bounded op) : Placed op := by
  obtain ⟨slot, height, narrow⟩ := positioned
  obtain ⟨small, record⟩ := bounded
  have fits : ∀ value ∈ cells op, Fitting value := fun value inside =>
    fitting (narrow value inside) (small value inside)
  clear narrow small
  cases op <;> simp_all [Placed, slots, heights, cells, records, FittingKeys, TreeHeight]

end Noctium.Verification.LedgerInstructionPlacement
