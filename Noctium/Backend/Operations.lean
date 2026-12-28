import Noctium.IR.Effect
import Noctium.IR.HashLayout

namespace Noctium.Backend.Impact

/-- Symbols in the ledger public-input sequence are source expressions, not
free transcript values. Each symbol must be computed or publicly read by ZKIR. -/
abbrev Scalar := Expr .native

inductive Aligned where
  | field (value : Scalar)
  | foreignKey (kind : Foreign.Kind) (value : Expr (.foreign kind))
  | bit (value : Bool)
  | bitExpr (value : Expr .bool)
  | bytes32 (value : Expr (.bytes 32))
  | bytes (length : Nat) (value : Expr (.bytes length))
  | compress (value : Expr .opaqueBytes)
  | compressString (value : Expr .opaqueString)
  | nativeFields (values : List Scalar)
  | counter (value : Expr (.uint (2 ^ 64 - 1)))
  | sized (width : Nat) (value : Scalar)
  deriving Repr

/-- The stored form of a scalar. Bool and UInt take their byte width, other
types take the Field form. -/
def storedAligned (ty : Ty) (value : Scalar) : Aligned :=
  match ty.storedWidth with
  | some width => .sized width value
  | none => .field value

/-- The key of a root entry. The ledger, Compact and this compiler write it as one byte. -/
abbrev slotKey (slot : Nat) : Aligned := .sized 1 (.native slot)

inductive Op where
  | dup
  | index (slot : Nat) (pushPath : Bool := false)
  | mapIndex (slot : Nat) (key : Aligned)
  | indexRecordPath (slot : Nat) (schema : Lean.Json) (values : List LedgerFieldExpr)
      (keys : List Aligned)
  | indexPath (slot : Nat) (pushPath : Bool) (keys : List Aligned)
  | push (value : Aligned) (storage : Bool := false)
  | newMap
  | popeq (value : Aligned)
  | pushFields (schema : Lean.Json) (values : List LedgerFieldExpr) (storage : Bool := false)
  | popeqFields (schema : Lean.Json) (values : List LedgerFieldExpr)
  | member
  | insert (levels : Nat)
  | addImmediate (amount : Expr (.uint (2 ^ 32 - 1)))
  | subImmediate (amount : Expr (.uint (2 ^ 32 - 1)))
  | listLength (slot : Nat) (keys : List Aligned) (value : Expr (.uint (2 ^ 64 - 1)))
  | mapSize (slot : Nat) (keys : List Aligned) (value : Expr (.uint (2 ^ 64 - 1)))
  | mapIsEmpty (slot : Nat) (keys : List Aligned) (destination : String)
  | numberedInsert (slot : Nat) (keys : List Aligned) (key : Aligned) (advance : Bool)
  | counterBound (slot : Nat) (keys : List Aligned) (bound : CounterBound)
      (threshold : Expr (.uint (2 ^ 64 - 1)))
  | counterLessThan (slot : Nat) (keys : List Aligned)
      (threshold : Expr (.uint (2 ^ 64 - 1))) (destination : String)
  | merkleTreeIsFull (slot depth : Nat) (destination : String)
  | merkleTreeCheckRoot (slot depth : Nat) (expected : Expr .native) (destination : String)
  | merkleTreeInsertHash (slot depth : Nat) (hash : Expr (.bytes 32))
  | merkleTreeInsertHashIndex (slot depth : Nat) (hash : Expr (.bytes 32))
      (index : Expr (.uint (2 ^ 64 - 1)))
  | merkleTreeReset (slot depth : Nat)
  | historicMerkleTreeCheckRoot (slot depth : Nat) (expected : Expr .native)
      (destination : String)
  | historicMerkleTreeInsertHash (slot depth : Nat) (hash : Expr (.bytes 32))
  | historicMerkleTreeInsertHashIndex (slot depth : Nat) (hash : Expr (.bytes 32))
      (index : Expr (.uint (2 ^ 64 - 1)))
  | historicMerkleTreeReset (slot depth : Nat)
  | merkleTreeResetHistory (slot depth : Nat)
  | merkleTreeIsFullAt (slot depth : Nat) (keys : List Aligned) (destination : String)
  | merkleTreeCheckRootAt (slot depth : Nat) (historic : Bool) (keys : List Aligned)
      (expected : Expr .native) (destination : String)
  | merkleTreeInsertHashAt (slot depth : Nat) (historic : Bool) (keys : List Aligned)
      (hash : Expr (.bytes 32))
  | merkleTreeInsertHashIndexAt (slot depth : Nat) (historic : Bool) (keys : List Aligned)
      (hash : Expr (.bytes 32)) (index : Expr (.uint (2 ^ 64 - 1)))
  | merkleTreeResetAt (slot depth : Nat) (historic : Bool) (keys : List Aligned)
      (emptyHistory : Bool := false)
  | merkleTreeResetHistoryAt (slot depth : Nat) (keys : List Aligned)
  | listHead (slot : Nat) (keys : List Aligned) (schema : Lean.Json) (values : List LedgerFieldExpr)
  | listPushFront (slot : Nat) (keys : List Aligned) (schema : Lean.Json) (values : List LedgerFieldExpr)
  | listPopFront (slot : Nat) (keys : List Aligned)
  | listReset (slot : Nat) (keys : List Aligned)
  | mapRemove (slot : Nat) (keys : List Aligned)
  | mapRemoveRecord (slot : Nat) (schema : Lean.Json) (keys : List Aligned)
      (values : List LedgerFieldExpr)
  | claimContractCall (address entryPointHash : Expr (.bytes 32)) (commitment : Scalar)
  | claimShielded (kind : ShieldedClaimKind) (digest : Expr (.bytes 32))
  | mintShielded (domain : Expr (.bytes 32)) (amount : Expr (.uint (2 ^ 64 - 1)))
  | mintUnshielded (domain : Expr (.bytes 32)) (amount : Expr (.uint (2 ^ 64 - 1)))
  | incUnshieldedInputs (color : Expr (.bytes 32)) (amount : Expr (.uint balanceMaximum))
      (isUnshielded : Expr .bool)
  | incUnshieldedOutputs (color : Expr (.bytes 32)) (amount : Expr (.uint balanceMaximum))
      (isUnshielded : Expr .bool)
  | claimUnshieldedCoinSpend (color : Expr (.bytes 32)) (amount : Expr (.uint balanceMaximum))
      (isUnshielded isContract : Expr .bool) (recipient : Expr (.bytes 32))
  | requireContractCaller (address : Expr (.bytes 32))
  | checkpoint
  | readCaller (destinations : CallerBindings)
  | readContractAddress (destination : String)
  | readTokenBalance (destination : String) (color : Expr (.bytes 32))
      (isUnshielded : Expr .bool) (query : BalanceQuery)
  | blockTimeCompare (destination : String) (before : Bool)
      (deadline : Expr (.uint (2 ^ 64 - 1)))
  | emitEvent (kind : EventKind) (payload : Expr (.bytes kind.payloadSize))
  | shielded (action : ShieldedAction) (nonce color : Expr (.bytes 32))
      (amount : Expr (.uint (2 ^ 128 - 1))) (address : Expr (.bytes 32))

end Noctium.Backend.Impact
