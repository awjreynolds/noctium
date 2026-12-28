import Noctium.IR.LedgerValue

namespace Noctium

inductive EventFieldType where
  | bytes (length : Nat)
  | flag
  | amount

def EventFieldType.width : EventFieldType → Nat
  | .bytes length => length
  | .flag => 1
  | .amount => 16

/-- Standard log layouts for the pinned Ledger 10 event schema. -/
inductive EventKind where
  | shieldedSpend
  | shieldedReceive
  | shieldedMint
  | shieldedBurn
  | unshieldedSpend
  | unshieldedReceive
  | unshieldedMint
  | unshieldedBurn
  | paused
  | unpaused
  | misc
  deriving Repr, BEq

def EventKind.tag : EventKind → Nat
  | .shieldedSpend => 0
  | .shieldedReceive => 1
  | .shieldedMint => 2
  | .shieldedBurn => 3
  | .unshieldedSpend => 4
  | .unshieldedReceive => 5
  | .unshieldedMint => 6
  | .unshieldedBurn => 7
  | .paused => 8
  | .unpaused => 9
  | .misc => 10

private def eventAddressFields : List (String × EventFieldType) :=
  [("isUser", .flag), ("userKey", .bytes 32), ("contractAddress", .bytes 32)]

private def eventTokenFields : List (String × EventFieldType) :=
  [("domainSep", .bytes 32), ("tokenType", .bytes 32), ("amount", .amount)]

def EventKind.fields : EventKind → List (String × EventFieldType)
  | .shieldedSpend => [("nullifier", .bytes 32)]
  | .shieldedReceive =>
    [("commitment", .bytes 32), ("hasCiphertext", .flag), ("ciphertext", .bytes 512),
      ("hasContractAddress", .flag), ("contractAddress", .bytes 32)]
  | .shieldedMint =>
    [("commitment", .bytes 32), ("domainSep", .bytes 32), ("hasAmount", .flag), ("amount", .amount)]
  | .shieldedBurn => [("nullifier", .bytes 32), ("hasAmount", .flag), ("amount", .amount)]
  | .unshieldedSpend | .unshieldedReceive => eventAddressFields ++ eventTokenFields
  | .unshieldedMint => eventTokenFields
  | .unshieldedBurn => eventAddressFields ++ [("tokenType", .bytes 32), ("amount", .amount)]
  | .paused | .unpaused => []
  | .misc => [("name", .bytes 32), ("payload", .bytes 256)]

def EventKind.payloadSize (kind : EventKind) : Nat :=
  kind.fields.foldl (fun size field => size + field.2.width) 0

structure CallerBindings where
  present : String
  isContract : String
  contractAddress : String
  userAddress : String
  deriving Repr

def CallerBindings.types (names : CallerBindings) : List (String × Ty) :=
  [(names.present, .bool), (names.isContract, .bool),
    (names.contractAddress, .bytes 32), (names.userAddress, .bytes 32)]

/-- Query the starting ledger balance of either native token namespace. -/
inductive BalanceQuery where
  | exact
  | compare (less : Bool) (limit : Expr (.uint balanceMaximum))
  deriving Repr

def BalanceQuery.resultType : BalanceQuery → Ty
  | .exact => .uint balanceMaximum
  | .compare .. => .bool

inductive ShieldedClaimKind where
  | nullifier | receive | spend
  deriving Repr, BEq, DecidableEq, Inhabited

def ShieldedClaimKind.name : ShieldedClaimKind → String
  | .nullifier => "nullifier"
  | .receive => "receive"
  | .spend => "spend"

def ShieldedClaimKind.slot : ShieldedClaimKind → Nat
  | .nullifier => 0
  | .receive => 1
  | .spend => 2

inductive ShieldedAction where
  | receive
  | input
  | output (isContract : Expr .bool)
  deriving Repr

def ShieldedAction.kind : ShieldedAction → ShieldedClaimKind
  | .receive => .receive
  | .input => .nullifier
  | .output .. => .spend

def ShieldedAction.name : ShieldedAction → String
  | .receive => "receiveShielded"
  | .input => "spendShieldedInput"
  | .output .. => "outputShielded"

inductive CounterBound where
  | raiseTo
  | lowerTo
  deriving Repr, DecidableEq

def CounterBound.name : CounterBound → String
  | .raiseTo => "counterRaiseTo"
  | .lowerTo => "counterLowerTo"

def CounterBound.select : CounterBound → Nat → Nat → Nat
  | .raiseTo => max
  | .lowerTo => min

/-- State effects are ordered transaction instructions, not circuit nodes.
A read binds a typed name for later guards/writes. Outputs are bound explicitly
by an entrypoint. The backend must bind these values into the accepted transcript. -/
inductive Effect where
  | readCell (state destination : String) (ty : Ty)
  | readMap (state destination : String) (keyTy valueTy : Ty) (key : Expr keyTy)
  | readMember (state destination : String) (keyTy valueTy : Ty) (key : Expr keyTy)
  | readContractAddress (destination : String)
  | require (condition : Expr .bool)
  | writeCell (state : String) (ty : Ty) (value : Expr ty)
  | writeMap (state : String) (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
  | requireAbsent (state : String) (keyTy : Ty) (key : Expr keyTy)
  /-- Direct-IR/direct-contract-DSL claim using the ledger's fixed contract-call
  transcript slot. The commitment is the native transient input/output hash.
  Helper and witness-statement authoring APIs do not expose this effect yet. -/
  | claimContractCall (address entryPointHash : Expr (.bytes 32)) (commitment : Expr .native)
  /-- Claim one raw Zswap digest using the ledger's fixed claim slot. -/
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
  /-- Candidate boundary for the native guaranteed and fallible transcripts. -/
  | checkpoint
  | readCaller (destinations : CallerBindings)
  | readTokenBalance (destination : String) (color : Expr (.bytes 32))
      (isUnshielded : Expr .bool) (query : BalanceQuery)
  /-- Compare the native ledger transcript's block time, in seconds, with a
  public cutoff. `before` selects the strict `<` direction; false selects `>`. -/
  | blockTimeCompare (destination : String) (before : Bool)
      (deadline : Expr (.uint (2 ^ 64 - 1)))
  | emitEvent (kind : EventKind) (payload : Expr (.bytes kind.payloadSize))
  | readPath (state destination : String) (keys : List PathKey) (valueTy : Ty)
  | memberPath (state destination : String) (keys : List PathKey)
  | memberRecordSet (state destination : String) (keys : List PathKey)
      (values : List LedgerFieldExpr)
  | readRecordMap (state destination : String) (valueTy : Ty) (values : List LedgerFieldExpr)
      (parentKeys : List PathKey)
  | readRecordMapComposite (state destination : String) (valueType : Types.CompositeType)
      (values : List LedgerFieldExpr)
      (destinations : List (String × Ty)) (parentKeys : List PathKey)
  | memberRecordMap (state destination : String) (values : List LedgerFieldExpr)
      (parentKeys : List PathKey)
  | writeRecordMap (state : String) (values : List LedgerFieldExpr)
      (valueTy : Ty) (value : Expr valueTy) (parentKeys : List PathKey)
  | writeRecordMapComposite (state : String) (valueType : Types.CompositeType)
      (keyValues : List LedgerFieldExpr)
      (valueValues : List LedgerFieldExpr) (parentKeys : List PathKey)
  | removeRecordMap (state : String) (values : List LedgerFieldExpr)
      (parentKeys : List PathKey)
  | mapIsEmpty (state destination : String) (keys : List PathKey)
  | mapSize (state destination : String) (keys : List PathKey)
  | counterRead (state destination : String) (keys : List PathKey)
  | counterLessThan (state destination : String) (keys : List PathKey)
      (threshold : Expr (.uint (2 ^ 64 - 1)))
  | numberedInsert (state : String) (key : PathKey) (advance : Bool)
  | counterBound (state : String) (keys : List PathKey) (bound : CounterBound)
      (threshold : Expr (.uint (2 ^ 64 - 1)))
  | counterAdjust (state : String) (keys : List PathKey) (subtract : Bool)
      (amount : Expr (.uint (2 ^ 32 - 1)))
  | counterReset (state : String) (keys : List PathKey)
  | insertPath (state : String) (keys : List PathKey) (valueTy : Ty) (value : Expr valueTy)
  | writePath (state : String) (keys : List PathKey) (valueTy : Ty) (value : Expr valueTy)
  | readCompositePath (state destination : String) (keys : List PathKey)
      (type : Types.CompositeType) (destinations : List (String × Ty))
  | writeCompositePath (state : String) (keys : List PathKey)
      (type : Types.CompositeType) (values : List LedgerFieldExpr)
  | listLength (state destination : String) (keys : List PathKey)
  | listHead (state destination : String) (keys : List PathKey)
      (type : Types.CompositeType) (destinations : List (String × Ty))
  | listPushFront (state : String) (keys : List PathKey)
      (type : Types.CompositeType) (values : List LedgerFieldExpr)
  | listPopFront (state : String) (keys : List PathKey)
  | listReset (state : String) (keys : List PathKey)
  | merkleTreeIsFull (state destination : String)
  | merkleTreeCheckRoot (state : String) (expected : Expr .native) (destination : String)
  | merkleTreeInsertHash (state : String) (hash : Expr (.bytes 32))
  | merkleTreeInsertHashIndex (state : String) (hash : Expr (.bytes 32))
      (index : Expr (.uint (2 ^ 64 - 1)))
  | merkleTreeReset (state : String)
  | merkleTreeResetHistory (state : String)
  | merkleTreeIsFullAt (state : String) (keys : List PathKey) (destination : String)
  | merkleTreeCheckRootAt (state : String) (keys : List PathKey)
      (expected : Expr .native) (destination : String)
  | merkleTreeInsertHashAt (state : String) (keys : List PathKey) (hash : Expr (.bytes 32))
  | merkleTreeInsertHashIndexAt (state : String) (keys : List PathKey)
      (hash : Expr (.bytes 32)) (index : Expr (.uint (2 ^ 64 - 1)))
  | merkleTreeResetAt (state : String) (keys : List PathKey) (depth : Nat) (historic : Bool)
      (emptyHistory : Bool := false)
  | merkleTreeResetHistoryAt (state : String) (keys : List PathKey)
  | emptyMapPath (state : String) (keys : List PathKey)
  | setInsert (state : String) (keys : List PathKey)
  | setInsertRecord (state : String) (keys : List PathKey) (values : List LedgerFieldExpr)
  | removeRecordSet (state : String) (keys : List PathKey) (values : List LedgerFieldExpr)
  | removePath (state : String) (keys : List PathKey)
  | shielded (action : ShieldedAction) (nonce color : Expr (.bytes 32))
      (amount : Expr (.uint (2 ^ 128 - 1))) (address : Expr (.bytes 32))
  deriving Repr

def Effect.writeTarget : Effect → Option String
  | .writeCell state _ _ | .writeMap state .. | .writeRecordMap state .. |
    .writeRecordMapComposite state .. |
    .removeRecordMap state .. | .insertPath state .. | .writePath state .. |
    .writeCompositePath state .. | .numberedInsert state .. | .counterBound state .. | .counterAdjust state .. | .counterReset state .. |
    .listPushFront state .. | .listPopFront state .. | .listReset state .. |
    .emptyMapPath state .. | .setInsert state .. | .setInsertRecord state .. |
    .removeRecordSet state .. | .removePath state .. |
    .merkleTreeInsertHash state .. | .merkleTreeInsertHashIndex state .. |
    .merkleTreeReset state | .merkleTreeResetHistory state |
    .merkleTreeInsertHashAt state .. | .merkleTreeInsertHashIndexAt state .. |
    .merkleTreeResetAt state .. | .merkleTreeResetHistoryAt state .. => some state
  | .readCell .. | .readMap .. | .readMember .. | .readPath .. | .memberPath .. |
    .memberRecordSet .. | .readRecordMap .. | .readRecordMapComposite .. |
    .memberRecordMap .. | .readCompositePath .. | .mapIsEmpty .. | .mapSize .. |
    .counterRead .. | .counterLessThan .. | .listLength .. | .listHead .. |
    .merkleTreeIsFull .. | .merkleTreeCheckRoot .. | .merkleTreeIsFullAt .. |
    .merkleTreeCheckRootAt .. | .readContractAddress .. | .readCaller .. |
    .readTokenBalance .. | .blockTimeCompare .. | .require .. | .requireAbsent .. |
    .requireContractCaller .. | .checkpoint | .emitEvent .. | .claimContractCall .. |
    .claimShielded .. | .mintShielded .. | .mintUnshielded .. | .incUnshieldedInputs .. |
    .incUnshieldedOutputs .. | .claimUnshieldedCoinSpend .. | .shielded .. => none

end Noctium
