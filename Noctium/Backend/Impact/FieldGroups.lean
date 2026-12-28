import Noctium.Backend.Operations
import Noctium.Field
import Noctium.Wire

namespace Noctium.Backend.Impact

def alignedByteChunkCount (length : Nat) : Nat := (length + 30) / 31

def alignedByteChunkWidth (length chunkIndex : Nat) : Nat :=
  min 31 (length - chunkIndex * 31)

private def foreignNativeFields : (kind : Foreign.Kind) → Expr (.foreign kind) → List Scalar
  | kind, value => (List.range kind.encodedFieldCount).map fun index =>
      .foreignEncodedField value index

/-- The alignment tag of an atom: its byte width, or the Field tag. -/
private def alignmentTag : Option Nat → Scalar
  | some width => .native width
  | none => .native (Field.modulus - 2)

private def nativeFieldSequence (values : List Scalar) : List Scalar :=
  [.native values.length] ++ List.replicate values.length (.native (Field.modulus - 2)) ++ values

private def ledgerFieldAtomCount : LedgerFieldExpr → Nat
  | .mk .jubjubPoint _ => 2
  | .mk (.foreign kind) _ => kind.encodedFieldCount
  | _ => 1

private def ledgerFieldTags : LedgerFieldExpr → List Scalar
  | .mk (.bytes 0) value => [.letE "_noctium_empty_bytes" value (.native 0)]
  | .mk (.bytes length) _ => [.native length]
  | .mk .opaqueBytes _ => [.native (Field.modulus - 1)]
  | .mk .opaqueString _ => [.native (Field.modulus - 1)]
  | .mk .jubjubPoint _ => List.replicate 2 (.native (Field.modulus - 2))
  | .mk (.foreign kind) _ => kind.fieldWidths.map alignmentTag
  | .mk ty _ => [alignmentTag ty.storedWidth]

def ledgerFieldPayloads : LedgerFieldExpr → List Scalar
  | .mk .native value => [value]
  | .mk .bool value => [.select value (.native 1) (.native 0)]
  | .mk (.uint _) value => [.cast .native value]
  | .mk (.bytes length) value =>
      (List.range (alignedByteChunkCount length)).map (.bytesField value)
  | .mk .opaqueBytes value => [.opaqueBytesProjection value]
  | .mk .opaqueString value => [.opaqueStringProjection value]
  | .mk .jubjubScalar value => [.jubjubScalarToNative value]
  | .mk .jubjubPoint value => [.jubjubCoordinate value 0, .jubjubCoordinate value 1]
  | .mk (.foreign kind) value => foreignNativeFields kind value

/-- The fields of a stored record. Every operation that encodes a record uses this layout, so a
read states the same alignment as the write. -/
private def ledgerFieldSequence (values : List LedgerFieldExpr) : List Scalar :=
  if values.all (fun value => value.ty == .native) then
    nativeFieldSequence (values.flatMap ledgerFieldPayloads)
  else
    [.native (values.foldl (fun count value => count + ledgerFieldAtomCount value) 0)] ++
      values.flatMap ledgerFieldTags ++ values.flatMap ledgerFieldPayloads

private def claimContractCallFieldGroups
    (address entryPointHash : Expr (.bytes 32)) (commitment : Scalar) : List (List Scalar) :=
  [ [.native 0x40]
  , [.native 0x80, .native 1, .native 1, .native 3]
  , [.native 0x30]
  , [.native 0x04]
  , [.native 0x10, .native 1, .native 3, .native 32, .native 32,
      .native (Field.modulus - 2),
      .bytesField address 0, .bytesField address 1,
      .bytesField entryPointHash 0, .bytesField entryPointHash 1,
      commitment]
  , [.native 0x17, .native 160]
  , [.native 0x10, .native 0]
  , [.native 0xa2]
  , [.native 0x40]
  ]

private def accumulateTokenFields (slot : Nat) (key encodedAmount : List Scalar) :
    List (List Scalar) :=
  [[.native 0x40], [.native 0x80, .native 1, .native 1, .native slot],
    [.native 0x10, .native 1] ++ key, [.native 0x31], [.native 0x31], [.native 0x18],
    encodedAmount, [.native 0x40], [.native 0x08], [.native 0x12, .native 4],
    [.native 0x32], [.native 0x32], [.native 0x60, .native (Field.modulus - 1)],
    [.native 0x14], [.native 0xa2], [.native 0x40]]

/-- Field-representation vectors match the ledger 10 onchain-vm/src/ops.rs and
transient-crypto/src/fab.rs. Map-key alignment follows the declared key type. -/
def Aligned.fields : Aligned → List Scalar
  | .field value => [.native 1, .native (Field.modulus - 2), value]
  | .foreignKey kind value => [.native kind.encodedFieldCount] ++
      kind.fieldWidths.map alignmentTag ++ foreignNativeFields kind value
  | .bit value => [.native 1, .native 1, .native (if value then 1 else 0)]
  | .bitExpr value => [.native 1, .native 1,
      .select value (.native 1) (.native 0)]
  | .bytes32 value => [.native 1, .native 32,
      .bytesField value 0, .bytesField value 1]
  | .bytes 0 value => [.native 1, .letE "_noctium_empty_bytes" value (.native 0)]
  | .bytes length value => [.native 1, .native length] ++
      (List.range (alignedByteChunkCount length)).map (.bytesField value)
  | .compress value => [.native 1, .native (Field.modulus - 1), .opaqueBytesProjection value]
  | .compressString value => [.native 1, .native (Field.modulus - 1), .opaqueStringProjection value]
  | .nativeFields values => nativeFieldSequence values
  | .counter value => [.native 1, .native 8, .cast .native value]
  | .sized width value => [.native 1, .native width, value]

private def mintFieldGroups (slot : Nat) (domain : Expr (.bytes 32))
    (amount : Expr (.uint (2 ^ 64 - 1))) : List (List Scalar) :=
  accumulateTokenFields slot (Aligned.bytes32 domain).fields
    ([.native 0x10, .native 1] ++ (Aligned.counter amount).fields)

/-- Insert a digest into one set of claims. `[null]` indexed with the membership of the digest
gives the inserted value, so the call fails if the set already holds the digest. -/
private def shieldedClaimFieldGroups (effectSlot : Nat) (digest : Expr (.bytes 32)) :
    List (List Scalar) :=
  [[.native 0x40], [.native 0x80, .native 1, .native 1, .native effectSlot],
    [.native 0x10, .native 1, .native 1, .native 32,
      .bytesField digest 0, .bytesField digest 1],
    [.native 0x10, .native 0x13, .native 0], [.native 0x32], [.native 0x32], [.native 0x18],
    [.native 0x60, .native (Field.modulus - 1)], [.native 0xa2], [.native 0x40]]

def operandGroup (family : Fin 16) (operand : Nat) (payload : List Scalar := []) : List Scalar :=
  if fits : operand < 16 then
    let low : Fin 16 := ⟨operand, fits⟩
    .native (16 * family.val + low.val) :: payload
  else []

private def indexPathFields (slot : Nat) (pushPath : Bool) (keys : List Aligned) : List Scalar :=
  operandGroup (if pushPath then 7 else 5) keys.length
    ((slotKey slot).fields ++ keys.flatMap Aligned.fields)

private def pushAlignedFields (value : Aligned) : List Scalar :=
  [.native 0x10, .native 1] ++ value.fields

private def listIndexFields (index : Nat) : List Scalar :=
  [.native 0x50, .native 1, .native 1, .native index]

private def mapIsEmptyFieldGroups (slot : Nat) (keys : List Aligned)
    (destination : String) : List (List Scalar) :=
  [[.native 0x30], indexPathFields slot false keys, [.native 0x04],
    [.native 0x10, .native 1] ++ (Aligned.counter (.uint (2 ^ 64 - 1) 0)).fields,
    [.native 0x02], [.native 0x0d] ++ (Aligned.bitExpr (.ref destination)).fields]

private def numberedInsertGroups (slot : Nat) (keys : List Aligned) (key : Aligned)
    (advance : Bool) : List (List Scalar) :=
  let write : List (List Scalar) := [[.native 0x70, .native 1, .native 1, .native 1], pushAlignedFields key,
    [.native 0x33], listIndexFields 0, [.native 0x91], [.native 0xa1]] ++
    if advance then [[.native 0x70, .native 1, .native 1, .native 0],
      [.native 0x0e, .native 1], [.native 0xa1]] else []
  [indexPathFields slot true keys, [.native 0x30], listIndexFields 1, pushAlignedFields key,
    [.native 0x18], [.native 0x12, .native write.length]] ++ write ++
    [operandGroup 10 (keys.length + 1)]

private def counterBoundFieldGroups (slot : Nat) (keys : List Aligned) (bound : CounterBound)
    (threshold : Expr (.uint (2 ^ 64 - 1))) : List (List Scalar) :=
  let copies : List (List Scalar) := match bound with
    | .raiseTo => [[.native 0x30], [.native 0x32]]
    | .lowerTo => [[.native 0x31], [.native 0x31]]
  [indexPathFields slot true keys, [.native 0x11, .native 1] ++ (Aligned.counter threshold).fields] ++
    copies ++ [[.native 0x01], [.native 0x12, .native 1], [.native 0x40], [.native 0x0b],
      operandGroup 9 (keys.length + 1)]

private def counterLessThanFieldGroups (slot : Nat) (keys : List Aligned)
    (threshold : Expr (.uint (2 ^ 64 - 1))) (destination : String) : List (List Scalar) :=
  [[.native 0x30], indexPathFields slot false keys,
    [.native 0x10, .native 1] ++ (Aligned.counter threshold).fields,
    [.native 0x01], [.native 0x0c] ++ (Aligned.bitExpr (.ref destination)).fields]

private def merkleTreeIndexFields (index : Nat) (pushPath : Bool) : List Scalar :=
  [.native (if pushPath then 0x70 else 0x50), .native 1, .native 1, .native index]

private def merkleTreeIsFullFieldGroups (slot depth : Nat) (destination : String) (keys : List Aligned := []) :
    List (List Scalar) :=
  let capacity : Expr (.uint (2 ^ 64 - 1)) := .uint (2 ^ 64 - 1) (2 ^ depth)
  [[.native 0x30], indexPathFields slot false keys, listIndexFields 1,
    [.native 0x10, .native 1] ++ (Aligned.counter capacity).fields,
    [.native 0x01], [.native 0x08],
    [.native 0x0d] ++ (Aligned.bitExpr (.ref destination)).fields]

private def merkleTreeCheckRootFieldGroups (slot : Nat) (expected : Expr .native)
    (destination : String) (keys : List Aligned := []) : List (List Scalar) :=
  [[.native 0x30], indexPathFields slot false keys, merkleTreeIndexFields 0 false,
    [.native 0x0a], [.native 0x10, .native 1] ++ (Aligned.field expected).fields,
    [.native 0x02], [.native 0x0d] ++ (Aligned.bitExpr (.ref destination)).fields]

private def historicMerkleTreeCheckRootFieldGroups (slot : Nat) (expected : Expr .native)
    (destination : String) (keys : List Aligned := []) : List (List Scalar) :=
  [ [.native 0x30]
  , indexPathFields slot false keys
  , merkleTreeIndexFields 2 false
  , [.native 0x10, .native 1] ++ (Aligned.field expected).fields
  , [.native 0x18]
  , [.native 0x0d] ++ (Aligned.bitExpr (.ref destination)).fields
  ]

-- Insert the current root into the history set, then write the tree state back.

private def recordHistoricRootFieldGroups (keys : List Aligned) : List (List Scalar) :=
  [ merkleTreeIndexFields 2 true
  , [.native 0x32]
  , merkleTreeIndexFields 0 false
  , [.native 0x0a]
  , [.native 0x11, .native 0]
  , [.native 0x91]
  , operandGroup 10 (keys.length + 2)
  ]

private def merkleTreeInsertHashFieldGroups (slot : Nat) (hash : Expr (.bytes 32))
    (historic : Bool := false) (keys : List Aligned := []) : List (List Scalar) :=
  [ indexPathFields slot true keys
  , merkleTreeIndexFields 0 true
  , [.native 0x32]
  , listIndexFields 1
  , [.native 0x11, .native 1] ++ (Aligned.bytes32 hash).fields
  , [.native 0x91]
  , [.native 0xa1]
  , merkleTreeIndexFields 1 true
  , [.native 0x0e, .native 1]
  ] ++ (if historic then [[.native 0xa1]] ++ recordHistoricRootFieldGroups keys
    else [operandGroup 10 (keys.length + 2)])

private def merkleTreeInsertHashIndexFieldGroups (slot : Nat)
    (hash : Expr (.bytes 32)) (index : Expr (.uint (2 ^ 64 - 1)))
    (historic : Bool := false) (keys : List Aligned := []) : List (List Scalar) :=
  [ indexPathFields slot true keys
  , merkleTreeIndexFields 0 true
  , [.native 0x10, .native 1] ++ (Aligned.counter index).fields
  , [.native 0x11, .native 1] ++ (Aligned.bytes32 hash).fields
  , [.native 0x92]
  , merkleTreeIndexFields 1 true
  , [.native 0x10, .native 1] ++ (Aligned.counter index).fields
  , [.native 0x0e, .native 1]
  , [.native 0x31]
  , [.native 0x31]
  , [.native 0x01]
  , [.native 0x12, .native 2]
  , [.native 0x0b]
  , [.native 0x13, .native 2]
  , [.native 0x40]
  , [.native 0x0b]
  , [.native 0x91]
  ] ++ (if historic then recordHistoricRootFieldGroups keys else [operandGroup 10 (keys.length + 1)])

private def blankMerkleTreeFields (depth : Nat) (historic : Bool)
    (emptyHistory : Bool := false) : List Scalar :=
  let stateArrayTag := 3 + (if historic then 3 else 2) * 16
  let blankTreeTag := 4 + depth * 16
  let zeroCount : Expr (.uint (2 ^ 64 - 1)) := .uint (2 ^ 64 - 1) 0
  let history := if historic then
      if emptyHistory then [.native 2]
      else [.native (2 + 16)] ++ (Aligned.field (.native 0)).fields ++ [.native 0]
    else []
  [.native 0x11, .native stateArrayTag, .native blankTreeTag, .native 1] ++
    (Aligned.counter zeroCount).fields ++ history

private def merkleTreeResetFieldGroups (slot depth : Nat) (historic : Bool := false) :
    List (List Scalar) :=
  [ [.native 0x10, .native 1] ++ (slotKey slot).fields
  , blankMerkleTreeFields depth historic
  , [.native 0x91]
  ]

private def merkleTreeResetAtFieldGroups (slot depth : Nat) (historic : Bool)
    (keys : List Aligned) (emptyHistory : Bool := false) : List (List Scalar) :=
  match keys.getLast? with
  | none => []
  | some finalKey =>
    [ indexPathFields slot true (keys.take (keys.length - 1))
    , [.native 0x10, .native 1] ++ finalKey.fields
    , blankMerkleTreeFields depth historic emptyHistory
    , operandGroup 9 (keys.length + 1)
    ]

private def merkleTreeResetHistoryFieldGroups (slot : Nat) (keys : List Aligned := []) :
    List (List Scalar) :=
  [ indexPathFields slot true keys
  , [.native 0x10, .native 1, .native 1, .native 1, .native 2]
  , [.native 0x11, .native 2]
  , [.native 0x32]
  , merkleTreeIndexFields 0 false
  , [.native 0x0a]
  , [.native 0x11, .native 0]
  , operandGroup 10 (keys.length + 3)
  ]

private def requireContractCallerFieldGroups (address : Expr (.bytes 32)) : List (List Scalar) :=
  -- Query context is two stack slots down. Context slot six holds the tagged caller.
  [[.native 0x32], listIndexFields 6,
    [.native 0x0c, .native 3, .native 1, .native 32, .native 32,
      .native 1, .bytesField address 0, .bytesField address 1, .native 0, .native 0]]

private def contractAddressFieldGroups (destination : String) : List (List Scalar) :=
  -- Query context is two stack slots down. Context slot zero holds this contract's address.
  [[.native 0x32], listIndexFields 0,
    [.native 0x0c] ++ (Aligned.bytes32 (.ref destination)).fields]

private def blockTimeFieldGroups (destination : String) (before : Bool)
    (deadline : Expr (.uint (2 ^ 64 - 1))) : List (List Scalar) :=
  let push := [.native 0x10, .native 1] ++ (Aligned.counter deadline).fields
  let comparison := [[.native 0x01], [.native 0x0c] ++ (Aligned.bitExpr (.ref destination)).fields]
  let operands := if before then [[.native 0x32], listIndexFields 2, push]
    else [push, [.native 0x33], listIndexFields 2]
  operands ++ comparison

private def listU8CellPushFields (index : Nat) : List Scalar :=
  [.native 0x10, .native 1, .native 1, .native 1, .native index]

private def callerFieldGroups (names : CallerBindings) : List (List Scalar) :=
  -- Slot 6 holds either Null or an aligned public address. Normalize it to one cell.
  let layout : List Scalar := [.native 4, .native 1, .native 1, .native 32, .native 32]
  let contract : Expr (.bytes 32) := .ref names.contractAddress
  let user : Expr (.bytes 32) := .ref names.userAddress
  let result := [.native 0x0c] ++ layout ++ [
    .select (.ref names.present) (.native 1) (.native 0),
    .select (.ref names.isContract) (.native 1) (.native 0),
    .bytesField contract 0, .bytesField contract 1, .bytesField user 0, .bytesField user 1]
  [[.native 0x32], listIndexFields 6, [.native 0x30], [.native 0x03],
    listU8CellPushFields 1, [.native 0x02], [.native 0x12, .native 4],
    listU8CellPushFields 1, [.native 0x40], [.native 0x16, .native 66], [.native 0x13, .native 2],
    [.native 0x0b], [.native 0x10, .native 1] ++ layout ++ List.replicate 6 (.native 0),
    result]

private def listRecordNodePushFields (values : List LedgerFieldExpr) : List Scalar :=
  [.native 0x11, .native 51, .native 1] ++ ledgerFieldSequence values ++
    [.native 0, .native 0]

private def emptyListPushFields : List Scalar :=
  [.native 0x11, .native 51, .native 0, .native 0,
    .native 1, .native 1, .native 8, .native 0]

private def eventFieldGroups (kind : EventKind)
    (payload : Expr (.bytes kind.payloadSize)) : List (List Scalar) :=
  -- Push a three-cell array containing version (u32), tag (u8) and data.
  let data := if kind.payloadSize == 0 then
      [.native 1, .letE "_noctium_empty_event" payload (.native 0)]
    else (Aligned.bytes kind.payloadSize payload).fields
  [[.native 0x10, .native 0x33, .native 1, .native 1, .native 4, .native 1,
    .native 1, .native 1, .native 1, .native kind.tag, .native 1] ++ data, [.native 0x09]]

private def tokenChoiceValues (color : Expr (.bytes 32)) (isUnshielded : Expr .bool) :
    List Scalar :=
  [.select isUnshielded (.native 1) (.native 0),
    .select isUnshielded (.bytesField color 0) (.native 0),
    .select isUnshielded (.bytesField color 1) (.native 0),
    .select isUnshielded (.native 0) (.bytesField color 0),
    .select isUnshielded (.native 0) (.bytesField color 1)]

private def balanceAmountFields (value : Expr (.uint balanceMaximum)) : List Scalar :=
  [.native 1, .native 16, .cast .native value]

private def pushBalanceAmount (value : Expr (.uint balanceMaximum)) : List Scalar :=
  [.native 0x10, .native 1] ++ balanceAmountFields value

private def balanceFieldGroupsForToken (destination : String) (token : List Scalar)
    (query : BalanceQuery) : List (List Scalar) :=
  let load depth := [operandGroup 3 depth, listIndexFields 5,
    [.native 0x30], [.native 0x10, .native 1] ++ token,
    [.native 0x18], [.native 0x12, .native 3], [.native 0x0b],
    pushBalanceAmount (.uint balanceMaximum 0), [.native 0x13, .native 1], [.native 0x50] ++ token]
  match query with
  | .exact => load 2 ++ [[.native 0x0c] ++ balanceAmountFields (.ref destination)]
  | .compare less limit =>
    let operands := if less then load 2 ++ [pushBalanceAmount limit]
      else pushBalanceAmount limit :: load 3
    operands ++ [[.native 0x01], [.native 0x0c] ++ (Aligned.bitExpr (.ref destination)).fields]

private def taggedBalanceFieldGroups (destination : String) (color : Expr (.bytes 32))
    (isUnshielded : Expr .bool) (query : BalanceQuery) : List (List Scalar) :=
  let token := [.native 3, .native 1, .native 32, .native 32] ++
    tokenChoiceValues color isUnshielded
  balanceFieldGroupsForToken destination token query

private def pushAmount (value : Expr (.uint balanceMaximum)) : List Scalar :=
  [.native 0x10, .native 1] ++ balanceAmountFields value

private def standaloneSpendClaimFieldGroups (color : Expr (.bytes 32))
    (amount : Expr (.uint balanceMaximum)) (isUnshielded isContract : Expr .bool)
    (recipient : Expr (.bytes 32)) : List (List Scalar) :=
  let lo : Scalar := .bytesField recipient 0
  let hi : Scalar := .bytesField recipient 1
  let address := [.select isContract (.native 1) (.native 0),
    .select isContract lo (.native 0), .select isContract hi (.native 0),
    .select isContract (.native 0) lo, .select isContract (.native 0) hi]
  let tokenValues := tokenChoiceValues color isUnshielded
  let claimKey := [.native 6, .native 1, .native 32, .native 32,
    .native 1, .native 32, .native 32] ++ tokenValues ++ address
  accumulateTokenFields 8 claimKey (pushAmount amount)

private def standaloneOutputFieldGroups (color : Expr (.bytes 32))
    (amount : Expr (.uint balanceMaximum)) (isUnshielded : Expr .bool) : List (List Scalar) :=
  accumulateTokenFields 7
    ([.native 3, .native 1, .native 32, .native 32] ++ tokenChoiceValues color isUnshielded)
    (pushAmount amount)

private def standaloneInputFieldGroups (color : Expr (.bytes 32))
    (amount : Expr (.uint balanceMaximum)) (isUnshielded : Expr .bool) : List (List Scalar) :=
  accumulateTokenFields 6
    ([.native 3, .native 1, .native 32, .native 32] ++ tokenChoiceValues color isUnshielded)
    (pushAmount amount)

/-- Return one transcript field group per native opcode in execution order. -/
def Op.fieldGroups : Op → List (List Scalar)
  | .dup => [[.native 0x30]]
  | .index slot pushPath => [[.native (if pushPath then 0x70 else 0x50)] ++
      (slotKey slot).fields]
  | .mapIndex slot key => [[.native 0x51] ++
      (slotKey slot).fields ++ key.fields]
  | .indexRecordPath slot _ values keys => [operandGroup 5 (keys.length + 1)
      ((slotKey slot).fields ++ keys.flatMap Aligned.fields ++ ledgerFieldSequence values)]
  | .indexPath slot pushPath keys => [indexPathFields slot pushPath keys]
  | .push value storage => [[.native (if storage then 0x11 else 0x10), .native 1] ++ value.fields]
  | .newMap => [[.native 0x05]]
  | .popeq value => [[.native 0x0c] ++ value.fields]
  | .pushFields _ values storage =>
      [[.native (if storage then 0x11 else 0x10), .native 1] ++
        ledgerFieldSequence values]
  | .popeqFields _ values => [[.native 0x0c] ++ ledgerFieldSequence values]
  | .member => [[.native 0x18]]
  | .insert levels => [operandGroup 9 levels]
  | .addImmediate amount => [[.native 0x0e, .cast .native amount]]
  | .subImmediate amount => [[.native 0x0f, .cast .native amount]]
  | .checkpoint => [[.native 0xff]]
  | .listLength slot keys value =>
      [[.native 0x30], indexPathFields slot false keys, listIndexFields 2,
        [.native 0x0c] ++ (Aligned.counter value).fields]
  | .mapSize slot keys value =>
      [[.native 0x30], indexPathFields slot false keys, [.native 0x04],
        [.native 0x0c] ++ (Aligned.counter value).fields]
  | .mapIsEmpty slot keys destination =>
      mapIsEmptyFieldGroups slot keys destination
  | .numberedInsert slot keys key advance => numberedInsertGroups slot keys key advance
  | .counterBound slot keys bound threshold =>
      counterBoundFieldGroups slot keys bound threshold
  | .counterLessThan slot keys threshold destination =>
      counterLessThanFieldGroups slot keys threshold destination

  | .merkleTreeIsFull slot depth destination =>
      merkleTreeIsFullFieldGroups slot depth destination
  | .merkleTreeCheckRoot slot _ expected destination =>
      merkleTreeCheckRootFieldGroups slot expected destination
  | .merkleTreeInsertHash slot _ hash =>
      merkleTreeInsertHashFieldGroups slot hash
  | .merkleTreeInsertHashIndex slot _ hash idx =>
      merkleTreeInsertHashIndexFieldGroups slot hash idx
  | .merkleTreeReset slot depth =>
      merkleTreeResetFieldGroups slot depth
  | .historicMerkleTreeCheckRoot slot _ expected destination =>
      historicMerkleTreeCheckRootFieldGroups slot expected destination
  | .historicMerkleTreeInsertHash slot _ hash =>
      merkleTreeInsertHashFieldGroups slot hash true
  | .historicMerkleTreeInsertHashIndex slot _ hash idx =>
      merkleTreeInsertHashIndexFieldGroups slot hash idx true
  | .historicMerkleTreeReset slot depth =>
      merkleTreeResetFieldGroups slot depth true
  | .merkleTreeResetHistory slot _ =>
      merkleTreeResetHistoryFieldGroups slot
  | .merkleTreeIsFullAt slot depth keys destination =>
      merkleTreeIsFullFieldGroups slot depth destination keys
  | .merkleTreeCheckRootAt slot _ historic keys expected destination =>
      if historic then historicMerkleTreeCheckRootFieldGroups slot expected destination keys
      else merkleTreeCheckRootFieldGroups slot expected destination keys
  | .merkleTreeInsertHashAt slot _ historic keys hash =>
      merkleTreeInsertHashFieldGroups slot hash historic keys
  | .merkleTreeInsertHashIndexAt slot _ historic keys hash idx =>
      merkleTreeInsertHashIndexFieldGroups slot hash idx historic keys
  | .merkleTreeResetAt slot depth historic keys emptyHistory =>
      merkleTreeResetAtFieldGroups slot depth historic keys emptyHistory
  | .merkleTreeResetHistoryAt slot _ keys =>
      merkleTreeResetHistoryFieldGroups slot keys
  | .listHead slot keys _ values =>
      [[.native 0x30], indexPathFields slot false keys, listIndexFields 0,
        [.native 0x0c] ++ ledgerFieldSequence values]
  | .listPushFront slot keys _ values =>
      [indexPathFields slot true keys, [.native 0x30], listIndexFields 2,
        [.native 0x0e, .native 1], listRecordNodePushFields values, [.native 0x40],
        listU8CellPushFields 2, [.native 0x40], [.native 0x91], [.native 0x40],
        listU8CellPushFields 1, [.native 0x40], operandGroup 9 (keys.length + 2)]
  | .listPopFront slot keys =>
      [indexPathFields slot true keys, [.native 0x30], listIndexFields 0,
        [.native 0x03], [.native 0x12, .native 1], listIndexFields 1,
        operandGroup 9 (keys.length + 1)]
  | .listReset slot [] =>
      [[.native 0x10, .native 1] ++ (slotKey slot).fields,
        emptyListPushFields, [.native 0x91]]
  | .listReset slot keys =>
      match keys.getLast? with
      | none => []
      | some finalKey =>
        let parents := keys.take (keys.length - 1)
        [indexPathFields slot true parents,
          [.native 0x10, .native 1] ++ finalKey.fields,
          emptyListPushFields, operandGroup 9 (keys.length + 1)]
  | .mapRemove slot keys =>
      match keys.getLast? with
      | none => []
      | some finalKey =>
        let parents := keys.take (keys.length - 1)
        [indexPathFields slot true parents,
          [.native 0x10, .native 1] ++ finalKey.fields,
          [.native 0x19], operandGroup 9 keys.length]
  | .mapRemoveRecord slot _ keys values =>
      [ indexPathFields slot true keys
      , [.native 0x10, .native 1] ++ ledgerFieldSequence values
      , [.native 0x19]
      , operandGroup 9 (keys.length + 1)
      ]
  | .claimContractCall address entryPointHash commitment =>
      claimContractCallFieldGroups address entryPointHash commitment
  | .claimShielded kind digest => shieldedClaimFieldGroups kind.slot digest
  | .shielded action nonce color amount address =>
      shieldedClaimFieldGroups action.kind.slot (Wire.shieldedActionDigest action nonce color amount address)
  | .mintShielded domain amount => mintFieldGroups 4 domain amount
  | .mintUnshielded domain amount => mintFieldGroups 5 domain amount
  | .incUnshieldedInputs color amount isUnshielded =>
      standaloneInputFieldGroups color amount isUnshielded
  | .incUnshieldedOutputs color amount isUnshielded =>
      standaloneOutputFieldGroups color amount isUnshielded
  | .claimUnshieldedCoinSpend color amount isUnshielded isContract recipient =>
      standaloneSpendClaimFieldGroups color amount isUnshielded isContract recipient
  | .requireContractCaller address => requireContractCallerFieldGroups address
  | .readCaller destinations => callerFieldGroups destinations
  | .readContractAddress destination => contractAddressFieldGroups destination
  | .readTokenBalance destination color isUnshielded query =>
      taggedBalanceFieldGroups destination color isUnshielded query
  | .blockTimeCompare destination before deadline => blockTimeFieldGroups destination before deadline
  | .emitEvent kind payload => eventFieldGroups kind payload

/-- Encode the transcript fields of one operation in ledger order. -/
def Op.fields (operation : Op) : List Scalar :=
  operation.fieldGroups.flatten

end Noctium.Backend.Impact
