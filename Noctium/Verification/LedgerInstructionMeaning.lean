import Noctium.Backend.Operations
import Noctium.Verification.LedgerInstruction

namespace Noctium.Verification.LedgerInstructionMeaning

open LedgerInstruction
open Backend.Impact (Scalar Aligned Op)

abbrev Meaning := Instruction Scalar

def fieldAtom (value : Scalar) : Atom Scalar := ⟨.field, [value]⟩

def compressAtom (projection : Scalar) : Atom Scalar := ⟨.compress, [projection]⟩

def wordAtom (width : Nat) (value : Scalar) : Atom Scalar := ⟨.bytes width, [value]⟩

def bytesAtom (length : Nat) (value : Expr (.bytes length)) : Atom Scalar :=
  ⟨.bytes length, (List.range ((length + 30) / 31)).map (.bytesField value)⟩

def flagAtom (value : Expr .bool) : Atom Scalar :=
  wordAtom 1 (.select value (.native 1) (.native 0))

def foreignAtoms (kind : Foreign.Kind) (value : Expr (.foreign kind)) : Cell Scalar :=
  let limb (index : Nat) := Expr.foreignEncodedField value index
  match kind with
  | .scalar .curve25519 => [wordAtom 26 (limb 0), wordAtom 7 (limb 1)]
  | .base _ | .scalar _ => [wordAtom 24 (limb 0), wordAtom 8 (limb 1)]
  | .point .curve25519 =>
    [wordAtom 24 (limb 0), wordAtom 8 (limb 1), wordAtom 24 (limb 2), wordAtom 8 (limb 3)]
  | .point _ =>
    [wordAtom 24 (limb 0), wordAtom 8 (limb 1), wordAtom 24 (limb 2), wordAtom 8 (limb 3),
      fieldAtom (limb 4)]

def recordAtoms : LedgerFieldExpr → Cell Scalar
  | .mk .native value => [fieldAtom value]
  | .mk .bool value => [flagAtom value]
  | .mk (.uint maximum) value => [wordAtom (Nat.log2 maximum / 8 + 1) (.cast .native value)]
  | .mk (.bytes length) value => [bytesAtom length value]
  | .mk .opaqueBytes value => [compressAtom (.opaqueBytesProjection value)]
  | .mk .opaqueString value => [compressAtom (.opaqueStringProjection value)]
  | .mk .jubjubScalar value => [fieldAtom (.jubjubScalarToNative value)]
  | .mk .jubjubPoint value =>
    [fieldAtom (.jubjubCoordinate value 0), fieldAtom (.jubjubCoordinate value 1)]
  | .mk (.foreign kind) value => foreignAtoms kind value

def recordCell (values : List LedgerFieldExpr) : Cell Scalar := values.flatMap recordAtoms

def alignedCell : Aligned → Cell Scalar
  | .field value => [fieldAtom value]
  | .foreignKey kind value => foreignAtoms kind value
  | .bit value => [wordAtom 1 (.native (if value then 1 else 0))]
  | .bitExpr value => [flagAtom value]
  | .bytes32 value => [bytesAtom 32 value]
  | .bytes length value => [bytesAtom length value]
  | .compress value => [compressAtom (.opaqueBytesProjection value)]
  | .compressString value => [compressAtom (.opaqueStringProjection value)]
  | .nativeFields values => values.map fieldAtom
  | .counter value => [wordAtom 8 (.cast .native value)]
  | .sized width value => [wordAtom width value]

def number (width value : Nat) : Cell Scalar := [wordAtom width (.native value)]

def counter (value : Expr (.uint (2 ^ 64 - 1))) : Cell Scalar :=
  [wordAtom 8 (.cast .native value)]

def amountCell (value : Expr (.uint balanceMaximum)) : Cell Scalar :=
  [wordAtom 16 (.cast .native value)]

def flag (name : String) : Cell Scalar := [flagAtom (.ref name)]

def pushCell (storage : Bool) (value : Cell Scalar) : Meaning := .push storage (.cell value)

def byte (value : Nat) : Key Scalar := .value (number 1 value)

def path (slot : Nat) (keys : List Aligned) : List (Key Scalar) :=
  byte slot :: keys.map fun key => .value (alignedCell key)

def look (slot : Nat) (keys : List Aligned) : Meaning := .idx false false (path slot keys)

def enter (slot : Nat) (keys : List Aligned) : Meaning := .idx false true (path slot keys)

def lookAt (index : Nat) : Meaning := .idx false false [byte index]

def enterAt (index : Nat) : Meaning := .idx false true [byte index]

def write (levels : Nat) : Meaning := .ins false levels

def cachedWrite (levels : Nat) : Meaning := .ins true levels

def zero : Expr (.uint (2 ^ 64 - 1)) := .uint (2 ^ 64 - 1) 0

def contractCalls : Nat := 3

def shieldedMints : Nat := 4

def unshieldedMints : Nat := 5

def unshieldedInputs : Nat := 6

def unshieldedOutputs : Nat := 7

def unshieldedSpends : Nat := 8

def ownAddress : Nat := 0

def blockTime : Nat := 2

def balances : Nat := 5

def callerAddress : Nat := 6

def eventVersion : Nat := 1

def effectSet (effect : Nat) (digest : Expr (.bytes 32)) : List Meaning :=
  [.swap 0, .idx true true [byte effect], pushCell false [bytesAtom 32 digest],
    .push false (.array [.null]), .dup 2, .dup 2, .member, .idx true false [.stack],
    .ins true 2, .swap 0]

def effectSum (effect : Nat) (key amount : Cell Scalar) : List Meaning :=
  [.swap 0, .idx true true [byte effect], pushCell false key, .dup 1, .dup 1, .member,
    pushCell false amount, .swap 0, .neg, .branch 4, .dup 2, .dup 2, .idx true false [.stack],
    .add, .ins true 2, .swap 0]

def eitherBytes (isLeft : Expr .bool) (left right : Expr (.bytes 32)) : Cell Scalar :=
  [flagAtom isLeft,
    ⟨.bytes 32, [.select isLeft (.bytesField left 0) (.native 0),
      .select isLeft (.bytesField left 1) (.native 0)]⟩,
    ⟨.bytes 32, [.select isLeft (.native 0) (.bytesField right 0),
      .select isLeft (.native 0) (.bytesField right 1)]⟩]

def token (color : Expr (.bytes 32)) (isUnshielded : Expr .bool) : Cell Scalar :=
  eitherBytes isUnshielded color color

def spendKey (color : Expr (.bytes 32)) (isUnshielded isContract : Expr .bool)
    (recipient : Expr (.bytes 32)) : Cell Scalar :=
  token color isUnshielded ++ eitherBytes isContract recipient recipient

def contractCaller (address : Expr (.bytes 32)) : Cell Scalar :=
  [wordAtom 1 (.native 1), bytesAtom 32 address, ⟨.bytes 32, [.native 0, .native 0]⟩]

def balance (destination : String) (token : Cell Scalar) (query : BalanceQuery) : List Meaning :=
  let load (depth : Nat) : List Meaning :=
    [.dup depth, lookAt balances, .dup 0, pushCell false token, .member, .branch 3, .pop,
      pushCell false (amountCell (.uint balanceMaximum 0)), .jmp 1, .idx false false [.value token]]
  match query with
  | .exact => load 2 ++ [.popeq false (amountCell (.ref destination))]
  | .compare true limit =>
    load 2 ++ [pushCell false (amountCell limit), .lt, .popeq false (flag destination)]
  | .compare false limit =>
    pushCell false (amountCell limit) :: load 3 ++ [.lt, .popeq false (flag destination)]

def treeIsFull (slot depth : Nat) (keys : List Aligned) (destination : String) : List Meaning :=
  [.dup 0, look slot keys, lookAt 1, pushCell false (counter (.uint (2 ^ 64 - 1) (2 ^ depth))), .lt,
    .neg, .popeq true (flag destination)]

def treeCheckRoot (slot : Nat) (historic : Bool) (keys : List Aligned) (expected : Scalar)
    (destination : String) : List Meaning :=
  if historic then
    [.dup 0, look slot keys, lookAt 2, pushCell false [fieldAtom expected], .member,
      .popeq true (flag destination)]
  else
    [.dup 0, look slot keys, lookAt 0, .root, pushCell false [fieldAtom expected], .eq,
      .popeq true (flag destination)]

def recordRoot (levels : Nat) : List Meaning :=
  [enterAt 2, .dup 2, lookAt 0, .root, .push true .null, write 1, cachedWrite levels]

def treeInsert (slot : Nat) (historic : Bool) (keys : List Aligned) (leaf : Expr (.bytes 32)) :
    List Meaning :=
  [enter slot keys, enterAt 0, .dup 2, lookAt 1, pushCell true [bytesAtom 32 leaf], write 1,
    cachedWrite 1, enterAt 1, .addi (.native 1)] ++
  if historic then cachedWrite 1 :: recordRoot (keys.length + 2) else [cachedWrite (keys.length + 2)]

def treeInsertAt (slot : Nat) (historic : Bool) (keys : List Aligned) (leaf : Expr (.bytes 32))
    (position : Expr (.uint (2 ^ 64 - 1))) : List Meaning :=
  [enter slot keys, enterAt 0, pushCell false (counter position), pushCell true [bytesAtom 32 leaf],
    write 2, enterAt 1, pushCell false (counter position), .addi (.native 1), .dup 1, .dup 1, .lt,
    .branch 2, .pop, .jmp 2, .swap 0, .pop, write 1] ++
  if historic then recordRoot (keys.length + 2) else [cachedWrite (keys.length + 1)]

def emptyTree (depth : Nat) (historic emptyHistory : Bool) : Meaning :=
  let history : List (State Scalar) :=
    if historic then
      [if emptyHistory then .emptyMap else .nullEntry [fieldAtom (.native 0)]]
    else []
  .push true (.array ([.blankTree depth, .cell (counter zero)] ++ history))

def replace (slot : Nat) (keys : List Aligned) (value : Meaning) : List Meaning :=
  match keys.getLast? with
  | none => [pushCell false (number 1 slot), value, write 1]
  | some last => [enter slot (keys.take (keys.length - 1)), pushCell false (alignedCell last), value,
      write (keys.length + 1)]

def emptyList : Meaning := .push true (.array [.null, .null, .cell (number 8 0)])

def resetHistory (slot : Nat) (keys : List Aligned) : List Meaning :=
  [enter slot keys, pushCell false (number 1 2), .push true .emptyMap, .dup 2, lookAt 0, .root,
    .push true .null, cachedWrite (keys.length + 3)]

def callerCell (present isContract : Scalar) (words : List Scalar) : Cell Scalar :=
  [wordAtom 1 present, wordAtom 1 isContract, ⟨.bytes 32, words.take 2⟩, ⟨.bytes 32, words.drop 2⟩]

def caller (names : CallerBindings) : List Meaning :=
  let contract : Expr (.bytes 32) := .ref names.contractAddress
  let user : Expr (.bytes 32) := .ref names.userAddress
  [.dup 2, lookAt callerAddress, .dup 0, .type, pushCell false (number 1 1), .eq, .branch 4,
    pushCell false (number 1 1), .swap 0, .concat false 66, .jmp 2, .pop,
    pushCell false (callerCell (.native 0) (.native 0) (List.replicate 4 (.native 0))),
    .popeq false (callerCell (.select (.ref names.present) (.native 1) (.native 0))
      (.select (.ref names.isContract) (.native 1) (.native 0))
      [.bytesField contract 0, .bytesField contract 1, .bytesField user 0, .bytesField user 1])]

def eventTag : EventKind → Nat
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

def eventSize : EventKind → Nat
  | .shieldedSpend => 32
  | .shieldedReceive => 578
  | .shieldedMint => 81
  | .shieldedBurn => 49
  | .unshieldedSpend | .unshieldedReceive => 145
  | .unshieldedMint => 80
  | .unshieldedBurn => 113
  | .paused | .unpaused => 0
  | .misc => 288

def eventCell (kind : EventKind) (payload : Expr (.bytes kind.payloadSize)) : Cell Scalar :=
  [⟨.bytes (eventSize kind), (List.range ((eventSize kind + 30) / 31)).map (.bytesField payload)⟩]

def claimSlot : ShieldedClaimKind → Nat
  | .nullifier => 0
  | .receive => 1
  | .spend => 2

def actionSlot : ShieldedAction → Nat
  | .input => 0
  | .receive => 1
  | .output _ => 2

def commitmentDomain : Expr (.bytes 21) :=
  .bytesLiteral 21 [109, 105, 100, 110, 105, 103, 104, 116, 58, 122, 115, 119, 97, 112, 45, 99, 99,
    91, 118, 49, 93]

def nullifierDomain : Expr (.bytes 21) :=
  .bytesLiteral 21 [109, 105, 100, 110, 105, 103, 104, 116, 58, 122, 115, 119, 97, 112, 45, 99, 110,
    91, 118, 49, 93]

def coinHash (domain : Expr (.bytes 21)) (nonce color : Expr (.bytes 32))
    (amount : Expr (.uint (2 ^ 128 - 1))) (recipient : Expr (.bytes 1)) (address : Expr (.bytes 32)) :
    Expr (.bytes 32) :=
  .persistentHashFab {} (.tuple [.bytes 21, .bytes 32, .bytes 32, .scalar (.uint (2 ^ 128 - 1)),
    .bytes 1, .bytes 32])
    [.mk _ domain, .mk _ nonce, .mk _ color, .mk _ amount, .mk _ recipient, .mk _ address]

def contractOrUser : Expr .bool → Expr (.bytes 1)
  | .bool true => .bytesLiteral 1 [0]
  | .bool false => .bytesLiteral 1 [1]
  | isContract => .sliceBytes (.toBytes32 (.select isContract (.native 0) (.native 1))) 0 1

def actionHash (action : ShieldedAction) (nonce color : Expr (.bytes 32))
    (amount : Expr (.uint (2 ^ 128 - 1))) (address : Expr (.bytes 32)) : Expr (.bytes 32) :=
  match action with
  | .receive => coinHash commitmentDomain nonce color amount (.bytesLiteral 1 [0]) address
  | .input => coinHash nullifierDomain nonce color amount (.bytesLiteral 1 [0]) address
  | .output isContract => coinHash commitmentDomain nonce color amount (contractOrUser isContract) address

def meaning : Op → List Meaning
  | .dup => [.dup 0]
  | .index slot pushPath => [.idx false pushPath (path slot [])]
  | .mapIndex slot key => [look slot [key]]
  | .indexRecordPath slot _ values keys =>
    [.idx false false (path slot keys ++ [.value (recordCell values)])]
  | .indexPath slot pushPath keys => [.idx false pushPath (path slot keys)]
  | .push value storage => [pushCell storage (alignedCell value)]
  | .newMap => [.new]
  | .popeq value => [.popeq false (alignedCell value)]
  | .pushFields _ values storage => [pushCell storage (recordCell values)]
  | .popeqFields _ values => [.popeq false (recordCell values)]
  | .member => [.member]
  | .insert levels => [write levels]
  | .addImmediate amount => [.addi (.cast .native amount)]
  | .subImmediate amount => [.subi (.cast .native amount)]
  | .checkpoint => [.checkpoint]
  | .listLength slot keys value =>
    [.dup 0, look slot keys, lookAt 2, .popeq false (counter value)]
  | .mapSize slot keys value => [.dup 0, look slot keys, .size, .popeq false (counter value)]
  | .mapIsEmpty slot keys destination =>
    [.dup 0, look slot keys, .size, pushCell false (counter zero), .eq, .popeq true (flag destination)]
  | .numberedInsert slot keys key advance =>
    [enter slot keys, .dup 0, lookAt 1, pushCell false (alignedCell key), .member,
      .branch (if advance then 9 else 6), enterAt 1, pushCell false (alignedCell key), .dup 3,
      lookAt 0, write 1, cachedWrite 1] ++
    (if advance then [enterAt 0, .addi (.native 1), cachedWrite 1] else []) ++
    [cachedWrite (keys.length + 1)]
  | .counterBound slot keys bound threshold =>
    [enter slot keys, pushCell true (counter threshold)] ++
    (match bound with
      | .raiseTo => [.dup 0, .dup 2]
      | .lowerTo => [.dup 1, .dup 1]) ++
    [.lt, .branch 1, .swap 0, .pop, write (keys.length + 1)]
  | .counterLessThan slot keys threshold destination =>
    [.dup 0, look slot keys, pushCell false (counter threshold), .lt, .popeq false (flag destination)]
  | .merkleTreeIsFull slot depth destination => treeIsFull slot depth [] destination
  | .merkleTreeIsFullAt slot depth keys destination => treeIsFull slot depth keys destination
  | .merkleTreeCheckRoot slot _ expected destination => treeCheckRoot slot false [] expected destination
  | .historicMerkleTreeCheckRoot slot _ expected destination =>
    treeCheckRoot slot true [] expected destination
  | .merkleTreeCheckRootAt slot _ historic keys expected destination =>
    treeCheckRoot slot historic keys expected destination
  | .merkleTreeInsertHash slot _ leaf => treeInsert slot false [] leaf
  | .historicMerkleTreeInsertHash slot _ leaf => treeInsert slot true [] leaf
  | .merkleTreeInsertHashAt slot _ historic keys leaf => treeInsert slot historic keys leaf
  | .merkleTreeInsertHashIndex slot _ leaf position => treeInsertAt slot false [] leaf position
  | .historicMerkleTreeInsertHashIndex slot _ leaf position => treeInsertAt slot true [] leaf position
  | .merkleTreeInsertHashIndexAt slot _ historic keys leaf position =>
    treeInsertAt slot historic keys leaf position
  | .merkleTreeReset slot depth => replace slot [] (emptyTree depth false false)
  | .historicMerkleTreeReset slot depth => replace slot [] (emptyTree depth true false)
  | .merkleTreeResetAt slot depth historic keys emptyHistory =>
    if keys.isEmpty then [] else replace slot keys (emptyTree depth historic emptyHistory)
  | .merkleTreeResetHistory slot _ => resetHistory slot []
  | .merkleTreeResetHistoryAt slot _ keys => resetHistory slot keys
  | .listHead slot keys _ values =>
    [.dup 0, look slot keys, lookAt 0, .popeq false (recordCell values)]
  | .listPushFront slot keys _ values =>
    [enter slot keys, .dup 0, lookAt 2, .addi (.native 1),
      .push true (.array [.cell (recordCell values), .null, .null]), .swap 0,
      pushCell false (number 1 2), .swap 0, write 1, .swap 0, pushCell false (number 1 1), .swap 0,
      write (keys.length + 2)]
  | .listPopFront slot keys =>
    [enter slot keys, .dup 0, lookAt 0, .type, .branch 1, lookAt 1, write (keys.length + 1)]
  | .listReset slot keys => replace slot keys emptyList
  | .mapRemove slot keys =>
    match keys.getLast? with
    | none => []
    | some last => [enter slot (keys.take (keys.length - 1)), pushCell false (alignedCell last),
        .rem false, write keys.length]
  | .mapRemoveRecord slot _ keys values =>
    [enter slot keys, pushCell false (recordCell values), .rem false, write (keys.length + 1)]
  | .claimContractCall address entryPointHash commitment =>
    [.swap 0, .idx true true [byte contractCalls], .dup 0, .size,
      pushCell false [bytesAtom 32 address, bytesAtom 32 entryPointHash, fieldAtom commitment],
      .concat true 160, .push false .null, .ins true 2, .swap 0]
  | .claimShielded kind digest => effectSet (claimSlot kind) digest
  | .shielded action nonce color amount address =>
    effectSet (actionSlot action) (actionHash action nonce color amount address)
  | .mintShielded domain amount => effectSum shieldedMints [bytesAtom 32 domain] (counter amount)
  | .mintUnshielded domain amount => effectSum unshieldedMints [bytesAtom 32 domain] (counter amount)
  | .incUnshieldedInputs color amount isUnshielded =>
    effectSum unshieldedInputs (token color isUnshielded) (amountCell amount)
  | .incUnshieldedOutputs color amount isUnshielded =>
    effectSum unshieldedOutputs (token color isUnshielded) (amountCell amount)
  | .claimUnshieldedCoinSpend color amount isUnshielded isContract recipient =>
    effectSum unshieldedSpends (spendKey color isUnshielded isContract recipient)
      (amountCell amount)
  | .requireContractCaller address =>
    [.dup 2, lookAt callerAddress, .popeq false (contractCaller address)]
  | .readCaller destinations => caller destinations
  | .readContractAddress destination =>
    [.dup 2, lookAt ownAddress, .popeq false [bytesAtom 32 (.ref destination)]]
  | .readTokenBalance destination color isUnshielded query =>
    balance destination (token color isUnshielded) query
  | .blockTimeCompare destination before deadline =>
    (if before then [.dup 2, lookAt blockTime, pushCell false (counter deadline)]
      else [pushCell false (counter deadline), .dup 3, lookAt blockTime]) ++
    [.lt, .popeq false (flag destination)]
  | .emitEvent kind payload =>
    [.push false (.array [.cell (number 4 eventVersion), .cell (number 1 (eventTag kind)),
      .cell (eventCell kind payload)]), .log]

end Noctium.Verification.LedgerInstructionMeaning
