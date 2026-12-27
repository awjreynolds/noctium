import proofs.ConfidentialTokenMintImpactMachine

namespace OpenZeppelinPort.ConfidentialTokenMintMachineLaws

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintImpactMachine ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintNativeSupply (supplyOps)

/-- The operands shared by the successful mint checks and writes. The same
six field elements occur in the initial echoes and verified account reads. -/
structure Trace where
  recipient : List Nat
  keyX : Scalar
  keyY : Scalar
  c1x : Scalar
  c1y : Scalar
  c2x : Scalar
  c2y : Scalar
  epoch : Nat
  memos : _root_.Bool
  epochs : _root_.Bool
  memoX : Scalar
  memoY : Scalar
  memoAmount : Scalar
  nextC1X : Scalar
  nextC1Y : Scalar
  nextC2X : Scalar
  nextC2Y : Scalar
  supply : Scalar
  total : Scalar

def Trace.key (t : Trace) := [t.keyX, t.keyY]
def Trace.previous (t : Trace) := [t.c1x, t.c1y, t.c2x, t.c2y]
def Trace.memo (t : Trace) := [t.memoX, t.memoY, t.memoAmount]
def Trace.next (t : Trace) := [t.nextC1X, t.nextC1Y, t.nextC2X, t.nextC2Y]
def Trace.echoes (t : Trace) := t.key ++ t.previous ++ [scalar t.epoch]

def field (n : Scalar) : Cell := .scalar (NativeState.field n)

def amount (n : Scalar) : Cell := .scalar (NativeState.sized 16 n)

def echo (x : Scalar) : List Concrete :=
  [.scalar (.push (NativeState.field x) Bool.false), .scalar (.popeq (NativeState.field x))]

def membership (slot : Nat) (addr : List Nat) (present : _root_.Bool) : List Concrete :=
  [.scalar .dup, .indexPath slot Bool.false [], .pushBytes Bool.false addr, .scalar .member,
   .scalar (.popeq (NativeState.boolean present))]

def Trace.account (t : Trace) : List Concrete :=
  [.scalar .dup, .scalar (.index 5 Bool.false), .scalar (.popeq (NativeState.boolean Bool.true))] ++
  membership 0 t.recipient Bool.true ++
  [.scalar .dup, .indexPath 0 Bool.false [t.recipient], .popeqFields .jubjubKey t.key,
   .scalar .dup, .indexPath 2 Bool.false [t.recipient], .popeqFields .pending t.previous]

def Trace.prepareMemos (t : Trace) : List Concrete :=
  membership 3 t.recipient t.memos ++
  (if t.memos then [] else [.listReset 3 [t.recipient]])

def Trace.prepareEpochs (t : Trace) : List Concrete :=
  membership 4 t.recipient t.epochs ++
  (if t.epochs then [] else
    [.indexPath 4 Bool.true [], .pushBytes Bool.false t.recipient,
     .pushU64 Bool.true 0, .scalar (.insert 2)])

def Trace.advance (t : Trace) : List Concrete :=
  [.indexPath 4 Bool.true [t.recipient], .addImmediate 1, .scalar (.insert 2),
   .scalar .dup, .indexPath 4 Bool.false [t.recipient], .popeqU64 t.epoch]

def Trace.publish (t : Trace) : List Concrete :=
  [.listPushFront 3 [t.recipient] .memo t.memo, .indexPath 2 Bool.true [],
   .pushBytes Bool.false t.recipient, .pushFields Bool.true .pending t.next,
   .scalar (.insert 2)]

def Trace.ops (t : Trace) : List Concrete :=
  t.echoes.flatMap echo ++ t.account ++ t.prepareMemos ++ t.prepareEpochs ++ t.advance ++
    t.publish ++ (supplyOps t.supply t.total).map Concrete.scalar

def Trace.reads (t : Trace) : List Cell :=
  t.echoes.map field ++ [bitCell Bool.true, bitCell Bool.true, .record .jubjubKey t.key,
    .record .pending t.previous, bitCell t.memos, bitCell t.epochs, .u64 t.epoch, amount t.supply]

abbrev Entries := List (List Nat × Node)

/-- Four map slots, an untouched balance slot, and the untouched remainder
after slot six. Initialization is fixed by the successful source guard. -/
structure Root where
  keys : Entries
  pending : Entries
  memos : Entries
  epochs : Entries
  balances : Node
  tail : Ledger

def Root.ledger (r : Root) (supply : Scalar) : Ledger :=
  .map r.keys :: r.balances :: .map r.pending :: .map r.memos :: .map r.epochs ::
    .cell (bitCell Bool.true) :: .cell (amount supply) :: r.tail

def Trace.consMemo (t : Trace) (oldMemo : Node) (len : Nat) : Node :=
  .array [.cell (.record .memo t.memo), oldMemo, .cell (.u64 (len + 1))]

def Root.after (r : Root) (t : Trace) (oldMemo : Node) (len : Nat) : Root :=
  {r with
    pending := updateAssoc t.recipient (.cell (.record .pending t.next)) r.pending
    memos := updateAssoc t.recipient (t.consMemo oldMemo len) r.memos
    epochs := updateAssoc t.recipient (.cell (.u64 t.epoch)) r.epochs}

structure Ready (r : Root) (t : Trace) (oldMemo : Node) (len oldEpoch : Nat) : Prop where
  key : r.keys.lookup t.recipient = some (.cell (.record .jubjubKey t.key))
  pending : r.pending.lookup t.recipient = some (.cell (.record .pending t.previous))
  memos : r.memos.lookup t.recipient = if t.memos then some oldMemo else none
  epochs : r.epochs.lookup t.recipient = if t.epochs then some (.cell (.u64 oldEpoch)) else none
  emptyMemo : t.memos = Bool.false → oldMemo = emptyList
  emptyEpoch : t.epochs = Bool.false → oldEpoch = 0
  valid : validMemoNode oldMemo = Bool.true
  shape : ∃ head tail, oldMemo = .array [head, tail, .cell (.u64 len)]
  room : len + 1 < 2 ^ 64
  advanced : t.epoch = oldEpoch + 1
  width : t.epoch < 2 ^ 64

end OpenZeppelinPort.ConfidentialTokenMintMachineLaws
