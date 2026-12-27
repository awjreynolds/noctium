import proofs.ConfidentialTokenMintCandidate
import proofs.ConfidentialTokenMintNativeReads
import proofs.ConfidentialTokenMintImpactExecution

/-! Verifying-mode execution for the typed mint instructions. The stack rules
follow midnight-ledger a2b3012 onchain-vm/src/vm.rs. The two list instructions
expand as in runtime/src/lib.rs. This model omits gas, cache and serialization.
It represents records by schema and ordered field elements. -/
namespace OpenZeppelinPort.ConfidentialTokenMintImpactMachine

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintSupply ConfidentialTokenMintRunExamples
open ConfidentialTokenMintCandidate ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintImpactPlan (Plan RecordKind expected)

inductive Cell where
  | scalar (c : NativeState.Cell)
  | bytes32 (bs : List Nat)
  | u64 (n : Nat)
  | u8 (n : Nat)
  | record (kind : RecordKind) (fields : List Scalar)
  deriving Repr, DecidableEq

def fieldCell (n : Nat) : Cell := .scalar (NativeState.field (scalar n))
def bitCell (b : _root_.Bool) : Cell := .scalar (NativeState.boolean b)
def slotCell (n : Nat) : Cell := .scalar (NativeState.slotKey n)

def uint128Cell (n : Nat) : Cell := .scalar (NativeState.sized 16 (scalar n))

inductive Node where
  | null
  | cell (value : Cell)
  | array (values : List Node)
  | map (entries : List (List Nat × Node))
  | frozenTree (value : LedgerValue)
  | frozenCell (value : Value)
  deriving Repr, BEq

abbrev Ledger := List Node

structure Result where
  ledger : Ledger
  reads : List Cell
  deriving Repr, BEq

def emptyList : Node := .array [.null, .null, .cell (.u64 0)]

def byteKey (bs : List Nat) : _root_.Bool := bs.length == 32 && bs.all (· < 256)

def record (kind : RecordKind) (fields : List Value) : Option Node := do
  guard (fields.length = kind.fields.length)
  let values ← fields.mapM fun v => do
    let .native n := v | none
    guard (n < Field.modulus)
    return scalar n
  return .cell (.record kind values)

def memoList : List (List Value) → Option Node
  | [] => some emptyList
  | x :: xs => do
    guard (xs.length + 1 < 2 ^ 64)
    return .array [← record .memo x, ← memoList xs, .cell (.u64 (xs.length + 1))]

def encodeMap (state : LedgerState) (name : String)
    (encodeChild : LedgerValue → Option Node) : Option Node := do
  let some (.map entries) := state.trees.lookup name | none
  let pairs ← entries.mapM fun (k, child) => do
    let .bytes 32 bs := k | none
    guard (byteKey bs)
    return (bs, ← encodeChild child)
  guard (pairs.map Prod.fst).Nodup
  return .map pairs

/-- Slot order of the mint artifact. Unaccessed roots and metadata retain their
source values for comparison and have no operations in this fragment. -/
def encode (state : LedgerState) : Option Ledger := do
  let keys ← encodeMap state "encryptionKeys" fun
    | .composite (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey") fields =>
      record .jubjubKey fields
    | _ => none
  let pending ← encodeMap state "pending" fun
    | .composite (.structure "OpenZeppelinPort.ConfidentialToken.PendingCiphertext") fields =>
      record .pending fields
    | _ => none
  let memos ← encodeMap state "memos" fun
    | .list xs => memoList xs
    | _ => none
  let epochs ← encodeMap state "creditEpochs" fun
    | .scalar (.uint maximum n) =>
      if maximum = 2 ^ 64 - 1 ∧ n ≤ maximum then some (.cell (.u64 n)) else none
    | _ => none
  let some (.bool initialized) := state.cells.lookup "initialized" | none
  let some (.uint maximum supply) := state.cells.lookup "totalSupply" | none
  guard (maximum = uint128Max ∧ supply ≤ maximum)
  return [keys, .frozenTree (← state.trees.lookup "balances"), pending, memos, epochs,
    .cell (bitCell initialized), .cell (uint128Cell supply),
    .frozenTree (← state.trees.lookup "escrow"), .frozenTree (← state.trees.lookup "escrowSpendEpochs"),
    .frozenCell (← state.cells.lookup "name"), .frozenCell (← state.cells.lookup "symbol"),
    .frozenCell (← state.cells.lookup "decimals")]

/-- Only keys with the alignments used for vector slots and list nodes. -/
def arrayKey : Cell → Option Nat
  | .scalar ⟨.bytes 1, n⟩ => if n.val < 256 then some n.val else none
  | .u8 n => if n < 256 then some n else none
  | _ => none

def getChild : Node → Cell → Option Node
  | .array xs, key => do return ← xs[← arrayKey key]?
  | .map entries, .bytes32 key => entries.lookup key
  | _, _ => none

def setChild : Node → Cell → Node → Option Node
  | .array xs, key, value => do
    let i ← arrayKey key
    guard (i < xs.length)
    return .array (xs.set i value)
  | .map entries, .bytes32 key, value => some (.map (updateAssoc key value entries))
  | _, _, _ => none

structure Item where
  strong : _root_.Bool
  node : Node

abbrev Stack := List Item

def index (save : _root_.Bool) : List Cell → Stack → Option Stack
  | [], stack => some stack
  | k :: ks, ⟨s, parent⟩ :: rest => do
    let child ← getChild parent k
    let tail := if save then ⟨Bool.false, .cell k⟩ :: ⟨s, parent⟩ :: rest else rest
    index save ks (⟨s, child⟩ :: tail)
  | _, _ => none

/-- Saved keys are weak. Only the container and inserted value determine
the strength of the new container. -/
def insertPath : Nat → Stack → Option Stack
  | 0, stack => some stack
  | n + 1, ⟨s, child⟩ :: ⟨_, .cell key⟩ :: ⟨t, parent⟩ :: rest => do
    let next ← setChild parent key child
    insertPath n (⟨s && t, next⟩ :: rest)
  | _, _ => none

inductive Opcode where
  | push (strong : _root_.Bool) (value : Node)
  | popeq (expected : Cell)
  | dup
  | swap
  | idx (save : _root_.Bool) (path : List Cell)
  | ins (depth : Nat)
  | hasKey
  | newMap
  | addi (n : Nat)

structure Machine where
  stack : Stack
  reads : List Cell := []

def step (m : Machine) (op : Opcode) : Option Machine := do
  match op, m.stack with
  | .push strong value, stack => return {m with stack := ⟨strong, value⟩ :: stack}
  | .popeq want, ⟨_, .cell got⟩ :: rest =>
    guard (got = want)
    return ⟨rest, m.reads ++ [got]⟩
  | .dup, x :: rest => return {m with stack := x :: x :: rest}
  | .swap, x :: y :: rest => return {m with stack := y :: x :: rest}
  | .idx save path, stack => return {m with stack := ← index save path stack}
  | .ins depth, stack => return {m with stack := ← insertPath depth stack}
  | .hasKey, ⟨_, .cell (.bytes32 key)⟩ :: ⟨_, .map entries⟩ :: rest =>
    return {m with stack := ⟨Bool.true, .cell (bitCell (entries.lookup key).isSome)⟩ :: rest}
  -- The emitted New fragment uses exactly field tag 2. The VM consumes
  -- the tag and returns a strong map even when the tag itself was weak.
  | .newMap, ⟨_, .cell tag⟩ :: rest =>
    guard (tag = fieldCell 2)
    return {m with stack := ⟨Bool.true, .map []⟩ :: rest}
  | .addi n, ⟨_, .cell (.u64 x)⟩ :: rest =>
    guard (n < 2 ^ 32 ∧ x + n < 2 ^ 64)
    return {m with stack := ⟨Bool.true, .cell (.u64 (x + n))⟩ :: rest}
  | _, _ => none

/-- Expand the two mint list macros to the VM program. A fresh cons node
starts with a head and two nulls. The first insertion sets the new length.
The last insertion attaches the old tail and rebuilds the map and vector. -/
def expand : Concrete → Option (List Opcode)
  | .scalar (.push c s) => some [.push s (.cell (.scalar c))]
  | .scalar (.popeq c) => some [.popeq (.scalar c)]
  | .scalar .dup => some [.dup]
  | .scalar (.index slot save) => some [.idx save [slotCell slot]]
  | .scalar .member => some [.hasKey]
  | .newMap => some [.newMap]
  | .scalar (.insert n) => some [.ins n]
  | .scalar (.mapIndex ..) => none
  | .indexPath slot save keys => some [.idx save (slotCell slot :: keys.map Cell.bytes32)]
  | .pushBytes s bs => some [.push s (.cell (.bytes32 bs))]
  | .popeqBytes bs => some [.popeq (.bytes32 bs)]
  | .pushU64 s n => some [.push s (.cell (.u64 n))]
  | .popeqU64 n => some [.popeq (.u64 n)]
  | .pushFields s kind fields => some [.push s (.cell (.record kind fields))]
  | .popeqFields kind fields => some [.popeq (.record kind fields)]
  | .addImmediate n => some [.addi n]
  | .listReset slot [key] =>
    some [.idx Bool.true [slotCell slot], .push Bool.false (.cell (.bytes32 key)),
      .push Bool.true emptyList, .ins 2]
  | .listPushFront slot [key] .memo fields =>
    some [.idx Bool.true [slotCell slot, .bytes32 key], .dup, .idx Bool.false [.u8 2],
      .addi 1, .push Bool.true (.array [.cell (.record .memo fields), .null, .null]),
      .swap, .push Bool.false (.cell (.u8 2)), .swap, .ins 1,
      .swap, .push Bool.false (.cell (.u8 1)), .swap, .ins 3]
  | _ => none

/-- The host checks the current list node before expanding listPushFront.
Mirror runtime/src/lib.rs native_list_value at the typed cell boundary.
For a nonempty list only the outer constructor of the tail is inspected. -/
def validMemoNode : Node → _root_.Bool
  | .array [.null, .null, .cell (.u64 0)] => Bool.true
  | .array [.cell (.record .memo fields), .array _, .cell (.u64 n)] =>
    fields.length == RecordKind.memo.fields.length && 0 < n && n < 2 ^ 64
  | _ => Bool.false

def applyOp (m : Machine) (op : Concrete) : Option Machine := do
  if let .listPushFront slot [key] .memo fields := op then
    let top :: _ := m.stack | none
    let memos ← getChild top.node (slotCell slot)
    let current ← getChild memos (.bytes32 key)
    guard (validMemoNode current && fields.length == RecordKind.memo.fields.length)
  (← expand op).foldlM step m

/-- A successful execution leaves exactly one strong ledger vector.
Every reported read came from a popped and checked stack cell. -/
def execute (initial : Ledger) (ops : List Concrete) : Option Result := do
  let m ← ops.foldlM applyOp {stack := [⟨Bool.true, .array initial⟩]}
  let [⟨Bool.true, .array ledger⟩] := m.stack | none
  return ⟨ledger, m.reads⟩

def runPlan (state : LedgerState) (plan : Plan) (args publicValues : List Scalar)
    (outputs : EvalEnv) (ctx : EvalContext) : Option (Nat × Result) := do
  let before ← encode state
  let env ← ConfidentialTokenMintNativeReads.bind plan args publicValues outputs
  let ops ← evaluatePlan ctx env plan
  return (ops.length, ← execute before ops)

def capReads : List Cell :=
  [5, 7, 1, 5, 3, 4, 6].map fieldCell ++
    [bitCell Bool.true, bitCell Bool.true, .record .jubjubKey ([5, 7].map scalar),
     .record .pending ([1, 5, 3, 4].map scalar), bitCell Bool.true, bitCell Bool.true,
     .u64 6, uint128Cell (uint128Max - 1)]

def capState := initial (uint128Max - 1)

def runCap (plan : Plan) :=
  runPlan capState plan capArguments capStreams.publicValues expectedOutputs testContext

/-- The exact checked plan, with the example's public tape and seven outputs,
executes 55 active plan operations. All 15 aligned reads and the complete
projected successor agree with the source example. -/
theorem checked_cap {bytes : ArtifactBytes.Bytes} {plan : Plan}
    (checked : ConfidentialTokenMintImpactPlan.check bytes = Bool.true)
    (decoded : ConfidentialTokenMintImpactPlan.decode (ArtifactBytes.tree bytes) = .ok plan) :
    ∃ after, encode expectedState = some after ∧
      runCap plan = some (55, ⟨after, capReads⟩) := by
  rw [(ConfidentialTokenMintImpactPlan.check_sound checked).2] at decoded
  cases decoded
  refine ⟨(encode expectedState).getD [], ?_, ?_⟩ <;> with_unfolding_all rfl

private def omitChild (state : LedgerState) (name : String) : LedgerState :=
  {state with trees := updateAssoc name (.map []) state.trees}

def historyState (memos epochs : _root_.Bool) : LedgerState :=
  let s := if memos then capState else omitChild capState "memos"
  if epochs then s else omitChild s "creditEpochs"

def epoch (present : _root_.Bool) : Nat := if present then 6 else 1

def historyTape (memos epochs : _root_.Bool) : List Scalar :=
  let tape := capStreams.publicValues.set 6 (scalar (epoch epochs))
  ((tape.set 15 (bit memos)).set 16 (bit epochs)).set 17 (scalar (epoch epochs))

def historyReads (memos epochs : _root_.Bool) : List Cell :=
  let observed := capReads.set 6 (fieldCell (epoch epochs))
  ((observed.set 11 (bitCell memos)).set 12 (bitCell epochs)).set 13 (.u64 (epoch epochs))

def activeCount (memos epochs : _root_.Bool) : Nat :=
  55 + (if memos then 0 else 1) + (if epochs then 0 else 4)

def historyNext (memos epochs : _root_.Bool) : LedgerState :=
  let account := Value.bytes 32 (9 :: List.replicate 31 0)
  let ms := if memos then expectedState.trees else
    updateAssoc "memos" (.map [(account, .list [[.native 3, .native 6, .native 8]])])
      expectedState.trees
  let trees := if epochs then ms else
    updateAssoc "creditEpochs" (.map [(account, .scalar (.uint (2 ^ 64 - 1) 1))]) ms
  -- The source places pending first, then memos, then the incremented epoch.
  let trees := updateAssoc "memos" ((ms.lookup "memos").getD .null) trees
  let next := updateAssoc "pending" ((expectedState.trees.lookup "pending").getD .null) trees
  {expectedState with trees := next}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
/-- Exercise each combination of missing memo and epoch children. For each
case the source entry supplies the outputs and successor independently of
the stack machine. Equality covers list sentinel, lengths and retained tail. -/
theorem checked_histories {bytes : ArtifactBytes.Bytes} {plan : Plan}
    (checked : ConfidentialTokenMintImpactPlan.check bytes = Bool.true)
    (decoded : ConfidentialTokenMintImpactPlan.decode (ArtifactBytes.tree bytes) = .ok plan)
    (memos epochs : _root_.Bool) :
    ∃ next after,
      mintEntry.run testContext (inputs (epoch epochs) 1) (historyState memos epochs) =
        .ok (expectedOutputs, next) ∧
      encode next = some after ∧
      runPlan (historyState memos epochs) plan capArguments (historyTape memos epochs)
        expectedOutputs testContext = some (activeCount memos epochs, ⟨after, historyReads memos epochs⟩) := by
  rw [(ConfidentialTokenMintImpactPlan.check_sound checked).2] at decoded
  cases decoded
  refine ⟨historyNext memos epochs, (encode (historyNext memos epochs)).getD [], ?_, ?_, ?_⟩ <;>
    cases memos <;> cases epochs <;> with_unfolding_all rfl

private def falsify : Concrete → Option Concrete
  | .scalar (.popeq ⟨.field, n⟩) => some (.scalar (.popeq (NativeState.field (scalar (n.val + 1)))))
  | .scalar (.popeq ⟨.bytes 1, n⟩) =>
    some (.scalar (.popeq (NativeState.boolean (decide (n = zero)))))
  | .scalar (.popeq ⟨.bytes width, n⟩) =>
    some (.scalar (.popeq (NativeState.sized width (scalar (n.val + 1)))))
  | .popeqFields k (x :: xs) => some (.popeqFields k (scalar (x.val + 1) :: xs))
  | .popeqU64 n => some (.popeqU64 (n + 1))
  | _ => none

private def verifyHistory (plan : Plan) (memos epochs : _root_.Bool) : IO Unit := do
  let state := historyState memos epochs
  let (outputs, next) ← IO.ofExcept (mintEntry.run testContext (inputs (epoch epochs) 1) state)
  let some before := encode state | throw (IO.userError "mint initial encoding failed")
  let some after := encode next | throw (IO.userError "mint successor encoding failed")
  let some env := ConfidentialTokenMintNativeReads.bind plan capArguments
    (historyTape memos epochs) outputs | throw (IO.userError "mint public tape rejected")
  let some ops := evaluatePlan testContext env plan | throw (IO.userError "mint plan rejected")
  unless ops.length = activeCount memos epochs &&
      execute before ops == some ⟨after, historyReads memos epochs⟩ do
    throw (IO.userError s!"mint stack mismatch, memos={memos} epochs={epochs}")
  let mut tested := 0
  for (op, i) in ops.zipIdx do
    if let some wrong := falsify op then
      if (execute before (ops.set i wrong)).isSome then
        throw (IO.userError s!"mint accepted forged read at operation {i}")
      tested := tested + 1
  unless tested = 15 do throw (IO.userError "mint missed a read mutation")

/-- Run the decoded file in all four histories and corrupt each verifying
read in isolation. The last checks alter the ledger or its storage strength. -/
def run (impactPath : System.FilePath) : IO Unit := do
  let bytes := (← IO.FS.readBinFile impactPath).data.toList
  let plan ← IO.ofExcept ((ArtifactBytes.parse bytes).bind ConfidentialTokenMintImpactPlan.decode)
  unless ConfidentialTokenMintImpactPlan.check bytes do
    throw (IO.userError "mint machine requires the complete typed plan")
  for memos in [Bool.true, Bool.false] do
    for epochs in [Bool.true, Bool.false] do
      verifyHistory plan memos epochs
  let some before := encode capState | throw (IO.userError "mint cap state missing")
  let some env := ConfidentialTokenMintNativeReads.bind plan capArguments
    capStreams.publicValues expectedOutputs | throw (IO.userError "mint cap tape rejected")
  let some ops := evaluatePlan testContext env plan | throw (IO.userError "mint cap plan rejected")
  let account := 9 :: List.replicate 31 0
  let changed := [
    before.set 0 (.map []),
    before.set 2 (.map [(account, .cell (.record .pending ([2, 5, 3, 4].map scalar)))]),
    before.set 3 (.map []),
    before.set 4 (.map [(account, .cell (.u64 (2 ^ 64 - 1)))]),
    before.set 5 (.cell (fieldCell 1)),
    before.set 6 (.cell (uint128Cell uint128Max)),
    before.set 6 (.cell (fieldCell (uint128Max - 1)))]
  for ledger in changed do
    if (execute ledger ops).isSome then throw (IO.userError "mint accepted changed slot")
  let weak := ops.set (ops.length - 2)
    (.scalar (.push (NativeState.sized 16 (scalar uint128Max)) Bool.false))
  if (execute before weak).isSome then throw (IO.userError "mint accepted a weak updated ledger")

end OpenZeppelinPort.ConfidentialTokenMintImpactMachine
