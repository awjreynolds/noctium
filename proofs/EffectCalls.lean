import examples.StandardEvents
import proofs.EffectCallDecides
import contracts.EffectCallCases
import contracts.EffectCallLedger
import contracts.EffectCallLists
import contracts.EffectCallReads
import contracts.EffectCallRecords
import contracts.EventAssertionRollback
import contracts.Issue43MapMembership
import contracts.NativeBlockTime
import contracts.NativeContractAddress
import contracts.NativeSet
import contracts.NestedMapSize

/-! The whole-call theorem on emitted entrypoints, one group for each family of effects. Each
theorem takes the bytes of the emitted file and the result of the executable check, which
`scripts/proofs/EffectCallReplay.lean` supplies. The kernel evaluates the source calls. Every
statement gives the single outcome that the circuit accepts for one list of arguments, or shows
that it accepts none. -/
namespace Noctium.EffectCalls

open Verification NativeRelation EffectCall
open OpenZeppelinPort.ConfidentialTokenNative (Coordinates)

/-- One registered entrypoint with the state that it runs against. -/
structure Operation where
  state : List StateDecl
  source : Entrypoint

def named (state : List StateDecl) (entries : List Entrypoint) (name : String) :
    Operation :=
  ⟨state, (entries.find? (·.name == name)).getD {name := "", circuit := {name := ""}}⟩

def transferOwner : Operation :=
  named EffectCallCases.state EffectCallCases.entrypoints "transferOwner"
def copyShare : Operation := named EffectCallCases.state EffectCallCases.entrypoints "copyShare"
def initOnce : Operation :=
  named Issue43MapMembership.state Issue43MapMembership.entrypoints "initOnce"
def updateSets : Operation := named NativeSet.state NativeSet.entrypoints "update"
def inspectSets : Operation := named NativeSet.state NativeSet.entrypoints "inspect"
def pauseThenAssert : Operation :=
  named EventAssertionRollback.state EventAssertionRollback.entrypoints "pauseThenAssert"
def logSpend : Operation :=
  named StandardEvents.Token.state StandardEvents.Token.entrypoints "logSpend"
def putFlag : Operation := named NestedMapSize.state NestedMapSize.entrypoints "put"
def dropFlag : Operation := named NestedMapSize.state NestedMapSize.entrypoints "dropKey"
def countFlags : Operation := named NestedMapSize.state NestedMapSize.entrypoints "count"
def spend : Operation := named EffectCallLedger.state EffectCallLedger.entrypoints "spend"

def vote : Operation := named EffectCallLedger.state EffectCallLedger.entrypoints "vote"

def enroll : Operation := named EffectCallLedger.state EffectCallLedger.entrypoints "enroll"

private def recordEntry (name : String) : Operation :=
  named EffectCallRecords.state EffectCallRecords.entrypoints name

def fileReceipt : Operation := recordEntry "file"
def reprice : Operation := recordEntry "reprice"
def withdraw : Operation := recordEntry "withdraw"
def storeReceipt : Operation := recordEntry "store"

private def listEntry (name : String) : Operation :=
  named EffectCallLists.state EffectCallLists.entrypoints name

def appendStep : Operation := listEntry "append"
def takeStep : Operation := listEntry "take"
def clearSteps : Operation := listEntry "clear"

private def readEntry (name : String) : Operation :=
  named EffectCallReads.state EffectCallReads.entrypoints name

def reviewReceipts : Operation := readEntry "review"
def searchArchive : Operation := readEntry "search"
def peekSteps : Operation := readEntry "peek"
def auditReserve : Operation := readEntry "audit"

def checkTime : Operation := named NativeBlockTime.state NativeBlockTime.entrypoints "checkTime"
def identify : Operation :=
  named NativeContractAddress.state NativeContractAddress.entrypoints "identify"

/-- None of these calls uses a hash or a curve. -/
def context : EvalContext where
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused"

private theorem lawful : Coordinates context := by
  intro x y p ok
  change Except.error _ = _ at ok
  cases ok

/-- For these arguments and this state, the bytes accept `expected` and nothing else. -/
def Decides (operation : Operation) (bytes : ArtifactBytes.Bytes) (state : LedgerState)
    (arguments : EvalEnv) (expected : Option Outcome) : Prop :=
  ∃ slots, encodeState operation.state state = some slots ∧ ∀ hash out,
    (Passes operation.source arguments out.streams ∧
      Accepted bytes context hash slots state.events out) ↔ expected = some out

def Checked (operation : Operation) (bytes : ArtifactBytes.Bytes) : Prop :=
  check operation.state operation.source bytes = _root_.Bool.true

variable {operation : Operation} {bytes : ArtifactBytes.Bytes}

/-- The kernel evaluates the source call to find the single outcome of the checked bytes. -/
theorem decided {state : LedgerState} {arguments : EvalEnv} {expected : Option Outcome}
    (checked : Checked operation bytes)
    (encoded : (encodeState operation.state state).isSome = _root_.Bool.true)
    (offered : offers operation.source.circuit.inputs arguments = _root_.Bool.true)
    (runs : outcome operation.state operation.source context state arguments = expected) :
    Decides operation bytes state arguments expected := by
  obtain ⟨slots, encoded⟩ := Option.isSome_iff_exists.mp encoded
  refine ⟨slots, encoded, fun hash out => ?_⟩
  rw [← runs]
  exact decides checked rfl lawful hash encoded offered

/-- Let the kernel evaluate the state, the arguments and the source call. -/
local macro "evaluate " checked:term : tactic =>
  `(tactic| exact decided $checked (by with_unfolding_all rfl) (by with_unfolding_all rfl)
      (by with_unfolding_all rfl))

/-- Arguments with one outcome accept no other transcript, state, log or returned value. -/
private theorem unique {state : LedgerState} {arguments : EvalEnv} {expected : Outcome}
    (decides : Decides operation bytes state arguments (some expected)) :
    ∃ slots, encodeState operation.state state = some slots ∧ ∀ hash out,
      Passes operation.source arguments out.streams → out ≠ expected →
        ¬ Accepted bytes context hash slots state.events out := by
  obtain ⟨slots, encoded, exact_⟩ := decides
  exact ⟨slots, encoded, fun hash out passes other accepted =>
    other (Option.some.inj ((exact_ hash out).mp ⟨passes, accepted⟩)).symm⟩

/-! ### Encoded values -/

/-- A Bytes32 value that ends in `n`. Its first limb is that last byte. -/
def digest (n : Nat) : Value := .bytes 32 (List.replicate 31 0 ++ [n])

def u64 (n : Nat) : Value := .uint (2 ^ 64 - 1) n

private def digestCell (n : Nat) : Cell := ⟨[scalar 32], [scalar n, zero]⟩

private def field (n : Nat) : Cell := ⟨[fieldTag], [scalar n]⟩

/-- A Boolean or an integer that takes this many bytes. -/
private def word (width n : Nat) : Cell := ⟨[scalar width], [scalar n]⟩

private def digestBytes (n : Nat) : List Scalar := List.replicate 31 zero ++ [scalar n]

private def event (kind : Nat) (payload : Cell) : Node :=
  .array [.cell ⟨[scalar 4], [one]⟩, .cell ⟨[one], [scalar kind]⟩, .cell payload]

private def noPayload : Cell := ⟨[zero], []⟩

private def fields (values : List Nat) : List Scalar := values.map scalar

set_option maxRecDepth 8192

/-! ### Fixed bytes: a Bytes32 cell, arguments, an event payload and a return -/

private def owned : LedgerState where
  cells := [("owner", digest 1)]
  maps := [("limits", [])]
  trees := [("shares", .map [(digest 4, .map [(.native 5, .scalar (u64 6))])])]

/-- The owner passes the assertion, the private successor is stored, and the earlier owner is
logged and returned. -/
theorem transfer_owner_accepts (checked : Checked transferOwner bytes) :
    Decides transferOwner bytes owned [("caller", digest 1), ("next", digest 2)] (some {
      streams := ⟨fields [1, 0, 1, 0], digestBytes 2⟩
      state := [.cell (digestCell 2), .map [],
        .map [(digestCell 4, .map [(field 5, .cell (word 8 6))])]]
      events := [event 0 (digestCell 1)]
      returned := fields [1, 0] }) := by
  evaluate checked

/-- Another caller is refused. -/
theorem transfer_owner_refuses (checked : Checked transferOwner bytes) :
    Decides transferOwner bytes owned [("caller", digest 3), ("next", digest 2)] none := by
  evaluate checked

/-! ### Member reads: scalar maps and nested maps -/

private def lookup (group account : Nat) (update : _root_.Bool) : EvalEnv :=
  [("group", digest group), ("account", .native account), ("update", .bool update)]

/-- The nested value is read, copied to a scalar map and returned with the group size. -/
theorem copy_share_writes (checked : Checked copyShare bytes) :
    Decides copyShare bytes owned (lookup 4 5 _root_.Bool.true) (some {
      streams := ⟨fields [4, 0, 5, 1, 1, 1, 6, 1], []⟩
      state := [.cell (digestCell 1), .map [(field 5, .cell (word 8 6))],
        .map [(digestCell 4, .map [(field 5, .cell (word 8 6))])]]
      events := []
      returned := fields [1, 6, 1] }) := by
  evaluate checked

/-- Without the condition the scalar map keeps its entries. -/
theorem copy_share_skips (checked : Checked copyShare bytes) :
    Decides copyShare bytes owned (lookup 4 5 _root_.Bool.false) (some {
      streams := ⟨fields [4, 0, 5, 0, 1, 1, 6, 1], []⟩
      state := [.cell (digestCell 1), .map [],
        .map [(digestCell 4, .map [(field 5, .cell (word 8 6))])]]
      events := []
      returned := fields [1, 6, 1] }) := by
  evaluate checked

/-- A missing outer key fails the assertion, and a missing inner key fails the read. -/
theorem copy_share_refuses (checked : Checked copyShare bytes) :
    Decides copyShare bytes owned (lookup 9 5 _root_.Bool.false) none ∧
      Decides copyShare bytes owned (lookup 4 9 _root_.Bool.false) none := by
  constructor <;> evaluate checked

private def balances (entries : List (Value × Value)) : LedgerState where
  maps := [("balances", entries)]

private def initArguments : EvalEnv := [("account", .native 7), ("proposed", .native 13)]

/-- An absent account receives its first balance. -/
theorem init_once_writes (checked : Checked initOnce bytes) :
    Decides initOnce bytes (balances []) initArguments (some {
      streams := ⟨fields [7, 13, 0], []⟩
      state := [.map [(field 7, .cell (field 13)), (field 8, .cell (field 99))]]
      events := []
      returned := [] }) := by
  evaluate checked

/-- A present account keeps its balance. -/
theorem init_once_keeps (checked : Checked initOnce bytes) :
    Decides initOnce bytes (balances [(.native 7, .native 5)]) initArguments (some {
      streams := ⟨fields [7, 13, 1], []⟩
      state := [.map [(field 8, .cell (field 99)), (field 7, .cell (field 5))]]
      events := []
      returned := [] }) := by
  evaluate checked

/-- A transcript that claims the present account is absent is refused, so the balance cannot be
replaced. -/
theorem init_once_refuses (checked : Checked initOnce bytes) :
    ∃ slots, encodeState initOnce.state (balances [(.native 7, .native 5)]) = some slots ∧
      ∀ hash state events returned, ¬ Accepted bytes context hash slots []
        ⟨⟨fields [7, 13, 0], []⟩, state, events, returned⟩ := by
  obtain ⟨slots, encoded, refused⟩ := unique (init_once_keeps checked)
  exact ⟨slots, encoded, fun hash state events returned =>
    refused hash _ ⟨rfl, [zero], rfl⟩ fun same =>
      absurd (show fields [7, 13, 0] = fields [7, 13, 1] from
        congrArg (fun out => out.streams.publicValues) same) (by decide)⟩

/-! ### Sets and nested sets -/

private def sets (registered : List Nat) (groups : List (Value × LedgerValue)) : LedgerState where
  trees := [("registered", .map (registered.map fun n => (digest n, .null))),
    ("groups", .map groups)]

private def setArguments (adding removing clearing : _root_.Bool) : EvalEnv :=
  [("bucket", .native 1), ("tag", digest 7), ("adding", .bool adding),
    ("removing", .bool removing), ("clearing", .bool clearing)]

/-- The tag joins the set and the new nested set. The later reads see both insertions. -/
theorem update_sets_inserts (checked : Checked updateSets bytes) :
    Decides updateSets bytes (sets [] [])
      (setArguments _root_.Bool.true _root_.Bool.false _root_.Bool.false) (some {
        streams := ⟨fields [1, 7, 0, 1, 0, 0, 0, 1, 1, 1, 1], []⟩
        state := [.map [(digestCell 7, .null)],
          .map [(field 1, .map [(digestCell 7, .null)])]]
        events := []
        returned := fields [1, 1, 1, 1, 0] }) := by
  evaluate checked

/-- The tag leaves both sets, and the other member stays. -/
theorem update_sets_removes (checked : Checked updateSets bytes) :
    Decides updateSets bytes (sets [3, 7] [(.native 1, .map [(digest 7, .null)])])
      (setArguments _root_.Bool.false _root_.Bool.true _root_.Bool.false) (some {
        streams := ⟨fields [1, 7, 0, 0, 1, 0, 1, 0, 0, 1, 0], []⟩
        state := [.map [(digestCell 3, .null)], .map [(field 1, .map [])]]
        events := []
        returned := fields [0, 0, 1, 0, 0] }) := by
  evaluate checked

/-- The conditional read of a missing nested set is refused. Skipping it consumes no transcript
value and returns false. -/
theorem inspect_sets_decides (checked : Checked inspectSets bytes) :
    Decides inspectSets bytes (sets [] [])
        [("bucket", .native 1), ("enabled", .bool _root_.Bool.true)] none ∧
      Decides inspectSets bytes (sets [] [])
        [("bucket", .native 1), ("enabled", .bool _root_.Bool.false)] (some {
          streams := ⟨fields [0, 1, 1], fields [1]⟩
          state := [.map [], .map []]
          events := []
          returned := fields [1, 1, 0] }) := by
  constructor <;> evaluate checked

/-! ### Events -/

private def counted : LedgerState where
  cells := [("count", .uint 255 0)]

/-- Both events are logged in source order around the assertion. A false argument is refused,
whatever state or log the outcome claims. -/
theorem pause_then_assert_decides (checked : Checked pauseThenAssert bytes) :
    Decides pauseThenAssert bytes counted [("allowed", .bool _root_.Bool.true)] (some {
        streams := ⟨fields [1], []⟩
        state := [.cell (word 1 1)]
        events := [event 8 noPayload, event 9 noPayload]
        returned := [] }) ∧
      Decides pauseThenAssert bytes counted [("allowed", .bool _root_.Bool.false)] none := by
  constructor <;> evaluate checked

private def spendArguments (active : _root_.Bool) : EvalEnv :=
  [("active", .bool active), ("nullifier", digest 9)]

/-- The private nullifier is logged between the two other events when the condition holds. -/
theorem log_spend_decides (checked : Checked logSpend bytes) :
    Decides logSpend bytes {} (spendArguments _root_.Bool.true) (some {
        streams := ⟨fields [1], digestBytes 9⟩
        state := []
        events := [event 8 noPayload, event 0 (digestCell 9), event 9 noPayload]
        returned := [] }) ∧
      Decides logSpend bytes {} (spendArguments _root_.Bool.false) (some {
        streams := ⟨fields [0], digestBytes 9⟩
        state := []
        events := [event 8 noPayload, event 9 noPayload]
        returned := [] }) := by
  constructor <;> evaluate checked

/-- A log with another payload is refused. -/
theorem log_spend_refuses (checked : Checked logSpend bytes) (hash : Hash)
    (state : List Node) (returned : List Scalar) :
    ¬ Accepted bytes context hash [] [] ⟨⟨fields [1], digestBytes 9⟩, state,
      [event 8 noPayload, event 0 (digestCell 8), event 9 noPayload], returned⟩ := by
  obtain ⟨slots, encoded, refused⟩ := unique (log_spend_decides checked).1
  cases encoded
  refine refused hash _ ⟨rfl, [], rfl⟩ fun same => ?_
  have logs := congrArg Outcome.events same
  simp only [event, digestCell, List.cons.injEq, Node.array.injEq, Node.cell.injEq,
    Cell.mk.injEq, true_and, and_true] at logs
  exact absurd logs (by decide)

/-! ### Nested maps -/

private def flags (entries : List (Value × LedgerValue)) : LedgerState where
  trees := [("flags", .map entries)]

private def flagArguments : EvalEnv :=
  [("owner", digest 4), ("key", .native 5), ("value", .bool _root_.Bool.true)]

/-- A nested insertion changes one inner map. It is refused when the outer key is missing. -/
theorem put_flag_decides (checked : Checked putFlag bytes) :
    Decides putFlag bytes (flags [(digest 4, .map []), (digest 6, .map [])]) flagArguments
      (some {
        streams := ⟨fields [4, 0, 5, 1], []⟩
        state := [.map [(digestCell 4, .map [(field 5, .cell (word 1 1))]),
          (digestCell 6, .map [])]]
        events := []
        returned := [] }) ∧
      Decides putFlag bytes (flags []) flagArguments none := by
  constructor <;> evaluate checked

/-- A nested removal deletes one inner entry. It is refused when the outer key is missing. -/
theorem drop_flag_decides (checked : Checked dropFlag bytes) :
    Decides dropFlag bytes
      (flags [(digest 4, .map [(.native 5, .scalar (.bool _root_.Bool.true))])])
      [("owner", digest 4), ("key", .native 5)] (some {
        streams := ⟨fields [4, 0, 5], []⟩
        state := [.map [(digestCell 4, .map [])]]
        events := []
        returned := [] }) ∧
      Decides dropFlag bytes (flags []) [("owner", digest 4), ("key", .native 5)] none := by
  constructor <;> evaluate checked

/-- The conditional size of a missing inner map is refused. Skipping it consumes no transcript
value and returns zero. -/
theorem count_flags_decides (checked : Checked countFlags bytes) :
    Decides countFlags bytes (flags [])
        [("owner", digest 4), ("active", .bool _root_.Bool.true)] none ∧
      Decides countFlags bytes (flags [])
        [("owner", digest 4), ("active", .bool _root_.Bool.false)] (some {
          streams := ⟨fields [4, 0, 0], []⟩
          state := [.map []]
          events := []
          returned := fields [0] }) := by
  constructor <;> evaluate checked

/-! ### Counters -/

private def ledger (total : Nat) (votes : List (Value × Value)) : LedgerState where
  cells := [("chair", digest 1)]
  maps := [("votes", votes)]
  trees := [("total", .scalar (u64 total))]

private def total (n : Nat) : LedgerState := ledger n []

private def count (n : Nat) : Node := .cell (countCell n)

private def spendInputs (limit amount : Nat) (refund : _root_.Bool) : EvalEnv :=
  [("limit", u64 limit), ("amount", .uint (2 ^ 16 - 1) amount), ("refund", .bool refund)]

/-- The total stays below the limit before it grows by a private amount. The conditional refund
takes two back. -/
theorem spend_accepts (checked : Checked spend bytes) :
    Decides spend bytes (total 10) (spendInputs 20 7 _root_.Bool.true) (some {
        streams := ⟨fields [20, 1, 1, 15], fields [7]⟩
        state := [count 15, .cell (digestCell 1), .map []]
        events := []
        returned := fields [15] }) ∧
      Decides spend bytes (total 10) (spendInputs 20 7 _root_.Bool.false) (some {
        streams := ⟨fields [20, 0, 1, 17], fields [7]⟩
        state := [count 17, .cell (digestCell 1), .map []]
        events := []
        returned := fields [17] }) := by
  constructor <;> evaluate checked

/-- A total at the limit, an increment past 64 bits and a refund below zero are all refused. -/
theorem spend_refuses (checked : Checked spend bytes) :
    Decides spend bytes (total 20) (spendInputs 20 7 _root_.Bool.false) none ∧
      Decides spend bytes (total (2 ^ 64 - 2)) (spendInputs (2 ^ 64 - 1) 2 _root_.Bool.false)
        none ∧
      Decides spend bytes (total 0) (spendInputs 20 1 _root_.Bool.true) none := by
  refine ⟨?_, ?_, ?_⟩ <;> evaluate checked

/-! ### Conditional effects whose operands need their own rows -/

private def ballot (active : _root_.Bool) (round weight : Nat) : EvalEnv :=
  [("active", .bool active), ("support", .bool _root_.Bool.true),
    ("round", .uint (2 ^ 16 - 1) round), ("weight", .uint (2 ^ 16 - 1) weight)]

/-- An active call reads the chair, checks the round and stores the narrowed weight. -/
theorem vote_accepts (checked : Checked vote bytes) :
    Decides vote bytes (total 0) (ballot _root_.Bool.true 3 200) (some {
      streams := ⟨fields [1, 1, 3, 1, 0], fields [200]⟩
      state := [count 0, .cell (digestCell 1), .map [(word 1 1, .cell (word 1 200))]]
      events := []
      returned := fields [1, 0] }) := by
  evaluate checked

/-- An inactive call changes nothing, although its round is wrong and its weight does not fit
eight bits. The read consumes no transcript value and returns zero bytes. -/
theorem vote_skips (checked : Checked vote bytes) :
    Decides vote bytes (total 0) (ballot _root_.Bool.false 4 300) (some {
      streams := ⟨fields [0, 1, 4], fields [300]⟩
      state := [count 0, .cell (digestCell 1), .map []]
      events := []
      returned := fields [0, 0] }) := by
  evaluate checked

/-- An active call with that round or that weight is refused. -/
theorem vote_refuses (checked : Checked vote bytes) :
    Decides vote bytes (total 0) (ballot _root_.Bool.true 4 200) none ∧
      Decides vote bytes (total 0) (ballot _root_.Bool.true 3 300) none := by
  constructor <;> evaluate checked

/-- A side without a vote gets one, and then the other side loses its vote. The transcript shows
the counter and then both absent keys. -/
theorem enroll_accepts (checked : Checked enroll bytes) :
    Decides enroll bytes (ledger 6 [(.bool _root_.Bool.false, .uint 255 9)])
      (ballot _root_.Bool.false 3 200) (some {
        streams := ⟨fields [0, 1, 3, 6, 0, 0], fields [200]⟩
        state := [count 6, .cell (digestCell 1), .map [(word 1 1, .cell (word 1 1))]]
        events := []
        returned := fields [6] }) := by
  evaluate checked

/-- A side with a vote is refused, whatever its stored value is. -/
theorem enroll_refuses (checked : Checked enroll bytes) :
    Decides enroll bytes (ledger 6 [(.bool _root_.Bool.true, .uint 255 0)])
      (ballot _root_.Bool.true 3 200) none := by
  evaluate checked

/-! ### Records: map keys, map values, set members and cells -/

private def memo (amount : Nat) : Value := .record [(.bool, [1]), (.uint (2 ^ 16 - 1), [amount])]

private def memoCell (amount : Nat) : Cell := ⟨[one, scalar 2], [one, scalar amount]⟩

private def receipt (owner : Nat) (kept : _root_.Bool) : LedgerValue :=
  .composite (.structure "EffectCallRecords.Receipt") [digest owner, .bool kept]

private def receiptCell (owner kept : Nat) : Cell :=
  ⟨[scalar 32, one], [scalar owner, zero, scalar kept]⟩

/-- No entrypoint changes this coin. -/
private def coin : LedgerValue := .composite (.structure "EffectCallRecords.Coin")
  [digest 1, digest 2, .uint (2 ^ 128 - 1) 3, u64 4]

private def coinCell : Cell := ⟨[scalar 32, scalar 32, scalar 16, scalar 8],
  [one, zero, scalar 2, zero, scalar 3, scalar 4]⟩

/-- The records of the contract with one price list, whose owner is 4. -/
private def records (prices : List (Value × LedgerValue)) (seen : List Nat)
    (archive : List (Value × LedgerValue)) : LedgerState where
  trees := [("receipts", .map []), ("prices", .map [(digest 4, .map prices)]),
    ("seen", .map (seen.map fun n => (memo n, .null))), ("archive", .map archive),
    ("latest", .composite (.structure "EffectCallRecords.Memo")
      [.bool _root_.Bool.true, .uint (2 ^ 16 - 1) 1]), ("reserve", coin)]

private def recordSlots (receipts prices seen archive : List (Cell × Node)) (latest : Nat) :
    List Node :=
  [.map receipts, .map [(digestCell 4, .map prices)], .map seen, .map archive,
    .cell (memoCell latest), .cell coinCell]

private def filing (owner amount : Nat) (keep : _root_.Bool) : EvalEnv :=
  [("owner", digest owner), ("active", .bool _root_.Bool.true),
    ("amount", .uint (2 ^ 16 - 1) amount), ("keep", .bool keep)]

private def pricing (owner amount price : Nat) : EvalEnv :=
  [("owner", digest owner), ("active", .bool _root_.Bool.true),
    ("amount", .uint (2 ^ 16 - 1) amount), ("price", .uint (2 ^ 16 - 1) price)]

/-- A record is stored under a record key with a private field. The set gains the same key only
when the condition holds. -/
theorem file_receipt_decides (checked : Checked fileReceipt bytes) :
    Decides fileReceipt bytes (records [] [3] []) (filing 4 9 _root_.Bool.true) (some {
        streams := ⟨fields [4, 0, 1, 1, 1], fields [9]⟩
        state := recordSlots [(memoCell 9, .cell (receiptCell 4 1))] []
          [(memoCell 9, .null), (memoCell 3, .null)] [] 1
        events := []
        returned := fields [1] }) ∧
      Decides fileReceipt bytes (records [] [3] []) (filing 4 9 _root_.Bool.false) (some {
        streams := ⟨fields [4, 0, 1, 0, 0], fields [9]⟩
        state := recordSlots [(memoCell 9, .cell (receiptCell 4 0))] []
          [(memoCell 3, .null)] [] 1
        events := []
        returned := fields [0] }) := by
  constructor <;> evaluate checked

/-- A known price is read and replaced. -/
theorem reprice_accepts (checked : Checked reprice bytes) :
    Decides reprice bytes (records [(memo 9, .scalar (.uint (2 ^ 16 - 1) 5))] [] [])
      (pricing 4 9 6) (some {
        streams := ⟨fields [4, 0, 1, 9, 6, 1, 5], []⟩
        state := recordSlots [] [(memoCell 9, .cell (word 2 6))] [] [] 1
        events := []
        returned := fields [5] }) := by
  evaluate checked

/-- A record key that differs in one field and an unknown owner are both refused. -/
theorem reprice_refuses (checked : Checked reprice bytes) :
    Decides reprice bytes (records [(memo 9, .scalar (.uint (2 ^ 16 - 1) 5))] [] [])
        (pricing 4 8 6) none ∧
      Decides reprice bytes (records [(memo 9, .scalar (.uint (2 ^ 16 - 1) 5))] [] [])
        (pricing 3 9 6) none := by
  constructor <;> evaluate checked

/-- The price leaves its map, and the key leaves the set. An unknown owner is refused. -/
theorem withdraw_decides (checked : Checked withdraw bytes) :
    Decides withdraw bytes (records [(memo 9, .scalar (.uint (2 ^ 16 - 1) 5))] [3, 9] [])
        (filing 4 9 _root_.Bool.true) (some {
          streams := ⟨fields [4, 0, 1, 1], fields [9]⟩
          state := recordSlots [] [] [(memoCell 3, .null)] [] 1
          events := []
          returned := [] }) ∧
      Decides withdraw bytes (records [] [] []) (filing 3 9 _root_.Bool.true) none := by
  constructor <;> evaluate checked

/-- A record is stored in a nested map and another in a cell. The call is refused when the outer
key is missing. -/
theorem store_receipt_decides (checked : Checked storeReceipt bytes) :
    Decides storeReceipt bytes (records [] [] [(digest 4, .map [(.native 7, receipt 1
        _root_.Bool.false)])]) (filing 4 9 _root_.Bool.true) (some {
          streams := ⟨fields [4, 0, 1, 1], fields [9]⟩
          state := recordSlots [] [] []
            [(digestCell 4, .map [(field 7, .cell (receiptCell 4 1))])] 9
          events := []
          returned := [] }) ∧
      Decides storeReceipt bytes (records [] [] []) (filing 4 9 _root_.Bool.true) none := by
  constructor <;> evaluate checked

/-! ### Lists: a list of records in a slot and lists of integers in a map -/

private def memoValues (amount : Nat) : List Value :=
  [.bool _root_.Bool.true, .uint (2 ^ 16 - 1) amount]

/-- The history and one queue, whose owner is 4. -/
private def queues (history queue : List Nat) : LedgerState where
  trees := [("history", .list (history.map memoValues)),
    ("queues", .map [(digest 4, .list (queue.map fun n => [.uint 255 n]))])]

private def noList : Node := .array [.null, .null, count 0]

private def link (head : Cell) (tail : Node) (length : Nat) : Node :=
  .array [.cell head, tail, count length]

private def queueSlots (history queue : Node) : List Node :=
  [history, .map [(digestCell 4, queue)]]

private def queueing (owner amount : Nat) (active : _root_.Bool) : EvalEnv :=
  [("owner", digest owner), ("active", .bool active), ("amount", .uint (2 ^ 16 - 1) amount)]

/-- A record goes before the history and an integer before the queue of an owner. The transcript
shows the new length of the history. -/
theorem append_step_accepts (checked : Checked appendStep bytes) :
    Decides appendStep bytes (queues [5] []) (queueing 4 9 _root_.Bool.true) (some {
      streams := ⟨fields [4, 0, 1, 2], fields [9]⟩
      state := queueSlots (link (memoCell 9) (link (memoCell 5) noList 1) 2)
        (link (word 1 9) noList 1)
      events := []
      returned := fields [2] }) := by
  evaluate checked

/-- An inactive call needs no queue, and its amount need not fit eight bits. -/
theorem append_step_skips (checked : Checked appendStep bytes) :
    Decides appendStep bytes (queues [] [6]) (queueing 3 300 _root_.Bool.false) (some {
        streams := ⟨fields [3, 0, 0, 1], fields [300]⟩
        state := queueSlots (link ⟨[one, scalar 2], [zero, scalar 300]⟩ noList 1)
          (link (word 1 6) noList 1)
        events := []
        returned := fields [1] }) := by
  evaluate checked

/-- An active call for an owner without a queue or with that amount is refused. -/
theorem append_step_refuses (checked : Checked appendStep bytes) :
    Decides appendStep bytes (queues [] []) (queueing 3 9 _root_.Bool.true) none ∧
      Decides appendStep bytes (queues [] []) (queueing 4 300 _root_.Bool.true) none := by
  constructor <;> evaluate checked

/-- A pop keeps the rest of the queue. A pop of the empty history leaves it empty. -/
theorem take_step_accepts (checked : Checked takeStep bytes) :
    Decides takeStep bytes (queues [] [7, 6]) (queueing 4 9 _root_.Bool.true) (some {
        streams := ⟨fields [4, 0, 1, 1], fields [9]⟩
        state := queueSlots noList (link (word 1 6) noList 1)
        events := []
        returned := fields [1] }) ∧
      Decides takeStep bytes (queues [5] []) (queueing 4 9 _root_.Bool.false) (some {
        streams := ⟨fields [4, 0, 0, 0], fields [9]⟩
        state := queueSlots (link (memoCell 5) noList 1) noList
        events := []
        returned := fields [0] }) := by
  constructor <;> evaluate checked

/-- A pop needs a queue for the owner, although the queue may be empty. -/
theorem take_step_refuses (checked : Checked takeStep bytes) :
    Decides takeStep bytes (queues [5] []) (queueing 3 9 _root_.Bool.false) none := by
  evaluate checked

/-- A reset stores an empty list, also under a key that is new. -/
theorem clear_steps_decides (checked : Checked clearSteps bytes) :
    Decides clearSteps bytes (queues [5] [7, 6]) (queueing 4 9 _root_.Bool.false) (some {
        streams := ⟨fields [4, 0, 0], fields [9]⟩
        state := queueSlots (link (memoCell 5) noList 1) noList
        events := []
        returned := [] }) ∧
      Decides clearSteps bytes (queues [5] []) (queueing 3 9 _root_.Bool.true) (some {
        streams := ⟨fields [3, 0, 1], fields [9]⟩
        state := [noList, .map [(digestCell 3, noList), (digestCell 4, noList)]]
        events := []
        returned := [] }) := by
  constructor <;> evaluate checked

/-! ### Reads that bind every field of a record -/

private def readReceipt (owner : Nat) (kept : _root_.Bool) : LedgerValue :=
  .composite (.structure "EffectCallReads.Receipt") [digest owner, .bool kept]

/-- The same coin as above, under the name that this contract gives it. -/
private def reserve : LedgerValue := .composite (.structure "EffectCallReads.Coin")
  [digest 1, digest 2, .uint (2 ^ 128 - 1) 3, u64 4]

/-- The latest receipt belongs to owner 2. Owner 4 has one receipt and one queue. The archive has
the receipt of owner 5 under the amount 9. -/
private def filed (history queue : List Nat) (audited : List (Value × Value) := []) :
    LedgerState where
  trees := [("latest", readReceipt 2 _root_.Bool.true),
    ("receipts", .map [(digest 4, readReceipt 6 _root_.Bool.true)]),
    ("archive", .map [(memo 9, readReceipt 5 _root_.Bool.true)]),
    ("history", .list (history.map memoValues)),
    ("queues", .map [(digest 4, .list (queue.map memoValues))]), ("reserve", reserve)]
  maps := [("audited", audited)]

private def filedSlots (receipts : List (Cell × Node)) (history queue : Node)
    (audited : List (Cell × Node) := []) : List Node :=
  [.cell (receiptCell 2 1), .map receipts, .map [(memoCell 9, .cell (receiptCell 5 1))], history,
    .map [(digestCell 4, queue)], .cell coinCell, .map audited]

private def oneReceipt : List (Cell × Node) := [(digestCell 4, .cell (receiptCell 6 1))]

/-- Both receipts are read. An inactive read binds zeros, also when its owner has no receipt. -/
theorem review_receipts_accepts (checked : Checked reviewReceipts bytes) :
    Decides reviewReceipts bytes (filed [] []) (queueing 4 9 _root_.Bool.true) (some {
        streams := ⟨fields [4, 0, 1, 2, 0, 1, 6, 0, 1], fields [9]⟩
        state := filedSlots oneReceipt noList noList
        events := []
        returned := fields [1, 1, 6, 0] }) ∧
      Decides reviewReceipts bytes (filed [] []) (queueing 3 9 _root_.Bool.false) (some {
        streams := ⟨fields [3, 0, 0, 2, 0, 1], fields [9]⟩
        state := filedSlots oneReceipt noList noList
        events := []
        returned := fields [1, 0, 0, 0] }) := by
  constructor <;> evaluate checked

/-- An active read for an owner without a receipt is refused. -/
theorem review_receipts_refuses (checked : Checked reviewReceipts bytes) :
    Decides reviewReceipts bytes (filed [] []) (queueing 3 9 _root_.Bool.true) none := by
  evaluate checked

/-- A receipt under a record key replaces the one of the caller. An amount without a receipt is
refused. -/
theorem search_archive_decides (checked : Checked searchArchive bytes) :
    Decides searchArchive bytes (filed [] []) (queueing 4 9 _root_.Bool.true) (some {
        streams := ⟨fields [4, 0, 1, 5, 0, 1], fields [9]⟩
        state := filedSlots [(digestCell 4, .cell (receiptCell 5 1))] noList noList
        events := []
        returned := fields [1] }) ∧
      Decides searchArchive bytes (filed [] []) (queueing 4 8 _root_.Bool.true) none := by
  constructor <;> evaluate checked

/-- The head is the entry that the last push added. A later condition can use its fields. -/
theorem peek_steps_accepts (checked : Checked peekSteps bytes) :
    Decides peekSteps bytes (filed [7, 5] [3, 2]) (queueing 4 9 _root_.Bool.true) (some {
        streams := ⟨fields [4, 0, 1, 1, 7, 1, 3], fields [9]⟩
        state := filedSlots oneReceipt (link (memoCell 5) noList 1)
          (link (memoCell 3) (link (memoCell 2) noList 1) 2)
        events := []
        returned := fields [7, 3] }) ∧
      Decides peekSteps bytes (filed [7] []) (queueing 3 9 _root_.Bool.false) (some {
        streams := ⟨fields [3, 0, 0, 1, 7], fields [9]⟩
        state := filedSlots oneReceipt noList noList
        events := []
        returned := fields [7, 0] }) := by
  constructor <;> evaluate checked

/-- The head of an empty history or queue is refused, as is a queue that does not exist. -/
theorem peek_steps_refuses (checked : Checked peekSteps bytes) :
    Decides peekSteps bytes (filed [] [3]) (queueing 4 9 _root_.Bool.true) none ∧
      Decides peekSteps bytes (filed [7] []) (queueing 4 9 _root_.Bool.true) none ∧
      Decides peekSteps bytes (filed [7] [3]) (queueing 3 9 _root_.Bool.true) none := by
  refine ⟨?_, ?_, ?_⟩ <;> evaluate checked

/-- A stored coin is read in the layout that its cell has. The key that must be absent takes one
more transcript value. An owner whose key exists is refused. -/
theorem audit_reserve_decides (checked : Checked auditReserve bytes) :
    Decides auditReserve bytes (filed [] []) (queueing 4 9 _root_.Bool.true) (some {
        streams := ⟨fields [4, 0, 1, 1, 0, 2, 0, 3, 4, 0], fields [9]⟩
        state := filedSlots oneReceipt noList noList [(digestCell 4, .cell (word 1 1))]
        events := []
        returned := fields [3] }) ∧
      Decides auditReserve bytes (filed [] [] [(digest 4, .bool _root_.Bool.false)])
        (queueing 4 9 _root_.Bool.true) none := by
  constructor <;> evaluate checked

/-! ### The query context: the block time and the contract address -/

/-- The context of a call to the contract with address `address` at `time` seconds. -/
def scene (time address : Option Nat) : EvalContext :=
  { context with
    blockTimeSeconds := time
    ownContractAddress := address.map (List.replicate 31 0 ++ [·]) }

private theorem scene_lawful (time address : Option Nat) : Coordinates (scene time address) := by
  intro x y p ok
  change Except.error _ = _ at ok
  cases ok

/-- The items that onchain-runtime/src/context.rs puts below the contract state, with no
communication index, balance or caller. Null stands for a missing time or address. -/
def stackBelow (time address : Option Nat) : List (_root_.Bool × Node) :=
  [(_root_.Bool.false, .array (List.replicate 9 (.map []))),
    (_root_.Bool.false, .array [address.elim .null fun a => .cell (digestCell a), .map [],
      time.elim .null count, .cell ⟨[scalar 4], [zero]⟩, .cell (digestCell 0), .map [], .null,
      time.elim .null count])]

/-- For these arguments, state and context, the bytes accept `expected` and nothing else, above
any lower stack that holds this time and address. -/
def DecidesIn (operation : Operation) (bytes : ArtifactBytes.Bytes)
    (time address : Option Nat)
    (state : LedgerState) (arguments : EvalEnv) (expected : Option Outcome) : Prop :=
  Surrounds (scene time address) (stackBelow time address) ∧
    ∃ slots, encodeState operation.state state = some slots ∧ ∀ below hash out,
      Surrounds (scene time address) below →
      ((Passes operation.source arguments out.streams ∧
        AcceptedIn bytes (scene time address) hash below slots state.events out) ↔
          expected = some out)

def CheckedIn (operation : Operation) (bytes : ArtifactBytes.Bytes) : Prop :=
  checkIn operation.state operation.source bytes = _root_.Bool.true

private theorem decided_in {time address : Option Nat} {state : LedgerState} {arguments : EvalEnv}
    {expected : Option Outcome} (checked : CheckedIn operation bytes)
    (real : Surrounds (scene time address) (stackBelow time address))
    (encoded : (encodeState operation.state state).isSome = _root_.Bool.true)
    (offered : offers operation.source.circuit.inputs arguments = _root_.Bool.true)
    (runs : outcome operation.state operation.source (scene time address) state arguments =
      expected) : DecidesIn operation bytes time address state arguments expected := by
  obtain ⟨slots, encoded⟩ := Option.isSome_iff_exists.mp encoded
  refine ⟨real, slots, encoded, fun below hash out surrounds => ?_⟩
  rw [← runs]
  exact decides_in checked rfl (scene_lawful time address) hash surrounds encoded offered

local macro "evaluate_in " checked:term : tactic =>
  `(tactic| exact decided_in $checked ⟨_, _, _, _, rfl, by with_unfolding_all rfl,
      by with_unfolding_all rfl⟩ (by with_unfolding_all rfl) (by with_unfolding_all rfl)
      (by with_unfolding_all rfl))

/-- One second before the cutoff the four comparisons return true, false, false and true. The
last two read the transcript of the first two and invert it. -/
theorem check_time_before (checked : CheckedIn checkTime bytes) :
    DecidesIn checkTime bytes (some 9) (some 7) {}
      [("cutoff", u64 10), ("enabled", .bool _root_.Bool.true)]
      (some {
        streams := ⟨fields [10, 1, 1, 0, 1, 0], []⟩
        state := []
        events := []
        returned := fields [1, 0, 0, 1] }) := by
  evaluate_in checked

/-- At the cutoff both strict comparisons are false. -/
theorem check_time_at (checked : CheckedIn checkTime bytes) :
    DecidesIn checkTime bytes (some 10) (some 7) {}
      [("cutoff", u64 10), ("enabled", .bool _root_.Bool.true)]
      (some {
        streams := ⟨fields [10, 1, 0, 0, 0, 0], []⟩
        state := []
        events := []
        returned := fields [0, 0, 1, 1] }) := by
  evaluate_in checked

/-- An enabled call without a block time is refused. A disabled call does not need one. -/
theorem check_time_missing (checked : CheckedIn checkTime bytes) :
    DecidesIn checkTime bytes none (some 7) {}
        [("cutoff", u64 10), ("enabled", .bool _root_.Bool.true)] none ∧
      DecidesIn checkTime bytes none (some 7) {}
        [("cutoff", u64 10), ("enabled", .bool _root_.Bool.false)] (some {
          streams := ⟨fields [10, 0], []⟩
          state := []
          events := []
          returned := fields [0, 0, 0, 0] }) := by
  constructor <;> evaluate_in checked

/-- An enabled call without a contract address is refused. -/
theorem identify_missing (checked : CheckedIn identify bytes) :
    DecidesIn identify bytes (some 9) none { cells := [("lastAddress", digest 1)] }
      [("enabled", .bool _root_.Bool.true)] none := by
  evaluate_in checked

/-- An enabled call stores and returns the address of the contract. A disabled call returns zero
bytes. -/
theorem identify_decides (checked : CheckedIn identify bytes) :
    DecidesIn identify bytes (some 9) (some 7) { cells := [("lastAddress", digest 1)] }
        [("enabled", .bool _root_.Bool.true)] (some {
          streams := ⟨fields [1, 7, 0], []⟩
          state := [.cell (digestCell 7)]
          events := []
          returned := fields [7, 0] }) ∧
      DecidesIn identify bytes (some 9) (some 7) { cells := [("lastAddress", digest 1)] }
        [("enabled", .bool _root_.Bool.false)] (some {
          streams := ⟨fields [0], []⟩
          state := [.cell (digestCell 1)]
          events := []
          returned := fields [0, 0] }) := by
  constructor <;> evaluate_in checked

end Noctium.EffectCalls
