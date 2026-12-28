import proofs.EffectCalls
import proofs.HelperCalls
import contracts.HelperLowering
import contracts.NativeHelperBranches

/-! Emitted entrypoints with conditions, and two compiled helpers. `raiseLimit` states a conjunction
directly. `moveLimit` writes a key and a value that can fail while its condition is false. `update`
guards a helper assertion and a ledger write. `settle` compares records, and each arm of its branch
casts and writes. `transfer` calls nested helpers and has no branch. The kernel evaluates the calls
of `raiseLimit` and `moveLimit`. It cannot unfold the helper compiler, so
`scripts/proofs/EffectCallReplay.lean` runs the calls of the other three. -/
namespace Noctium.BooleanCalls

open Verification NativeRelation EffectCall EffectCalls
open HelperCertificate (inspect named shape)
open HelperLowering (Vault compiled program)
open OpenZeppelinPort.ConfidentialTokenNative (Coordinates)

def raiseLimit : Operation :=
  EffectCalls.named EffectCallCases.state EffectCallCases.entrypoints "raiseLimit"
def moveLimit : Operation :=
  EffectCalls.named EffectCallCases.state EffectCallCases.entrypoints "moveLimit"
def settle : Operation := ⟨Vault.state, compiled "settle"⟩
def transfer : Operation := ⟨Vault.state, compiled "transfer"⟩
def update : Operation := ⟨NativeHelperBranches.state,
  (NativeHelperBranches.entrypoints.find? (·.name == "update")).getD
    {name := "", circuit := {name := ""}}⟩

variable {bytes : ArtifactBytes.Bytes}

/-- The emitted circuit of a `Vault` helper that passes both checks accepts exactly the finished
runs of that helper, for any hash function. The replay checks the files of `transfer`, `batch`
and `settle`. -/
theorem vault_follows {name : String} {left : Nat}
    (checked : Checked ⟨Vault.state, compiled name⟩ bytes)
    (lowered : inspect program name (compiled name) = .ok left)
    {ctx : EvalContext} (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx)
    (hash : Hash) {env : EvalEnv} {state : LedgerState} {slots after events : List Node}
    {returned : List Scalar} (encoded : encodeState Vault.state state = some slots)
    (offered : offers (compiled name).circuit.inputs env = _root_.Bool.true) :
    (∃ streams, Passes (compiled name) env streams ∧
        Accepted bytes ctx hash slots state.events ⟨streams, after, events, returned⟩) ↔
      ∃ value next,
        HelperSource.run program name ctx.poseidon2 env state = .ok (value, next) ∧
        encodeState Vault.state next = some after ∧ events = next.events.map eventNode ∧
        returned = (named (shape (compiled name).returns) value.leaves).flatMap
          fun r => valueFields r.2 :=
  HelperCalls.bytes_follow_helper lowered checked modulus law hash encoded offered

local macro "evaluate " checked:term : tactic =>
  `(tactic| exact decided $checked (by with_unfolding_all rfl) (by with_unfolding_all rfl)
      (by with_unfolding_all rfl))

private def field (n : Nat) : Cell := ⟨[fieldTag], [scalar n]⟩

private def fields (values : List Nat) : List Scalar := values.map scalar

set_option maxRecDepth 8192

private def limited : LedgerState where
  cells := [("owner", digest 1)]
  maps := [("limits", [(.native 7, u64 5)])]
  trees := [("shares", .map [])]

private def raising (approved urgent : _root_.Bool) : EvalEnv :=
  [("account", .native 7), ("amount", u64 9), ("approved", .bool approved),
    ("urgent", .bool urgent)]

private def owned (limit : Nat) : List Node :=
  [.cell ⟨[scalar 32], [one, zero]⟩, .map [(field 7, .cell ⟨[scalar 8], [scalar limit]⟩)],
    .map []]

/-- Both conditions hold, so the limit is replaced. -/
theorem raise_limit_writes (checked : Checked raiseLimit bytes) :
    Decides raiseLimit bytes limited (raising _root_.Bool.true _root_.Bool.true) (some {
      streams := ⟨fields [7, 9, 1, 1], []⟩
      state := owned 9
      events := []
      returned := fields [1] }) := by
  evaluate checked

/-- One condition is not enough. The circuit accepts only the call that keeps the limit. -/
theorem raise_limit_skips (checked : Checked raiseLimit bytes) :
    Decides raiseLimit bytes limited (raising _root_.Bool.true _root_.Bool.false) (some {
        streams := ⟨fields [7, 9, 1, 0], []⟩
        state := owned 5
        events := []
        returned := fields [0] }) ∧
      Decides raiseLimit bytes limited (raising _root_.Bool.false _root_.Bool.true) (some {
        streams := ⟨fields [7, 9, 0, 1], []⟩
        state := owned 5
        events := []
        returned := fields [0] }) := by
  constructor <;> evaluate checked

/-- With one condition the circuit refuses every transcript that writes the new limit. -/
theorem raise_limit_refuses (checked : Checked raiseLimit bytes) (hash : Hash)
    (streams : InputStreams) (events : List Node) (returned : List Scalar)
    (carried : Passes raiseLimit.source (raising _root_.Bool.true _root_.Bool.false) streams) :
    ¬ Accepted bytes context hash (owned 5) [] ⟨streams, owned 9, events, returned⟩ := by
  obtain ⟨slots, encoded, only⟩ := (raise_limit_skips checked).1
  cases (show encodeState raiseLimit.state limited = some (owned 5) by
    with_unfolding_all rfl).symm.trans encoded
  intro accepted
  have same := (only hash ⟨streams, owned 9, events, returned⟩).mp ⟨carried, accepted⟩
  have states : owned 5 = owned 9 := congrArg Outcome.state (Option.some.inj same)
  simp only [owned, field, List.cons.injEq, Node.map.injEq, Prod.mk.injEq, Node.cell.injEq,
    Cell.mk.injEq, and_true, true_and] at states
  exact absurd states (by decide)

private def moving (amount fee : Nat) (charged : _root_.Bool) : EvalEnv :=
  [("amount", u64 amount), ("fee", u64 fee), ("charged", .bool charged)]

/-- The key 9 - 2 and the value 9 + 2 are both in range. -/
theorem move_limit_writes (checked : Checked moveLimit bytes) :
    Decides moveLimit bytes limited (moving 9 2 _root_.Bool.true) (some {
      streams := ⟨fields [9, 2, 1], []⟩
      state := owned 11
      events := []
      returned := fields [1] }) := by
  evaluate checked

/-- The key 2 - 9 fails, and the maximum plus 9 leaves UInt64. The circuit accepts both calls while
the condition is false, and refuses both while it is true. -/
theorem move_limit_decides (checked : Checked moveLimit bytes) :
    Decides moveLimit bytes limited (moving 2 9 _root_.Bool.false) (some {
        streams := ⟨fields [2, 9, 0], []⟩
        state := owned 5
        events := []
        returned := fields [0] }) ∧
      Decides moveLimit bytes limited (moving (2 ^ 64 - 1) 9 _root_.Bool.false) (some {
        streams := ⟨fields [2 ^ 64 - 1, 9, 0], []⟩
        state := owned 5
        events := []
        returned := fields [0] }) ∧
      Decides moveLimit bytes limited (moving 2 9 _root_.Bool.true) none ∧
      Decides moveLimit bytes limited (moving (2 ^ 64 - 1) 9 _root_.Bool.true) none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> evaluate checked

end Noctium.BooleanCalls
