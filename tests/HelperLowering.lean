import Noctium.Compile.Witness
import Noctium.Frontend
import Noctium.Verification.HelperCertificate

/-!
Helper calls, loops and aggregates in one compiled contract. Each entrypoint is
checked against the helper program it came from. The runs below execute both, and
the altered entrypoints show what the check refuses.
-/

open scoped Noctium
open Noctium Noctium.Helpers
open Noctium.Verification HelperCertificate

namespace HelperLowering

abbrev amount : Ty := .uint 65535
abbrev small : Ty := .uint 255

def nothing : Types.CompositeType := .structure "Nothing"
def maybeSmall : Types.CompositeType := .enumeration "Maybe"
def nativeOrFlag : Types.CompositeType := .enumeration "Either"
def order : Types.CompositeType := .structure "Order"

/-- `Nothing` has two fields and no leaves. -/
def shapes : Types.CompositeEnv := {
  structures := [
    {id := "Nothing", fields := [{name := "unit", type := .unit},
      {name := "items", type := .vector 0 (.scalar .native)}]},
    {id := "Order", fields := [{name := "count", type := .scalar small},
      {name := "empty", type := nothing}, {name := "bonus", type := maybeSmall},
      {name := "side", type := nativeOrFlag}]}],
  enumerations := [
    {id := "Maybe", variants := [{name := "none", fields := []},
      {name := "some", fields := [{name := "value", type := .scalar small}]}]},
    {id := "Either", variants := [
      {name := "left", fields := [{name := "value", type := .scalar .native}]},
      {name := "right", fields := [{name := "flag", type := .scalar .bool}]}]}]}

private def input (name : String) (ty : Ty) : Noctium.Input :=
  {name, ty, visibility := .public}

/-- `transfer` calls two helpers that call `balanceOf`. `from` names a parameter in
the caller and a local in `debit`. `batch` credits one account three times and has a
loop that never runs. `settle` takes a record with every aggregate form. -/
def program : Helpers.Program := {
  ledger := [{name := "balances", kind := .map .native amount},
    {name := "last", kind := .cell amount}],
  composites := shapes,
  declarations := [
    {id := ⟨0, 0⟩, name := "transfer",
      parameters := [⟨"from", .native⟩, ⟨"to", .native⟩, ⟨"value", amount⟩],
      result := .scalar amount,
      body := [
        .evaluate (.call "debit" [.ref "from", .ref "value"]),
        .return (some (.call "credit" [.ref "to", .ref "value"]))]},
    {id := ⟨0, 1⟩, name := "debit",
      parameters := [⟨"account", .native⟩, ⟨"value", amount⟩],
      result := .unit,
      body := [
        .bind "from" (.scalar amount) (.call "balanceOf" [.ref "account"]),
        .writeMap "balances" .native amount (.ref "account")
          (.binary .sub (.ref "from") (.ref "value"))]},
    {id := ⟨0, 2⟩, name := "credit",
      parameters := [⟨"account", .native⟩, ⟨"value", amount⟩],
      result := .scalar amount,
      body := [
        .bind "next" (.scalar amount) (.cast amount
          (.binary .add (.call "balanceOf" [.ref "account"]) (.ref "value"))),
        .writeMap "balances" .native amount (.ref "account") (.ref "next"),
        .return (some (.ref "next"))]},
    {id := ⟨0, 3⟩, name := "balanceOf", parameters := [⟨"account", .native⟩],
      result := .scalar amount,
      body := [
        .readMap "balances" "value" .native amount (.ref "account"),
        .return (some (.ref "value"))]},
    {id := ⟨0, 4⟩, name := "batch",
      parameters := [⟨"account", .native⟩, ⟨"parts", .native⟩],
      compositeParameters := [("parts", .vector 3 (.scalar small))],
      result := .scalar amount,
      body := [
        .forRange "i" 0 3 [
          .bind "part" (.scalar small) (.index (.ref "parts") (.ref "i")),
          .assert (.eq (.cast (.uint 200) (.ref "part")) (.ref "part")),
          .evaluate (.call "credit" [.ref "account", .ref "part"])],
        .forRange "i" 2 2 [.assert (.bool _root_.Bool.false)],
        .return (some (.call "balanceOf" [.ref "account"]))]},
    {id := ⟨0, 5⟩, name := "settle",
      parameters := [⟨"account", .native⟩, ⟨"order", .native⟩],
      compositeParameters := [("order", order)],
      result := .composite maybeSmall,
      body := [
        .assert (.eq (.project (.ref "order") (.field "empty")) (.composite nothing [])),
        .bind "bonus" (.composite maybeSmall) (.project (.ref "order") (.field "bonus")),
        .bind "side" (.composite nativeOrFlag) (.project (.ref "order") (.field "side")),
        .branch (.eq (.ref "bonus") (.composite maybeSmall [.native 0, .native 0]))
          [.writeCell "last" amount (.project (.ref "order") (.field "count"))]
          [.evaluate (.call "credit" [.ref "account",
              .project (.ref "bonus") (.enumField "some" "value")]),
            .writeCell "last" amount (.project (.ref "bonus") (.enumField "some" "value"))],
        .assert (.eq (.ite (.eq (.project (.ref "side") .enumTag) (.native 0))
          (.project (.ref "side") (.enumField "left" "value")) (.native 7)) (.native 7)),
        .return (some (.ref "bonus"))]}],
  exports := [
    {name := "transfer", target := ⟨0, 0⟩,
      inputs := [input "from" .native, input "to" .native, input "value" amount]},
    {name := "batch", target := ⟨0, 4⟩, inputs := [input "account" .native],
      compositeInputs := [
        {name := "parts", type := .vector 3 (.scalar small), visibility := .public}]},
    {name := "settle", target := ⟨0, 5⟩, inputs := [input "account" .native],
      compositeInputs := [{name := "order", type := order, visibility := .public}]}]}

noctium_contract Vault where
  map balances : Native => UInt 16
  cell last : UInt 16
  entry transfer from program entry "transfer" end
  entry batch from program entry "batch" end
  entry settle from program entry "settle" end
end

def compiled (name : String) : Entrypoint :=
  (Vault.entrypoints.find? (·.name == name)).getD {name := "", circuit := {name := ""}}

private def accepted : Except String Nat → _root_.Bool
  | .ok _ => _root_.Bool.true
  | .error _ => _root_.Bool.false

/-! ### The compiled entrypoints pass the check -/

#guard ["transfer", "batch", "settle"].all fun name =>
  accepted (inspect program name (compiled name))

/-! ### Accepted and rejected runs -/

def hash : HelperSource.Hash := fun domain left right =>
  .ok ((domain + 3 * left + 5 * right) % Field.modulus)

def context : EvalContext := {modulus := Field.modulus, poseidon2 := hash}

private def ledger (balances : List (Nat × Nat)) (last : Nat := 0) : LedgerState := {
  cells := [("last", .uint 65535 last)]
  maps := [("balances", balances.map fun (key, value) => (.native key, .uint 65535 value))]}

/-- Run source and target. `none` is a rejection by both, and any disagreement is
an error. -/
private def execute (name : String) (values : EvalEnv) (state : LedgerState) :
    Except String (Option (List Nat × LedgerState)) :=
  let target := compiled name
  match HelperSource.run program name hash values state, target.run context values state with
  | .ok (result, next), .ok (returned, next') =>
    if returned == named (shape target.returns) result.leaves && next == next' then
      .ok (some (result.leaves, next))
    else .error "different results"
  | .error (.failed _), .error _ => .ok none
  | .error (.unsupported message), _ => .error message
  | .ok _, .error message => .error message
  | .error (.failed message), .ok _ => .error message

private def returns (numbers : List Nat) (balances : List (Nat × Nat)) (last : Nat) :
    Except String (Option (List Nat × LedgerState)) → _root_.Bool
  | .ok (some (result, next)) =>
    result == numbers && next.cells == (ledger [] last).cells &&
      next.maps == (ledger balances).maps
  | _ => _root_.Bool.false

private def rejected : Except String (Option (List Nat × LedgerState)) → _root_.Bool
  | .ok none => _root_.Bool.true
  | _ => _root_.Bool.false

private def transfer (source target value : Nat) : LedgerState →
    Except String (Option (List Nat × LedgerState)) :=
  execute "transfer"
    [("from", .native source), ("to", .native target), ("value", .uint 65535 value)]

-- Nested helpers write the debit before they read for the credit.
#guard returns [65] [(2, 65), (1, 40)] 0 (transfer 1 2 60 (ledger [(1, 100), (2, 5)]))
-- The same key for both accounts sees the debit it just made.
#guard returns [100] [(1, 100)] 0 (transfer 1 1 60 (ledger [(1, 100)]))
#guard returns [65535] [(2, 65535), (1, 0)] 0 (transfer 1 2 5 (ledger [(1, 5), (2, 65530)]))
-- The first helper fails.
#guard rejected (transfer 1 2 101 (ledger [(1, 100), (2, 5)]))
-- The second helper fails after the first one wrote, and no state comes back.
#guard rejected (transfer 1 2 6 (ledger [(1, 100), (2, 65530)]))
#guard rejected (transfer 1 3 1 (ledger [(1, 100), (2, 5)]))
#guard rejected (transfer 1 2 65536 (ledger [(1, 100), (2, 5)]))
#guard rejected (transfer Field.modulus 2 0 (ledger [(1, 100), (2, 5)]))
#guard rejected (execute "transfer" [("from", .native 1), ("to", .native 2)] (ledger [(1, 100)]))

private def batch (parts : List Nat) : LedgerState →
    Except String (Option (List Nat × LedgerState)) :=
  execute "batch" (("account", .native 9) ::
    parts.zipIdx.map fun (part, index) => (s!"parts.{index}", .native part))

#guard returns [16] [(9, 16)] 0 (batch [1, 2, 3] (ledger [(9, 10)]))
#guard returns [600] [(9, 600)] 0 (batch [200, 200, 200] (ledger [(9, 0)]))
#guard returns [0] [(9, 0)] 0 (batch [0, 0, 0] (ledger [(9, 0)]))
-- The second iteration fails its assertion after the first one wrote.
#guard rejected (batch [1, 201, 3] (ledger [(9, 10)]))
-- The last iteration overflows.
#guard rejected (batch [0, 0, 6] (ledger [(9, 65530)]))
#guard rejected (batch [1, 2, 256] (ledger [(9, 10)]))
#guard rejected (batch [1, 2] (ledger [(9, 10)]))

private def settle (count : Nat) (bonus side : Nat × Nat) : LedgerState →
    Except String (Option (List Nat × LedgerState)) :=
  execute "settle" [("account", .native 9), ("order.count", .native count),
    ("order.bonus.$tag", .native bonus.1), ("order.bonus.$payload0", .native bonus.2),
    ("order.side.$tag", .native side.1), ("order.side.$payload0", .native side.2)]

#guard returns [0, 0] [(9, 10)] 4 (settle 4 (0, 0) (0, 7) (ledger [(9, 10)]))
#guard returns [1, 5] [(9, 15)] 5 (settle 4 (1, 5) (1, 1) (ledger [(9, 10)]))
#guard returns [1, 255] [(9, 255)] 255 (settle 255 (1, 255) (1, 0) (ledger [(9, 0)]))
-- A default `none` needs no account, because the credit does not run.
#guard returns [0, 0] [] 4 (settle 4 (0, 0) (0, 7) (ledger []))
#guard rejected (settle 4 (1, 5) (0, 7) (ledger []))
#guard rejected (settle 4 (0, 0) (0, 8) (ledger [(9, 10)]))
-- Unknown tags, payload under an empty variant and leaves out of range.
#guard rejected (settle 4 (2, 0) (0, 7) (ledger [(9, 10)]))
#guard rejected (settle 4 (0, 1) (0, 7) (ledger [(9, 10)]))
#guard rejected (settle 4 (1, 256) (0, 7) (ledger [(9, 10)]))
#guard rejected (settle 4 (0, 0) (1, 2) (ledger [(9, 10)]))
#guard rejected (settle 256 (0, 0) (0, 7) (ledger [(9, 10)]))

/-! ### Altered entrypoints and programs are refused -/

private def without (target : Entrypoint) (index : Nat) : Entrypoint :=
  let effectGuards := target.effectGuards.eraseIdx index
  let effects := target.effects.eraseIdx index
  let effectSpans := target.effectSpans.eraseIdx index
  {target with effects, effectSpans, effectGuards}

private def unguarded (target : Entrypoint) (index : Nat) : Entrypoint :=
  {target with effectGuards := target.effectGuards.set index none}

private def survivors (name : String) (change : Entrypoint → Nat → Entrypoint) : List Nat :=
  (List.range (compiled name).effects.length).filter fun index =>
    accepted (inspect program name (change (compiled name) index))

private def optional : Option Effect → _root_.Bool
  | some (.require _) => _root_.Bool.true
  | _ => _root_.Bool.false

/-- Erasing any read or write is refused. Some `require` effects repeat an earlier
condition or always hold, so an entrypoint without them behaves the same. -/
private def losesNothing (name : String) : _root_.Bool :=
  (survivors name without).all fun index => optional (compiled name).effects[index]?

#guard ["transfer", "batch", "settle"].all losesNothing
#guard (compiled "transfer").effects.length == 8 && survivors "transfer" without == [1, 4, 5, 7]

-- Every guard on a read or write in the branch of `settle` is needed.
#guard (compiled "settle").effectGuards.any (·.isSome)
#guard (survivors "settle" unguarded).all fun index =>
  let target := compiled "settle"
  optional target.effects[index]? || (target.effectGuards[index]?.join).isNone

private def refusal (name : String) (target : Entrypoint) (source : Helpers.Program := program) :
    String :=
  match inspect source name target with
  | .ok _ => "accepted"
  | .error reason => reason

private def edit (name : String) (change : List Effect → List Effect) : Entrypoint :=
  let target := compiled name
  {target with effects := change target.effects}

/-- Swap the first write with the effect after it. -/
private def early : List Effect → List Effect
  | .writeMap state keyTy valueTy key value :: next :: rest =>
    next :: .writeMap state keyTy valueTy key value :: rest
  | effect :: rest => effect :: early rest
  | [] => []

private def redirect (state : String) : List Effect → List Effect :=
  List.map fun
    | .writeCell _ ty value => .writeCell state ty value
    | effect => effect

private def always : List Effect → List Effect :=
  List.map fun
    | .require _ => .require (.bool _root_.Bool.true)
    | effect => effect

#guard refusal "transfer" (compiled "transfer") == "accepted"
-- The credit reads before the debit is stored.
#guard refusal "transfer" (edit "transfer" early) == "returned values differ"
#guard refusal "settle" (edit "settle" (redirect "other")) == "ledger states differ"
#guard ["batch", "settle"].all fun name =>
  refusal name (edit name always) == "only the source fails: value exceeds its unsigned bound"
#guard refusal "transfer" {compiled "transfer" with returns := []} ==
  "return type differs from the helper"
#guard refusal "transfer" (compiled "batch") == "circuit inputs differ from the export"
#guard refusal "missing" (compiled "transfer") == "unknown export"
#guard match inspect program "settle" (compiled "settle") (budget := 16) with
  | .error reason => reason == "too many paths"
  | .ok _ => _root_.Bool.false

private def replaced (name : String) (body : List Statement) : Helpers.Program :=
  {program with declarations := program.declarations.map fun declaration =>
    if declaration.name == name then {declaration with body} else declaration}

private def looped (first last : Nat) (never : Nat := 2) : Helpers.Program := replaced "batch" [
  .forRange "i" first last [
    .bind "part" (.scalar small) (.index (.ref "parts") (.ref "i")),
    .assert (.eq (.cast (.uint 200) (.ref "part")) (.ref "part")),
    .evaluate (.call "credit" [.ref "account", .ref "part"])],
  .forRange "i" 2 never [.assert (.bool _root_.Bool.false)],
  .return (some (.call "balanceOf" [.ref "account"]))]

private def sent (debit credit : Term) : Helpers.Program := replaced "transfer" [
  .evaluate (.call "debit" [debit, .ref "value"]),
  .return (some (.call "credit" [credit, .ref "value"]))]

private def emitted (source : Term) : Helpers.Program := replaced "transfer" [
  .emitEvent .misc source,
  .return (some (.call "credit" [.ref "to", .ref "value"]))]

#guard refusal "transfer" (compiled "transfer") (sent (.ref "from") (.ref "to")) == "accepted"
#guard refusal "batch" (compiled "batch") (looped 0 3) == "accepted"
-- Swapped or repeated arguments.
#guard refusal "transfer" (compiled "transfer") (sent (.ref "to") (.ref "from")) ==
  "returned values differ"
#guard refusal "transfer" (compiled "transfer") (sent (.ref "from") (.ref "from")) ==
  "returned values differ"
-- One iteration fewer at either end, one more, and one run of the empty loop.
#guard [looped 0 2, looped 1 3].all fun source =>
  refusal "batch" (compiled "batch") source == "returned values differ"
#guard refusal "batch" (compiled "batch") (looped 0 4) ==
  "only the source fails: value exceeds its unsigned bound"
#guard refusal "batch" (compiled "batch") (looped 0 3 3) ==
  "only the source fails: assertion failed"
-- An event has no reference semantics here, so the check refuses it.
#guard refusal "transfer" (compiled "transfer") (emitted (.ref "from")) ==
  "source: statement is outside the scalar fragment"

/-! ### Failures inside arguments, keys and stored values

Reading the payload of another variant fails wherever the term appears. -/

private def payload : Term :=
  .cast amount (.project (.project (.ref "order") (.field "bonus")) (.enumField "some" "value"))

/-- Compile `settle` with another body and run source and entrypoint on `none`, then on
`some 5`. The result is whether each finished. -/
private def settled (body : List Statement) : Except String (List _root_.Bool) := do
  let source := replaced "settle" (body ++
    [.return (some (.project (.ref "order") (.field "bonus")))])
  let (target, _) ← (Witness.compileStateEntrypointWithWitness source "settle"
    source.ledger).mapError (·.message)
  discard (inspect source "settle" target)
  [(0, 0), (1, 5)].mapM fun (tag, value) => do
    let values : EvalEnv := [("account", .native 9), ("order.count", .native 4),
      ("order.bonus.$tag", .native tag), ("order.bonus.$payload0", .native value),
      ("order.side.$tag", .native 0), ("order.side.$payload0", .native 7)]
    match HelperSource.run source "settle" hash values (ledger [(5, 1), (9, 10)]),
        target.run context values (ledger [(5, 1), (9, 10)]) with
    | .ok _, .ok _ => pure _root_.Bool.true
    | .error (.failed _), .error _ => pure _root_.Bool.false
    | _, _ => throw "source and target disagree"

#guard [
  [Statement.evaluate (.call "credit" [.ref "account", payload])],
  [.evaluate (.call "balanceOf" [.cast .native payload])],
  [.writeCell "last" amount payload],
  [.writeMap "balances" .native amount (.ref "account") payload],
  [.writeMap "balances" .native amount (.cast .native payload) (.uint 65535 1)],
  [.readMap "balances" "old" .native amount (.cast .native payload)],
  [.evaluate payload],
  [.assert (.eq payload payload)]].all fun body =>
    settled body matches .ok [_root_.Bool.false, _root_.Bool.true]
#guard settled [.branch (.eq (.cast .native payload) (.native 5)) [] []] matches
  .ok [_root_.Bool.false, _root_.Bool.true]
-- The side that is not selected does not fail.
#guard settled [.writeCell "last" amount (.ite
    (.eq (.project (.project (.ref "order") (.field "bonus")) .enumTag) (.native 1))
    payload (.uint 65535 0))] matches .ok [_root_.Bool.true, _root_.Bool.true]

/-! ### What an accepted check proves

The hypotheses are evaluated by the guards here and above, because the kernel cannot
run the compiler. The source runs are kernel evaluations, and `checked_entrypoint`
carries them to the entrypoint. -/

#guard shape (compiled "transfer").returns == [("result", amount)]

private def moving (source target value : Nat) : EvalEnv :=
  [("from", .native source), ("to", .native target), ("value", .uint 65535 value)]

set_option maxRecDepth 100000 in
/-- Both accounts alias. The credit reads what the debit wrote, under every hash. -/
theorem transfer_aliased {left : Nat}
    (checked : inspect program "transfer" (compiled "transfer") = .ok left)
    (returned : shape (compiled "transfer").returns = [("result", amount)]) (ctx : EvalContext)
    (field : ctx.modulus = Field.modulus) :
    outcome ((compiled "transfer").run ctx (moving 1 1 60) (ledger [(1, 100)])) =
      .ok ([("result", .uint 65535 100)], ledger [(1, 100)]) := by
  have holds := checked_entrypoint checked ctx field (moving 1 1 60) (ledger [(1, 100)])
  have source : HelperSource.run program "transfer" ctx.poseidon2 (moving 1 1 60)
      (ledger [(1, 100)]) = .ok (.scalar amount 100, ledger [(1, 100)]) := by
    with_unfolding_all rfl
  rw [source, returned] at holds
  exact holds

set_option maxRecDepth 100000 in
/-- The credit overflows after the debit is stored, so the whole call fails. -/
theorem transfer_overflow {left : Nat}
    (checked : inspect program "transfer" (compiled "transfer") = .ok left) (ctx : EvalContext)
    (field : ctx.modulus = Field.modulus) :
    ∃ message, outcome ((compiled "transfer").run ctx (moving 1 2 6)
      (ledger [(1, 100), (2, 65530)])) = .error (.failed message) := by
  have holds := checked_entrypoint checked ctx field (moving 1 2 6) (ledger [(1, 100), (2, 65530)])
  have source : ∃ reason, HelperSource.run program "transfer" ctx.poseidon2 (moving 1 2 6)
      (ledger [(1, 100), (2, 65530)]) = .error (.failed reason) :=
    ⟨_, by with_unfolding_all rfl⟩
  obtain ⟨reason, failed⟩ := source
  rw [failed] at holds
  exact holds

end HelperLowering
