import Contract

namespace Mine.Accounting
open Noctium

abbrev Account := List Nat
abbrev Book := List (Account × Nat)

def balance (book : Book) (who : Account) := (book.lookup who).getD 0

def total (book : Book) := (book.map Prod.snd).sum

private theorem erase (book : Book) (who : Account) (unique : (book.map Prod.fst).Nodup) :
    total (book.filter fun row => !(row.1 == who)) + balance book who = total book := by
  induction book with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨k, n⟩ := row
    simp only [List.map_cons, List.nodup_cons] at unique
    by_cases eq : k = who
    · subst k
      have absent : rest.filter (fun row => !(row.1 == who)) = rest := by
        apply List.filter_eq_self.mpr
        intro row mem
        have ne : row.1 ≠ who := fun h => unique.1 (List.mem_map.mpr ⟨row, mem, h⟩)
        simp [ne]
      simp [total, balance, absent, Nat.add_comm]
    · specialize ih unique.2
      simp [total, balance, List.lookup_cons, eq, beq_false_of_ne (Ne.symm eq)] at ih ⊢
      omega

private theorem credit (book : Book) (who : Account) (n : Nat)
    (unique : (book.map Prod.fst).Nodup) :
    total (updateAssoc who n book) + balance book who = total book + n := by
  have h := erase book who unique
  change n + total (book.filter fun row => !(row.1 == who)) + balance book who = _
  omega

private theorem untouched {α β : Type} [BEq α] [LawfulBEq α] (a b : α) (ne : a ≠ b) (value : β)
    (entries : List (α × β)) : (updateAssoc b value entries).lookup a = entries.lookup a := by
  rw [updateAssoc, List.lookup_cons, beq_false_of_ne ne]
  dsimp only
  induction entries with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨k, v⟩ := row
    by_cases same : k = b
    · subst k
      simp [List.lookup_cons, beq_false_of_ne ne, ih]
    · simp [List.lookup_cons, same, ih]

private theorem other (a b : Account) (ne : a ≠ b) (n : Nat) (book : Book) :
    balance (updateAssoc b n book) a = balance book a := by
  rw [balance, untouched a b ne, balance]

private theorem newBalance (book : Book) (who : Account) (n : Nat) :
    balance (updateAssoc who n book) who = n := by
  rw [balance, updateAssoc, List.lookup_cons, beq_self_eq_true]
  rfl

private theorem distinct (book : Book) (who : Account) (n : Nat)
    (unique : (book.map Prod.fst).Nodup) :
    ((updateAssoc who n book).map Prod.fst).Nodup := by
  rw [updateAssoc, List.map_cons, List.nodup_cons]
  refine ⟨?_, unique.sublist (List.filter_sublist.map _)⟩
  simp only [List.mem_map, List.mem_filter]
  rintro ⟨row, ⟨_, h⟩, eq⟩
  simp [eq] at h

abbrev coin := Ty.uint 4294967295
abbrev key := Ty.bytes 32
abbrev amount : Expr coin := .ref "amount"
abbrev sender : Expr key := .ref "sender"
abbrev receiver : Expr key := .ref "receiver"
abbrev held : Expr coin := .ref "held"
abbrev covered : Expr .bool := .eq (.ult held amount) (.bool _root_.Bool.false)
abbrev plus (name : String) : Expr coin :=
  .cast coin (.uadd (.ref (ty := coin) name) amount)

def equalKey (a b : Expr key) : Expr .bool :=
  .select (.eq (.bytesField a 0) (.bytesField b 0))
    (.eq (.bytesField a 1) (.bytesField b 1)) (.bool _root_.Bool.false)

def authorized : Expr .bool := equalKey (.persistentHash32 (.ref "secret")) sender

def transfer := Mine.entrypoints[1]'(by decide)
def mint := Mine.entrypoints[0]'(by decide)

def transferEffects : List Effect := [
  .require authorized,
  .require (.boolXor (equalKey sender receiver) (.bool _root_.Bool.true)),
  .readMap "balances" "held" key coin sender,
  .require covered,
  .readMember "balances" "listed" key coin receiver,
  .readMap "balances" "into" key coin receiver,
  .writeMap "balances" key coin sender (.usub held amount),
  .writeMap "balances" key coin receiver (plus "into")]

def transferGuards : List (Option (Expr .bool)) :=
  [none, none, none, none, none, some (.ref "listed"), some covered, none]

theorem transferShape : transfer.name = "transfer" ∧ transfer.effects = transferEffects ∧
    transfer.effectGuards = transferGuards ∧ transfer.circuit.outputs = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem acceptedBind {x : Except String α} {f : α → Except String β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a, rfl, h⟩

private theorem entered {ctx : EvalContext} {call : Entrypoint} {inputs outputs : EvalEnv}
    {before after : LedgerState} (silent : call.circuit.outputs = [])
    (h : call.run ctx inputs before = .ok (outputs, after)) :
    ∃ env, runEffectsWithGuardsAndEnv ctx call.effects call.effectGuards inputs
      before.resetCallEffects = .ok (env, after) := by
  unfold Entrypoint.run at h
  split at h <;> try contradiction
  obtain ⟨published, circuit, h⟩ := acceptedBind h
  obtain ⟨⟨env, next⟩, effects, h⟩ := acceptedBind h
  obtain ⟨_, _, h⟩ := acceptedBind h
  unfold Circuit.run at circuit
  dsimp only at circuit
  split at circuit <;> try contradiction
  split at circuit <;> try contradiction
  obtain ⟨_, _, circuit⟩ := acceptedBind circuit
  obtain ⟨_, _, circuit⟩ := acceptedBind circuit
  obtain ⟨_, _, circuit⟩ := acceptedBind circuit
  rw [silent] at circuit
  cases circuit
  cases h
  exact ⟨env, effects⟩

theorem transferAuthorized {ctx : EvalContext} {inputs outputs : EvalEnv}
    {before after : LedgerState} (h : transfer.run ctx inputs before = .ok (outputs, after)) :
    authorized.eval ctx inputs = .ok _root_.Bool.true := by
  obtain ⟨_, he⟩ := entered transferShape.2.2.2 h
  rw [transferShape.2.1, transferShape.2.2.1] at he
  simp [runEffectsWithGuardsAndEnv, transferEffects, transferGuards, List.zipIdx,
    runGuardedEffectStep_unguarded_require, runEffectsWithEnv_singleton] at he
  obtain ⟨_, first, _⟩ := acceptedBind he
  cases ht : authorized.eval ctx inputs with
  | error => simp [runEffectWithEnv, ht, Bind.bind, Except.bind] at first
  | ok b =>
    cases b <;> simp [runEffectWithEnv, ht, Bind.bind, Except.bind] at first ⊢

abbrev recipient : Expr key := .ref "to"
abbrev supply : Expr coin := .ref "before"

abbrev fits : Expr .bool :=
  .eq (.ult (.uint 4294967295 4294967295) (.uadd supply amount)) (.bool _root_.Bool.false)

def mintEffects : List Effect := [
  .readCell "owner" "expected" key,
  .readCell "supply" "before" coin,
  .require (equalKey (.persistentHash32 (.ref "secret")) (.ref "expected")),
  .require fits,
  .readMember "balances" "known" key coin recipient,
  .readMap "balances" "old" key coin recipient,
  .writeMap "balances" key coin recipient (plus "old"),
  .writeCell "supply" coin (plus "before")]

def mintGuards : List (Option (Expr .bool)) :=
  [none, none, none, none, none, some (.ref "known"), some fits, some fits]

theorem mintShape : mint.name = "mint" ∧ mint.effects = mintEffects ∧
    mint.effectGuards = mintGuards ∧ mint.circuit.outputs = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem added {ctx : EvalContext} {env : EvalEnv} {name : String} {x n y : Nat}
    (left : (Expr.ref (ty := coin) name).eval ctx env = .ok x)
    (right : amount.eval ctx env = .ok n)
    (result : (plus name).eval ctx env = .ok y) : y = x + n := by
  unfold plus at result
  let sum := Expr.uadd (Expr.ref (ty := coin) name) amount
  cases hw : sum.eval ctx env with
  | error msg =>
    change (Expr.cast coin sum).eval ctx env = .ok y at result
    rw [Expr.eval, hw] at result
    contradiction
  | ok wide =>
    change (Expr.cast coin sum).eval ctx env = .ok y at result
    rw [Expr.eval, hw] at result
    unfold sum at hw
    rw [Expr.eval, left, right] at hw
    change (if 8589934590 ≤ ScalarPolicy.maxUint && x + n ≤ 8589934590 && x + n < ctx.modulus
      then Except.ok (x + n) else Except.error "scalar conversion exceeds unsigned bound") = .ok wide at hw
    split at hw <;> try contradiction
    cases hw
    change (if 4294967295 ≤ ScalarPolicy.maxUint && x + n ≤ 4294967295 && x + n < ctx.modulus
      then Except.ok (x + n) else Except.error "scalar conversion exceeds unsigned bound") = .ok y at result
    split at result <;> try contradiction
    exact (Except.ok.inj result).symm

private theorem subtracted {ctx : EvalContext} {env : EvalEnv} {x n y : Nat}
    (left : held.eval ctx env = .ok x) (right : amount.eval ctx env = .ok n)
    (result : (Expr.usub held amount).eval ctx env = .ok y) : n ≤ x ∧ y = x - n := by
  rw [Expr.eval, left, right] at result
  change (if x < n then Except.error "unsigned subtraction underflow"
    else if 4294967295 ≤ ScalarPolicy.maxUint && x - n ≤ 4294967295 && x - n < ctx.modulus
      then Except.ok (x - n) else Except.error "scalar conversion exceeds unsigned bound") = .ok y at result
  split at result <;> try contradiction
  split at result <;> try contradiction
  exact ⟨by omega, (Except.ok.inj result).symm⟩

inductive Writes (ctx : EvalContext) (env : EvalEnv) :
    List Effect → Book → Nat → Book → Nat → Prop where
  | done : Writes ctx env [] book issued book issued
  | put {k : Expr key} {v : Expr coin} {who : Account} {n : Nat}
      {rest : List Effect} {book : Book} {issued : Nat} {after : Book} {next : Nat} :
      k.eval ctx env = .ok who → v.eval ctx env = .ok n →
      Writes ctx env rest (updateAssoc who n book) issued after next →
      Writes ctx env (.writeMap "balances" key coin k v :: rest) book issued after next
  | issue {v : Expr coin} {n : Nat} :
      v.eval ctx env = .ok n → Writes ctx env rest book n after next →
      Writes ctx env (.writeCell "supply" coin v :: rest) book issued after next

theorem mintConserves {ctx : EvalContext} {env : EvalEnv} {book after : Book} {to : Account}
    {issued n next : Nat} (unique : (book.map Prod.fst).Nodup)
    (balanced : total book = issued) (target : recipient.eval ctx env = .ok to)
    (old : (Expr.ref (ty := coin) "old").eval ctx env = .ok (balance book to))
    (prior : supply.eval ctx env = .ok issued) (paid : amount.eval ctx env = .ok n)
    (writes : Writes ctx env (mint.effects.drop 6) book issued after next) :
    total after = next ∧ next = issued + n := by
  rw [mintShape.2.1] at writes
  change Writes ctx env [.writeMap "balances" key coin recipient (plus "old"),
    .writeCell "supply" coin (plus "before")] book issued after next at writes
  cases writes with
  | put hk hv rest =>
    rw [target] at hk
    cases hk
    cases rest with
    | issue hs final =>
      cases final
      rw [added old paid hv, added prior paid hs]
      have h := credit book to (balance book to + n) unique
      exact ⟨by omega, rfl⟩

theorem transferConserves {ctx : EvalContext} {env : EvalEnv} {book after : Book} {a b : Account}
    {issued n next : Nat} (unique : (book.map Prod.fst).Nodup)
    (balanced : total book = issued) (different : a ≠ b)
    (fromKey : sender.eval ctx env = .ok a) (toKey : receiver.eval ctx env = .ok b)
    (available : held.eval ctx env = .ok (balance book a))
    (prior : (Expr.ref (ty := coin) "into").eval ctx env = .ok (balance book b))
    (paid : amount.eval ctx env = .ok n)
    (writes : Writes ctx env (transfer.effects.drop 6) book issued after next) :
    total after = next ∧ next = issued := by
  rw [transferShape.2.1] at writes
  change Writes ctx env [.writeMap "balances" key coin sender (.usub held amount),
    .writeMap "balances" key coin receiver (plus "into")] book issued after next at writes
  cases writes with
  | put hk hv rest =>
    rw [fromKey] at hk
    cases hk
    cases rest with
    | put hk' hv' final =>
      rw [toKey] at hk'
      cases hk'
      cases final
      obtain ⟨le, eq⟩ := subtracted available paid hv
      rw [eq, added prior paid hv']
      have h := credit book a (balance book a - n) unique
      have h' := credit (updateAssoc a (balance book a - n) book) b (balance book b + n)
        (distinct book a _ unique)
      rw [other b a different.symm] at h'
      exact ⟨by omega, rfl⟩

theorem transferInputs : transfer.circuit.inputs.map (fun i => (i.name, i.ty, i.visibility)) =
    [("secret", key, .«private»), ("sender", key, .«public»), ("receiver", key, .«public»),
      ("amount", coin, .«public»)] ∧ transfer.circuit.constraints = [] ∧
    transfer.returns = [] ∧ transfer.callInputs = [] := ⟨rfl, rfl, rfl, rfl⟩

theorem mintInputs : mint.circuit.inputs.map (fun i => (i.name, i.ty, i.visibility)) =
    [("secret", key, .«private»), ("to", key, .«public»), ("amount", coin, .«public»)] ∧
    mint.circuit.constraints = [] ∧ mint.returns = [] ∧ mint.callInputs = [] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem stateShape : Mine.state.map (fun d => (d.name, d.kind, d.sealed)) =
    [("owner", .cell key, _root_.Bool.true), ("supply", .cell coin, _root_.Bool.false),
      ("balances", .map key coin, _root_.Bool.false)] := rfl

theorem operations : Mine.entrypoints = [mint, transfer] := rfl

def rows (book : Book) : List (Value × Value) :=
  book.map fun row => (.bytes 32 row.1, .uint 4294967295 row.2)

structure Stored (state : LedgerState) (book : Book) (issued : Nat) : Prop where
  balances : state.maps.lookup "balances" = some (rows book)
  supply : state.cells.lookup "supply" = some (.uint 4294967295 issued)

structure Sound (state : LedgerState) (book : Book) (issued : Nat) : Prop
    extends Stored state book issued where
  unique : (book.map Prod.fst).Nodup
  balanced : total book = issued

private theorem same (a b : Account) : (Value.bytes 32 a == Value.bytes 32 b) = (a == b) := by
  change ((32 : Nat) == 32 && a == b) = (a == b)
  rw [beq_self_eq_true, Bool.true_and]

private theorem lookupRows (book : Book) (who : Account) :
    (rows book).lookup (.bytes 32 who) = (book.lookup who).map (.uint 4294967295) := by
  induction book with
  | nil => rfl
  | cons row rest ih =>
    change ((Value.bytes 32 row.1, Value.uint 4294967295 row.2) :: rows rest).lookup _ = _
    rw [List.lookup_cons, same, ih, List.lookup_cons]
    cases who == row.1 <;> rfl

private theorem updateRows (book : Book) (who : Account) (n : Nat) :
    updateAssoc (.bytes 32 who) (.uint 4294967295 n) (rows book) =
      rows (updateAssoc who n book) := by
  simp only [updateAssoc, rows, List.map_cons, List.filter_map]
  congr 2

private theorem skip {ctx : EvalContext} {env : EvalEnv} {ty : Ty} {name d : String} {v : Value}
    (ne : (name == d) = _root_.Bool.false) :
    (Expr.ref (ty := ty) name).eval ctx ((d, v) :: env) =
      (Expr.ref (ty := ty) name).eval ctx env := by
  rw [Expr.eval, Expr.eval, List.lookup_cons, ne]

private theorem newest {ctx : EvalContext} {env : EvalEnv} {d : String} {n v : Nat}
    (h : (Expr.ref (ty := coin) d).eval ctx ((d, .uint 4294967295 n) :: env) = .ok v) : v = n := by
  rw [Expr.eval, List.lookup_cons, beq_self_eq_true] at h
  simp only [Value.as, beq_self_eq_true, ite_true] at h
  split at h <;> try contradiction
  exact (Except.ok.inj h).symm

private theorem requireStep {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {condition : Expr .bool} {result : EvalEnv × LedgerState}
    (h : runEffectWithEnv ctx (.require condition) env state = .ok result) :
    condition.eval ctx env = .ok _root_.Bool.true ∧ result = (env, state) := by
  cases value : condition.eval ctx env with
  | error => simp [runEffectWithEnv, value, Bind.bind, Except.bind] at h
  | ok b =>
    cases b
    · simp [runEffectWithEnv, value, Bind.bind, Except.bind] at h
    · simp [runEffectWithEnv, value, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      exact ⟨rfl, h.symm⟩

private theorem readStep {ctx : EvalContext} {env : EvalEnv} {state : LedgerState} {book : Book}
    {issued : Nat} {d : String} {k : Expr key} {result : EvalEnv × LedgerState}
    (stored : Stored state book issued)
    (h : runEffectWithEnv ctx (.readMap "balances" d key coin k) env state = .ok result) :
    ∃ who n, k.eval ctx env = .ok who ∧ book.lookup who = some n ∧
      result = ((d, .uint 4294967295 n) :: env, state) := by
  cases value : k.eval ctx env with
  | error => simp [runEffectWithEnv, value, Bind.bind, Except.bind] at h
  | ok who =>
    cases found : book.lookup who with
    | none =>
      simp [runEffectWithEnv, value, stored.balances, Value.pack, lookupRows, found,
        Bind.bind, Except.bind] at h
    | some n =>
      simp [runEffectWithEnv, value, stored.balances, Value.pack, Value.as, lookupRows, found,
        Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      split at h <;> try contradiction
      exact ⟨who, n, rfl, found, (Except.ok.inj h).symm⟩

private theorem memberStep {ctx : EvalContext} {env : EvalEnv} {state : LedgerState} {book : Book}
    {issued : Nat} {d : String} {k : Expr key} {result : EvalEnv × LedgerState}
    (stored : Stored state book issued)
    (h : runEffectWithEnv ctx (.readMember "balances" d key coin k) env state = .ok result) :
    ∃ who, k.eval ctx env = .ok who ∧
      result = ((d, .bool (book.lookup who).isSome) :: env, state) := by
  cases value : k.eval ctx env with
  | error => simp [runEffectWithEnv, value, Bind.bind, Except.bind] at h
  | ok who =>
    simp only [runEffectWithEnv, value, stored.balances] at h
    obtain ⟨_, evaluated, h⟩ := acceptedBind h
    cases evaluated
    obtain ⟨_, _, h⟩ := acceptedBind h
    simp only [Value.pack, lookupRows, Option.isSome_map] at h
    exact ⟨who, rfl, (Except.ok.inj h).symm⟩

private theorem updated {α : Type} (name : String) (value : α) (entries : List (String × α)) :
    (updateAssoc name value entries).lookup name = some value := by
  rw [updateAssoc, List.lookup_cons, beq_self_eq_true]

private theorem writeStep {ctx : EvalContext} {env : EvalEnv} {state : LedgerState} {book : Book}
    {issued : Nat} {k : Expr key} {v : Expr coin} {result : EvalEnv × LedgerState}
    (stored : Stored state book issued)
    (h : runEffectWithEnv ctx (.writeMap "balances" key coin k v) env state = .ok result) :
    ∃ who n after, k.eval ctx env = .ok who ∧ v.eval ctx env = .ok n ∧ result = (env, after) ∧
      Stored after (updateAssoc who n book) issued ∧ after.cells = state.cells := by
  simp only [runEffectWithEnv, stored.balances] at h
  obtain ⟨who, target, h⟩ := acceptedBind h
  obtain ⟨n, value, h⟩ := acceptedBind h
  obtain ⟨_, _, h⟩ := acceptedBind h
  cases h
  exact ⟨who, n, _, target, value, rfl,
    ⟨by simp only [updated, Value.pack, updateRows], stored.supply⟩, rfl⟩

private theorem issueStep {ctx : EvalContext} {env : EvalEnv} {state : LedgerState} {book : Book}
    {issued : Nat} {v : Expr coin} {result : EvalEnv × LedgerState}
    (stored : Stored state book issued)
    (h : runEffectWithEnv ctx (.writeCell "supply" coin v) env state = .ok result) :
    ∃ n after, v.eval ctx env = .ok n ∧ result = (env, after) ∧ Stored after book n ∧
      after.cells.lookup "owner" = state.cells.lookup "owner" := by
  cases value : v.eval ctx env with
  | error =>
    simp [runEffectWithEnv, value, stored.supply, Value.as, Bind.bind, Except.bind] at h
  | ok n =>
    simp [runEffectWithEnv, value, stored.supply, Value.as, Bind.bind, Except.bind,
      Pure.pure, Except.pure] at h
    exact ⟨n, _, rfl, h.symm, ⟨stored.balances, updated _ _ _⟩,
      untouched _ _ (by decide) _ _⟩

private theorem cellStep {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {name d : String} {ty : Ty} {result : EvalEnv × LedgerState}
    (h : runEffectWithEnv ctx (.readCell name d ty) env state = .ok result) :
    ∃ raw value, state.cells.lookup name = some raw ∧ raw.as ty = some value ∧
      result = ((d, Value.pack ty value) :: env, state) := by
  simp only [runEffectWithEnv] at h
  repeat' split at h
  all_goals first
    | contradiction
    | exact ⟨_, _, by assumption, by assumption, (Except.ok.inj h).symm⟩

private theorem supplyStep {ctx : EvalContext} {env : EvalEnv} {state : LedgerState} {book : Book}
    {issued : Nat} {result : EvalEnv × LedgerState} (stored : Stored state book issued)
    (h : runEffectWithEnv ctx (.readCell "supply" "before" coin) env state = .ok result) :
    result = (("before", .uint 4294967295 issued) :: env, state) := by
  obtain ⟨raw, value, found, shown, is⟩ := cellStep h
  cases Option.some.inj (stored.supply.symm.trans found)
  simp only [Value.as, beq_self_eq_true, ite_true] at shown
  cases shown
  exact is

private theorem ownerStep {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {result : EvalEnv × LedgerState}
    (h : runEffectWithEnv ctx (.readCell "owner" "expected" key) env state = .ok result) :
    ∃ digest, state.cells.lookup "owner" = some (.bytes 32 digest) ∧
      result = (("expected", .bytes 32 digest) :: env, state) := by
  obtain ⟨raw, value, found, shown, is⟩ := cellStep h
  cases raw <;> try contradiction
  simp only [Value.as] at shown
  split at shown <;> try contradiction
  rename_i width
  simp only [Bool.and_eq_true, beq_iff_eq] at width
  obtain ⟨⟨rfl, _⟩, _⟩ := width
  cases shown
  exact ⟨_, found, is⟩

private theorem guardedRead {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {book : Book} {issued : Nat} {d guard : String} {k : Expr key}
    {result : EvalEnv × LedgerState} (stored : Stored state book issued) {known : _root_.Bool}
    (h : runEffectsWithGuardsAndEnv ctx [.readMap "balances" d key coin k] [some (.ref guard)]
      ((guard, .bool known) :: env) state = .ok result) :
    (known = _root_.Bool.true → ∃ who n, k.eval ctx ((guard, .bool known) :: env) = .ok who ∧
      book.lookup who = some n ∧
      result = ((d, .uint 4294967295 n) :: (guard, .bool known) :: env, state)) ∧
    (known = _root_.Bool.false →
      result = ((d, .uint 4294967295 0) :: (guard, .bool known) :: env, state)) := by
  have flag : (Expr.ref (ty := .bool) guard).eval ctx ((guard, .bool known) :: env) =
      .ok known := by
    simp [Expr.eval, Value.as, canonical_eq, Pure.pure, Except.pure]
  constructor <;> intro is <;> subst is
  · rw [runEffectsWithGuardsAndEnv_singleton_active_readMap _ _ _ _ _ _ _ _ _ flag] at h
    exact readStep stored h
  · rw [runEffectsWithGuardsAndEnv_singleton_inactive_readMap _ _ _ _ _ _ _ _ _ flag rfl] at h
    exact (Except.ok.inj h).symm

private theorem equalSelf {ctx : EvalContext} {env : EvalEnv} {a b : Expr key} {who : Account}
    {v : _root_.Bool} (left : a.eval ctx env = .ok who) (right : b.eval ctx env = .ok who)
    (h : (equalKey a b).eval ctx env = .ok v) : v = _root_.Bool.true := by
  have part (index : Nat) {r : _root_.Bool}
      (h : (Expr.eq (.bytesField a index) (.bytesField b index)).eval ctx env = .ok r) :
      r = _root_.Bool.true := by
    have alike : (Expr.bytesField b index).eval ctx env =
        (Expr.bytesField a index).eval ctx env := by
      rw [Expr.eval, Expr.eval, left, right]
    rw [Expr.eval, alike] at h
    obtain ⟨x, one, h⟩ := acceptedBind h
    obtain ⟨y, two, h⟩ := acceptedBind h
    cases Except.ok.inj (one.symm.trans two)
    rw [← Except.ok.inj h, sameValue_native_eq, beq_self_eq_true]
  unfold equalKey at h
  rw [Expr.eval] at h
  obtain ⟨c, first, h⟩ := acceptedBind h
  obtain ⟨y, second, h⟩ := acceptedBind h
  obtain ⟨_, _, h⟩ := acceptedBind h
  rw [← Except.ok.inj h, part 0 first, part 1 second]
  rfl

private theorem different {ctx : EvalContext} {env : EvalEnv} {a b : Account}
    (left : sender.eval ctx env = .ok a) (right : receiver.eval ctx env = .ok b)
    (h : (Expr.boolXor (equalKey sender receiver) (.bool _root_.Bool.true)).eval ctx env =
      .ok _root_.Bool.true) : a ≠ b := by
  intro alike
  subst alike
  rw [Expr.eval] at h
  obtain ⟨v, compared, h⟩ := acceptedBind h
  cases equalSelf left right compared
  obtain ⟨_, literal, h⟩ := acceptedBind h
  rw [Expr.eval] at literal
  cases literal
  cases h

private theorem active {ctx : EvalContext} {env : EvalEnv} {state : LedgerState} {book : Book}
    {issued : Nat} {guard : Expr .bool} {k : Expr key} {v : Expr coin}
    {result : EvalEnv × LedgerState} (stored : Stored state book issued)
    (on : guard.eval ctx env = .ok _root_.Bool.true)
    (h : runEffectsWithGuardsAndEnv ctx [.writeMap "balances" key coin k v] [some guard]
      env state = .ok result) :
    ∃ who n after, k.eval ctx env = .ok who ∧ v.eval ctx env = .ok n ∧ result = (env, after) ∧
      Stored after (updateAssoc who n book) issued ∧ after.cells = state.cells := by
  rw [runEffectsWithGuardsAndEnv_singleton_active_writeMap _ _ _ _ _ _ _ _ _ on] at h
  exact writeStep stored h

private theorem oldBalance {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {book : Book} {issued : Nat} {d guard : String} {k : Expr key} {who : Account}
    {result : EvalEnv × LedgerState} (stored : Stored state book issued)
    (target : k.eval ctx ((guard, .bool (book.lookup who).isSome) :: env) = .ok who)
    (h : runEffectsWithGuardsAndEnv ctx [.readMap "balances" d key coin k] [some (.ref guard)]
      ((guard, .bool (book.lookup who).isSome) :: env) state = .ok result) :
    result = ((d, .uint 4294967295 (balance book who)) ::
      (guard, .bool (book.lookup who).isSome) :: env, state) := by
  obtain ⟨present, missing⟩ := guardedRead stored h
  cases found : book.lookup who with
  | none =>
    simp only [found] at missing ⊢
    rw [missing rfl, balance, found]
    rfl
  | some n =>
    simp only [found] at present target ⊢
    obtain ⟨other, m, where_, value, is⟩ := present rfl
    cases Except.ok.inj (target.symm.trans where_)
    cases Option.some.inj (found.symm.trans value)
    rw [is, balance, found]
    rfl

private theorem summands {ctx : EvalContext} {env : EvalEnv} {name : String} {y : Nat}
    (h : (plus name).eval ctx env = .ok y) :
    ∃ x n, (Expr.ref (ty := coin) name).eval ctx env = .ok x ∧ amount.eval ctx env = .ok n := by
  unfold plus at h
  cases sum : (Expr.uadd (Expr.ref (ty := coin) name) amount).eval ctx env with
  | error => rw [Expr.eval, sum] at h; contradiction
  | ok =>
    rw [Expr.eval] at sum
    obtain ⟨x, left, sum⟩ := acceptedBind sum
    obtain ⟨n, right, _⟩ := acceptedBind sum
    exact ⟨x, n, left, right⟩

theorem transferRun {ctx : EvalContext} {inputs outputs : EvalEnv} {before after : LedgerState}
    {book : Book} {issued : Nat} (stored : Stored before book issued)
    (h : transfer.run ctx inputs before = .ok (outputs, after)) :
    ∃ env a b n book', a ≠ b ∧ sender.eval ctx env = .ok a ∧ receiver.eval ctx env = .ok b ∧
      held.eval ctx env = .ok (balance book a) ∧
      (Expr.ref (ty := coin) "into").eval ctx env = .ok (balance book b) ∧
      amount.eval ctx env = .ok n ∧
      Writes ctx env (transfer.effects.drop 6) book issued book' issued ∧
      Stored after book' issued ∧ sender.eval ctx inputs = .ok a ∧
      receiver.eval ctx inputs = .ok b ∧ amount.eval ctx inputs = .ok n ∧
      after.cells = before.cells := by
  obtain ⟨last, he⟩ := entered transferShape.2.2.2 h
  replace stored : Stored before.resetCallEffects book issued := ⟨stored.balances, stored.supply⟩
  rw [transferShape.2.1, transferShape.2.2.1] at he
  simp [runEffectsWithGuardsAndEnv, transferEffects, transferGuards, List.zipIdx,
    runGuardedEffectStep_unguarded_require, runGuardedEffectStep_unguarded_readMap,
    runGuardedEffectStep_unguarded_readMember, runGuardedEffectStep_unguarded_writeMap,
    runEffectsWithEnv_singleton] at he
  obtain ⟨_, one, he⟩ := acceptedBind he
  obtain ⟨_, rfl⟩ := requireStep one
  obtain ⟨_, two, he⟩ := acceptedBind he
  obtain ⟨apart, rfl⟩ := requireStep two
  obtain ⟨_, three, he⟩ := acceptedBind he
  obtain ⟨a, m, fromKey, found, rfl⟩ := readStep stored three
  obtain ⟨_, four, he⟩ := acceptedBind he
  obtain ⟨enough, rfl⟩ := requireStep four
  obtain ⟨_, five, he⟩ := acceptedBind he
  obtain ⟨b, toKey, rfl⟩ := memberStep stored five
  obtain ⟨_, six, he⟩ := acceptedBind he
  obtain rfl := oldBalance (k := receiver) (d := "into") (guard := "listed") stored
    ((skip rfl).trans toKey) (by simpa [runEffectsWithGuardsAndEnv] using six)
  obtain ⟨_, seven, eight⟩ := acceptedBind he
  have on : covered.eval ctx (("into", .uint 4294967295 (balance book b)) ::
      ("listed", .bool (book.lookup b).isSome) :: ("held", .uint 4294967295 m) :: inputs) =
      .ok _root_.Bool.true := by
    rw [← enough]
    simp [covered, Expr.eval, List.lookup_cons]
  obtain ⟨a', left, middle, fromKey', debit, rfl, stored', cells⟩ :=
    active stored on (by simpa [runEffectsWithGuardsAndEnv] using seven)
  obtain ⟨b', right, _, toKey', credit, final, stored'', cells'⟩ := writeStep stored' eight
  cases final
  dsimp only at fromKey toKey fromKey' toKey'
  obtain rfl : a' = a := Except.ok.inj
    (fromKey'.symm.trans (by rw [skip, skip, skip, fromKey] <;> rfl))
  obtain rfl : b' = b := Except.ok.inj (toKey'.symm.trans (by rw [skip, skip, toKey] <;> rfl))
  obtain ⟨x, n, into, paid⟩ := summands credit
  cases newest into
  have spent := debit
  rw [Expr.eval] at spent
  obtain ⟨x, available, _⟩ := acceptedBind spent
  cases newest ((skip rfl).symm.trans ((skip rfl).symm.trans available))
  refine ⟨_, _, _, n, _, different fromKey ((skip rfl).symm.trans toKey) apart, fromKey', toKey',
    ?_, into, paid, ?_, stored'', fromKey, (skip rfl).symm.trans toKey,
    by rw [← paid, skip, skip, skip] <;> rfl, cells'.trans cells⟩
  · rw [available, balance, found]
    rfl
  · rw [transferShape.2.1]
    exact .put fromKey' debit (.put toKey' credit .done)

private theorem writesUnique {ctx : EvalContext} {env : EvalEnv} {effects : List Effect}
    {book after : Book} {issued next : Nat} (writes : Writes ctx env effects book issued after next)
    (unique : (book.map Prod.fst).Nodup) : (after.map Prod.fst).Nodup := by
  induction writes with
  | done => exact unique
  | put _ _ _ ih => exact ih (distinct _ _ _ unique)
  | issue _ _ ih => exact ih unique

theorem transferSound {ctx : EvalContext} {inputs outputs : EvalEnv} {before after : LedgerState}
    {book : Book} {issued : Nat} (sound : Sound before book issued)
    (h : transfer.run ctx inputs before = .ok (outputs, after)) :
    ∃ book', Sound after book' issued := by
  obtain ⟨env, a, b, n, book', apart, fromKey, toKey, available, prior, paid, writes, stored, _⟩ :=
    transferRun sound.toStored h
  exact ⟨book', stored, writesUnique writes sound.unique,
    (transferConserves sound.unique sound.balanced apart fromKey toKey available prior paid
      writes).1⟩

theorem transferMoves {ctx : EvalContext} {inputs outputs : EvalEnv} {before after : LedgerState}
    {book : Book} {issued : Nat} (sound : Sound before book issued)
    (h : transfer.run ctx inputs before = .ok (outputs, after)) :
    ∃ a b n book', sender.eval ctx inputs = .ok a ∧ receiver.eval ctx inputs = .ok b ∧
      amount.eval ctx inputs = .ok n ∧ a ≠ b ∧ n ≤ balance book a ∧ Sound after book' issued ∧
      balance book' a = balance book a - n ∧ balance book' b = balance book b + n ∧
      ∀ who, who ≠ a → who ≠ b → balance book' who = balance book who := by
  obtain ⟨env, a, b, n, book', apart, fromKey, toKey, available, prior, paid, writes, stored,
    asked, asked', asked'', _⟩ := transferRun sound.toStored h
  have kept := (transferConserves sound.unique sound.balanced apart fromKey toKey available prior
    paid writes).1
  have unique := writesUnique writes sound.unique
  rw [transferShape.2.1] at writes
  cases writes with
  | put debitKey debit rest =>
    cases Except.ok.inj (fromKey.symm.trans debitKey)
    cases rest with
    | put creditKey credit final =>
      cases Except.ok.inj (toKey.symm.trans creditKey)
      cases final
      obtain ⟨enough, spent⟩ := subtracted available paid debit
      cases spent
      cases added prior paid credit
      refine ⟨a, b, n, _, asked, asked', asked'', apart, enough, ⟨stored, unique, kept⟩, ?_,
        newBalance _ _ _, fun who notSender notReceiver => ?_⟩
      · rw [other _ _ apart, newBalance]
      · rw [other _ _ notReceiver, other _ _ notSender]

theorem mintRun {ctx : EvalContext} {inputs outputs : EvalEnv} {before after : LedgerState}
    {book : Book} {issued : Nat} (stored : Stored before book issued)
    (h : mint.run ctx inputs before = .ok (outputs, after)) :
    ∃ env to n book', recipient.eval ctx env = .ok to ∧
      (Expr.ref (ty := coin) "old").eval ctx env = .ok (balance book to) ∧
      supply.eval ctx env = .ok issued ∧ amount.eval ctx env = .ok n ∧
      amount.eval ctx inputs = .ok n ∧
      Writes ctx env (mint.effects.drop 6) book issued book' (issued + n) ∧
      Stored after book' (issued + n) ∧
      after.cells.lookup "owner" = before.cells.lookup "owner" := by
  obtain ⟨last, he⟩ := entered mintShape.2.2.2 h
  replace stored : Stored before.resetCallEffects book issued := ⟨stored.balances, stored.supply⟩
  rw [mintShape.2.1, mintShape.2.2.1] at he
  simp [runEffectsWithGuardsAndEnv, mintEffects, mintGuards, List.zipIdx,
    runGuardedEffectStep_unguarded_require, runGuardedEffectStep_unguarded_readCell,
    runGuardedEffectStep_unguarded_readMember, runEffectsWithEnv_singleton] at he
  obtain ⟨_, one, he⟩ := acceptedBind he
  obtain ⟨owner, _, rfl⟩ := ownerStep one
  obtain ⟨_, two, he⟩ := acceptedBind he
  obtain rfl := supplyStep stored two
  obtain ⟨_, three, he⟩ := acceptedBind he
  obtain ⟨_, rfl⟩ := requireStep three
  obtain ⟨_, four, he⟩ := acceptedBind he
  obtain ⟨enough, rfl⟩ := requireStep four
  obtain ⟨_, five, he⟩ := acceptedBind he
  obtain ⟨to, toKey, rfl⟩ := memberStep stored five
  obtain ⟨_, six, he⟩ := acceptedBind he
  obtain rfl := oldBalance (k := recipient) (d := "old") (guard := "known") stored
    ((skip rfl).trans toKey) (by simpa [runEffectsWithGuardsAndEnv] using six)
  obtain ⟨_, seven, eight⟩ := acceptedBind he
  have on : fits.eval ctx (("old", .uint 4294967295 (balance book to)) ::
      ("known", .bool (book.lookup to).isSome) :: ("before", .uint 4294967295 issued) ::
      ("expected", .bytes 32 owner) :: inputs) = .ok _root_.Bool.true := by
    rw [← enough]
    simp [fits, Expr.eval, List.lookup_cons]
  obtain ⟨to', n', middle, toKey', credit, rfl, stored', cells⟩ :=
    active stored on (by simpa [runEffectsWithGuardsAndEnv] using seven)
  have issue := runEffectsWithGuardsAndEnv_singleton_active_writeCell ctx _ middle "supply" coin
    (plus "before") fits on
  rw [show runEffectsWithGuardsAndEnv ctx [.writeCell "supply" coin (plus "before")] [some fits] _
    middle = .ok (last, after) by simpa [runEffectsWithGuardsAndEnv] using eight] at issue
  obtain ⟨next, _, raised, final, stored'', owner'⟩ := issueStep stored' issue.symm
  cases final
  cases Except.ok.inj (toKey'.symm.trans ((skip rfl).trans ((skip rfl).trans toKey)))
  obtain ⟨x, n, old, paid⟩ := summands credit
  cases newest old
  obtain ⟨x, _, prior, _⟩ := summands raised
  cases newest ((skip rfl).symm.trans ((skip rfl).symm.trans prior))
  cases added prior paid raised
  have asked : amount.eval ctx inputs = .ok n := by
    rw [← paid, skip, skip, skip, skip] <;> rfl
  refine ⟨_, to, n, _, toKey', old, prior, paid, asked, ?_, stored'',
    owner'.trans (by rw [cells]; rfl)⟩
  rw [mintShape.2.1]
  exact .put toKey' credit (.issue raised .done)

theorem mintSound {ctx : EvalContext} {inputs outputs : EvalEnv} {before after : LedgerState}
    {book : Book} {issued : Nat} (sound : Sound before book issued)
    (h : mint.run ctx inputs before = .ok (outputs, after)) :
    ∃ book' n, amount.eval ctx inputs = .ok n ∧ Sound after book' (issued + n) := by
  obtain ⟨env, to, n, book', target, old, prior, paid, asked, writes, stored, _⟩ :=
    mintRun sound.toStored h
  exact ⟨book', n, asked, stored, writesUnique writes sound.unique,
    (mintConserves sound.unique sound.balanced target old prior paid writes).1⟩

def deployment := Mine.constructor.get rfl

theorem deploymentShape : deployment.initializers.map (·.state) = ["owner", "supply"] ∧
    deployment.mapInserts.length = 0 ∧ deployment.actions.length = 0 := ⟨rfl, rfl, rfl⟩

theorem deploymentSound {ctx : EvalContext} {inputs : EvalEnv} {state : LedgerState}
    (h : deployment.run ctx inputs Mine.state = .ok state) : Sound state [] 0 := by
  obtain ⟨_, start, initialized, defaults, writes, actions⟩ :=
    (Constructor.run_iff _ _ _ _ _).mp h
  cases Except.ok.inj defaults
  cases Except.ok.inj actions
  obtain ⟨_, owner, writes⟩ := acceptedBind writes
  obtain ⟨_, zero, writes⟩ := acceptedBind writes
  cases writes
  obtain ⟨_, _, owner⟩ := acceptedBind owner
  cases owner
  obtain ⟨n, value, zero⟩ := acceptedBind zero
  cases zero
  rw [Expr.eval] at value
  split at value <;> try contradiction
  cases value
  exact ⟨⟨rfl, rfl⟩, List.nodup_nil, rfl⟩

inductive Reached : LedgerState → Prop where
  | deployed {ctx : EvalContext} {inputs : EvalEnv} {state : LedgerState} :
      deployment.run ctx inputs Mine.state = .ok state → Reached state
  | called {ctx : EvalContext} {call : Entrypoint} {inputs outputs : EvalEnv}
      {before after : LedgerState} : Reached before → call ∈ Mine.entrypoints →
      call.run ctx inputs before = .ok (outputs, after) → Reached after

theorem alwaysBalanced {state : LedgerState} (reached : Reached state) :
    ∃ book issued, Sound state book issued := by
  induction reached with
  | deployed ran => exact ⟨[], 0, deploymentSound ran⟩
  | called _ listed ran ih =>
    obtain ⟨book, issued, sound⟩ := ih
    rw [operations, List.mem_cons, List.mem_singleton] at listed
    rcases listed with rfl | rfl
    · obtain ⟨book', n, _, kept⟩ := mintSound sound ran
      exact ⟨book', issued + n, kept⟩
    · obtain ⟨book', kept⟩ := transferSound sound ran
      exact ⟨book', issued, kept⟩

abbrev secret : Expr key := .ref "secret"

def IsKey (bytes : Account) := bytes.length = 32 ∧ ∀ byte ∈ bytes, byte < 256

private def packed (part : List Nat) : Nat := Id.run do
  let mut result := 0
  for (value, index) in part.zipIdx do
    result := result + value * 256 ^ index
  return result

private def number : List Nat → Nat
  | [] => 0
  | byte :: rest => byte + 256 * number rest

private theorem packedFrom (part : List Nat) (start result : Nat) :
    (part.zipIdx start).foldl (fun sum row => sum + row.1 * 256 ^ row.2) result =
      result + 256 ^ start * number part := by
  induction part generalizing start result with
  | nil => simp [number]
  | cons byte rest ih =>
    rw [List.zipIdx_cons, List.foldl_cons, ih, number, Nat.pow_succ, Nat.mul_add]
    dsimp only
    rw [Nat.mul_comm byte, Nat.mul_assoc]
    omega

private theorem packedNumber (part : List Nat) : packed part = number part := by
  have h := packedFrom part 0 0
  simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul] at h
  rw [← h]
  simp [packed]

private theorem numberSame {left right : List Nat} (long : left.length = right.length)
    (small : ∀ byte ∈ left, byte < 256) (small' : ∀ byte ∈ right, byte < 256)
    (h : number left = number right) : left = right := by
  induction left generalizing right with
  | nil => exact (List.length_eq_zero_iff.mp long.symm).symm
  | cons a left ih =>
    cases right with
    | nil => contradiction
    | cons b right =>
      obtain ⟨ha, left'⟩ := List.forall_mem_cons.mp small
      obtain ⟨hb, right'⟩ := List.forall_mem_cons.mp small'
      simp only [number] at h
      rw [ih (Nat.succ.inj long) left' right' (by omega), show a = b by omega]

private theorem equalBytes {ctx : EvalContext} {env : EvalEnv} {a b : Expr key} {x y : Account}
    (left : a.eval ctx env = .ok x) (right : b.eval ctx env = .ok y) (kx : IsKey x)
    (ky : IsKey y) (h : (equalKey a b).eval ctx env = .ok _root_.Bool.true) : x = y := by
  have part {index : Nat}
      (h : (Expr.eq (.bytesField a index) (.bytesField b index)).eval ctx env =
        .ok _root_.Bool.true) :
      packed ((x.drop ((1 - index) * 31)).take (min 31 (32 - (1 - index) * 31))) =
        packed ((y.drop ((1 - index) * 31)).take (min 31 (32 - (1 - index) * 31))) := by
    rw [Expr.eval, Expr.eval, Expr.eval, left, right] at h
    obtain ⟨p, one, h⟩ := acceptedBind h
    obtain ⟨q, two, h⟩ := acceptedBind h
    obtain ⟨_, is, one⟩ := acceptedBind one
    obtain ⟨_, is', two⟩ := acceptedBind two
    cases is
    cases is'
    dsimp only at one two
    split at one <;> try contradiction
    split at two <;> try contradiction
    have alike : p = q := by
      rw [sameValue_native_eq] at h
      exact beq_iff_eq.mp (Except.ok.inj h)
    exact (Except.ok.inj one).trans (alike.trans (Except.ok.inj two).symm)
  unfold equalKey at h
  rw [Expr.eval] at h
  obtain ⟨c, first, h⟩ := acceptedBind h
  obtain ⟨d, second, h⟩ := acceptedBind h
  obtain ⟨_, literal, h⟩ := acceptedBind h
  rw [Expr.eval] at literal
  cases literal
  obtain ⟨rfl, rfl⟩ : c = _root_.Bool.true ∧ d = _root_.Bool.true := by
    cases c <;> cases d <;> simp_all [Pure.pure, Except.pure]
  have top := part first
  have rest := part second
  simp only [packedNumber] at top rest
  have within {z : Account} (k : IsKey z) (from_ count : Nat) :
      ∀ byte ∈ (z.drop from_).take count, byte < 256 :=
    fun byte inside => k.2 byte (List.mem_of_mem_drop (List.mem_of_mem_take inside))
  have top := numberSame (by simp [kx.1, ky.1]) (within kx _ _) (within ky _ _) top
  have rest := numberSame (by simp [kx.1, ky.1]) (within kx _ _) (within ky _ _) rest
  simp only [Nat.sub_self, Nat.zero_mul, List.drop_zero, Nat.sub_zero, Nat.one_mul] at top rest
  have whole (z : Account) (k : IsKey z) : z = z.take 31 ++ (z.drop 31).take 1 := by
    rw [List.take_of_length_le (l := z.drop 31) (by simp [k.1]), List.take_append_drop]
  rw [whole x kx, whole y ky]
  exact congr (congrArg _ rest) top

private theorem refKey {ctx : EvalContext} {env : EvalEnv} {name : String} {bytes : Account}
    (h : (Expr.ref (ty := key) name).eval ctx env = .ok bytes) : IsKey bytes := by
  rw [Expr.eval] at h
  repeat' split at h
  all_goals try contradiction
  cases h
  rename_i good
  simp only [canonical_eq, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, decide_eq_true_eq] at good
  exact ⟨good.1, fun byte inside => Nat.lt_succ_of_le (good.2 byte inside)⟩

private theorem hashed {ctx : EvalContext} {env : EvalEnv} {digest : Account}
    (h : (Expr.persistentHash32 secret).eval ctx env = .ok digest) :
    ∃ s, secret.eval ctx env = .ok s ∧ ctx.persistentHash32 s = .ok digest ∧ IsKey digest := by
  rw [Expr.eval] at h
  obtain ⟨s, known, h⟩ := acceptedBind h
  obtain ⟨d, hash, h⟩ := acceptedBind h
  split at h <;> try contradiction
  rename_i good
  cases h
  simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', not_or, Decidable.not_not,
    Bool.not_eq_false, List.all_eq_true, decide_eq_true_eq] at good
  exact ⟨s, known, hash, good.1, fun byte inside => Nat.lt_succ_of_le (good.2 byte inside)⟩

private theorem operands {ctx : EvalContext} {env : EvalEnv} {a b : Expr key} {v : _root_.Bool}
    (h : (equalKey a b).eval ctx env = .ok v) :
    ∃ x y, a.eval ctx env = .ok x ∧ b.eval ctx env = .ok y := by
  unfold equalKey at h
  rw [Expr.eval] at h
  obtain ⟨_, first, _⟩ := acceptedBind h
  rw [Expr.eval, Expr.eval, Expr.eval] at first
  obtain ⟨_, left, first⟩ := acceptedBind first
  obtain ⟨_, right, _⟩ := acceptedBind first
  obtain ⟨x, left, _⟩ := acceptedBind left
  obtain ⟨y, right, _⟩ := acceptedBind right
  exact ⟨x, y, left, right⟩

private theorem newestKey {ctx : EvalContext} {env : EvalEnv} {d : String} {bytes v : Account}
    (h : (Expr.ref (ty := key) d).eval ctx ((d, .bytes 32 bytes) :: env) = .ok v) :
    v = bytes := by
  rw [Expr.eval, List.lookup_cons, beq_self_eq_true] at h
  simp only [Value.as] at h
  repeat' split at h
  all_goals try contradiction
  rename_i shown _
  split at shown <;> try contradiction
  cases shown
  exact (Except.ok.inj h).symm

theorem mintAuthorized {ctx : EvalContext} {inputs outputs : EvalEnv}
    {before after : LedgerState} (h : mint.run ctx inputs before = .ok (outputs, after)) :
    ∃ s owner, secret.eval ctx inputs = .ok s ∧ ctx.persistentHash32 s = .ok owner ∧
      before.cells.lookup "owner" = some (.bytes 32 owner) := by
  obtain ⟨_, he⟩ := entered mintShape.2.2.2 h
  rw [mintShape.2.1, mintShape.2.2.1] at he
  simp [runEffectsWithGuardsAndEnv, mintEffects, mintGuards, List.zipIdx,
    runGuardedEffectStep_unguarded_require, runGuardedEffectStep_unguarded_readCell,
    runEffectsWithEnv_singleton] at he
  obtain ⟨_, one, he⟩ := acceptedBind he
  obtain ⟨owner, stored, rfl⟩ := ownerStep one
  obtain ⟨_, two, he⟩ := acceptedBind he
  obtain ⟨_, _, _, _, rfl⟩ := cellStep two
  obtain ⟨_, three, _⟩ := acceptedBind he
  obtain ⟨matched, _⟩ := requireStep three
  dsimp only at matched
  obtain ⟨_, _, hash, known⟩ := operands matched
  have kept := refKey known
  cases newestKey ((skip rfl).symm.trans known)
  obtain ⟨s, given, hashes, digest⟩ := hashed hash
  cases equalBytes hash known digest kept matched
  exact ⟨s, owner, by rw [← given, skip, skip] <;> rfl, hashes, stored⟩

theorem ownerKept {ctx : EvalContext} {call : Entrypoint} {inputs outputs : EvalEnv}
    {before after : LedgerState} {book : Book} {issued : Nat} (sound : Sound before book issued)
    (listed : call ∈ Mine.entrypoints) (h : call.run ctx inputs before = .ok (outputs, after)) :
    after.cells.lookup "owner" = before.cells.lookup "owner" := by
  rw [operations, List.mem_cons, List.mem_singleton] at listed
  rcases listed with rfl | rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, kept⟩ := mintRun sound.toStored h
    exact kept
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cells⟩ :=
      transferRun sound.toStored h
    rw [cells]

end Mine.Accounting
