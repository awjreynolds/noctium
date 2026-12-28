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

private theorem other (a b : Account) (ne : a ≠ b) (n : Nat) (book : Book) :
    balance (updateAssoc b n book) a = balance book a := by
  unfold balance updateAssoc
  rw [List.lookup_cons, beq_false_of_ne ne]
  dsimp only
  congr 1
  induction book with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨k, v⟩ := row
    by_cases same : k = b
    · subst k
      simp [List.lookup_cons, beq_false_of_ne ne, ih]
    · simp [List.lookup_cons, same, ih]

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

theorem transferAuthorized {ctx : EvalContext} {inputs outputs : EvalEnv}
    {before after : LedgerState} (h : transfer.run ctx inputs before = .ok (outputs, after)) :
    authorized.eval ctx inputs = .ok _root_.Bool.true := by
  unfold Entrypoint.run at h
  split at h <;> try contradiction
  obtain ⟨published, hp, h⟩ := acceptedBind h
  obtain ⟨_, he, _⟩ := acceptedBind h
  unfold Circuit.run at hp
  dsimp only at hp
  split at hp <;> try contradiction
  split at hp <;> try contradiction
  obtain ⟨_, _, hp⟩ := acceptedBind hp
  obtain ⟨_, _, hp⟩ := acceptedBind hp
  obtain ⟨_, _, hp⟩ := acceptedBind hp
  rw [transferShape.2.2.2] at hp
  change (Except.ok [] : Except String EvalEnv) = Except.ok published at hp
  cases hp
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

end Mine.Accounting
