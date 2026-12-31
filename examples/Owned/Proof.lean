import Contract
import Noctium.Verification.EntryAcceptTactic
import Noctium.Verification.EntryTactic
import Noctium.Verification.FirstState

namespace Mine.Accounting
open Noctium Noctium.Verification.Entry Noctium.Verification.Outcomes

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
  simp [balance, lookup_update, ne]

private theorem newBalance (who : Account) (n : Nat) (book : Book) :
    balance (updateAssoc who n book) who = n := by
  simp [balance, lookup_update]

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
  [none, none, none, none, none, some (.ref "listed"), none, none]

theorem transferShape : transfer.name = "transfer" ∧ transfer.effects = transferEffects ∧
    transfer.effectGuards = transferGuards ∧ transfer.circuit.outputs = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem transferAuthorized {ctx : EvalContext} {inputs outputs : EvalEnv}
    {before after : LedgerState} (h : transfer.run ctx inputs before = .ok (outputs, after)) :
    authorized.eval ctx inputs = .ok _root_.Bool.true := by
  obtain ⟨_, _, _, _, _, published, ran, _⟩ := run_ok h
  rw [transferShape.2.1, transferShape.2.2.1] at ran
  rw [transferShape.2.2.2] at published
  cases published
  obtain ⟨_, _, first, _⟩ := run_cons ran
  exact (effect_require (run_plain first)).2.2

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
  [none, none, none, none, none, some (.ref "known"), none, none]

theorem mintShape : mint.name = "mint" ∧ mint.effects = mintEffects ∧
    mint.effectGuards = mintGuards ∧ mint.circuit.outputs = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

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
  cases writes with
  | put place credited rest =>
    cases rest with
    | issue raised final =>
      cases final
      open_value place
      open_value credited
      open_value raised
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
  cases writes with
  | put debitKey debited rest =>
    cases rest with
    | put creditKey credited final =>
      cases final
      open_value debitKey
      open_value creditKey
      open_value debited
      open_value credited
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

def Valid (book : Book) : Prop :=
  ∀ row ∈ book, (row.1.length = 32 ∧ ∀ byte ∈ row.1, byte ≤ 255) ∧ row.2 ≤ 4294967295

private theorem Valid.put {book : Book} {who : Account} {n : Nat} (valid : Valid book)
    (bytes : who.length = 32 ∧ ∀ byte ∈ who, byte ≤ 255) (small : n ≤ 4294967295) :
    Valid (updateAssoc who n book) :=
  List.forall_mem_cons.mpr ⟨⟨bytes, small⟩,
    fun row inside => valid row (List.mem_filter.mp inside).1⟩

structure Stored (state : LedgerState) (book : Book) (issued : Nat) : Prop where
  valid : Valid book
  small : issued ≤ 4294967295
  balances : state.maps.lookup "balances" = some (rows book)
  supply : state.cells.lookup "supply" = some (.uint 4294967295 issued)

structure Sound (state : LedgerState) (book : Book) (issued : Nat) : Prop
    extends Stored state book issued where
  unique : (book.map Prod.fst).Nodup
  balanced : total book = issued

private theorem lookupRows (book : Book) (who : Account) :
    (rows book).lookup (.bytes 32 who) = (book.lookup who).map (.uint 4294967295) := by
  induction book with
  | nil => rfl
  | cons row rest ih =>
    change ((Value.bytes 32 row.1, Value.uint 4294967295 row.2) :: rows rest).lookup _ = _
    rw [List.lookup_cons, pack_bytes_same, ih, List.lookup_cons]
    cases who == row.1 <;> rfl

private theorem updateRows (book : Book) (who : Account) (n : Nat) :
    updateAssoc (.bytes 32 who) (.uint 4294967295 n) (rows book) =
      rows (updateAssoc who n book) := by
  simp only [updateAssoc, rows, List.map_cons, List.filter_map]
  congr 2

private theorem stored_balance {book : Book} {who : Account} {n : Nat}
    (found : ((rows book).lookup (.bytes 32 who)).isSome = _root_.Bool.true →
      (rows book).lookup (.bytes 32 who) = some (.uint 4294967295 n))
    (missing : ((rows book).lookup (.bytes 32 who)).isSome = _root_.Bool.false → n = 0) :
    n = balance book who := by
  rw [lookupRows] at found missing
  cases held : book.lookup who with
  | none => simp [held, balance] at missing ⊢; exact missing
  | some => simpa [held, balance] using (found (by simp [held])).symm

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
  obtain ⟨valid, small, maps, cells⟩ := stored
  open_entry h
  cases stored_balance (fun _ => held_stored) (by simp [held_stored])
  cases stored_balance into_stored into_skipped
  have into_fits : Fits ctx coin (balance book receiver_value) :=
    fits_uint.mpr ⟨by decide, by omega, by omega⟩
  let env : EvalEnv := ("into", .uint 4294967295 (balance book receiver_value)) ::
    ("held", .uint 4294967295 (balance book sender_value)) :: inputs
  have from_ : sender.eval ctx env = .ok sender_value := by entry_known
  have to_ : receiver.eval ctx env = .ok receiver_value := by entry_known
  have available : held.eval ctx env = .ok (balance book sender_value) := by entry_known
  have prior : (Expr.ref (ty := coin) "into").eval ctx env = .ok (balance book receiver_value) := by
    entry_known
  have paid : amount.eval ctx env = .ok amount_value := by entry_known
  refine ⟨env, sender_value, receiver_value, amount_value, _, checked_2, from_, to_, available,
    prior, paid, ?_,
    ⟨(valid.put sender_fits balances_fits.1).put receiver_fits balances_fits_2.1, small,
      by simp [after_is, updateRows], by simp [after_is, cells]⟩, sender_given,
    receiver_given, amount_given, by simp [after_is]⟩
  rw [transferShape.2.1]
  exact .put from_ (known_usub available paid checked_3 (fits_uint.mpr ⟨by decide, balances_fits⟩))
    (.put to_ (known_sum prior paid (by decide) (by omega)
      (fits_uint.mpr ⟨by decide, balances_fits_2⟩)) .done)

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
    cases rest with
    | put creditKey credit final =>
      cases final
      open_value debitKey
      open_value creditKey
      open_value debit
      open_value credit
      refine ⟨a, b, n, _, asked, asked', asked'', apart, debit_bound, ⟨stored, unique, kept⟩, ?_,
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
  obtain ⟨valid, small, maps, cells⟩ := stored
  open_entry h
  cases stored_balance old_stored old_skipped
  have old_fits : Fits ctx coin (balance book to_value) :=
    fits_uint.mpr ⟨by decide, by omega, by omega⟩
  let env : EvalEnv := ("old", .uint 4294967295 (balance book to_value)) ::
    ("before", .uint 4294967295 issued) :: inputs
  have target : recipient.eval ctx env = .ok to_value := by entry_known
  have old : (Expr.ref (ty := coin) "old").eval ctx env = .ok (balance book to_value) := by
    entry_known
  have prior : supply.eval ctx env = .ok issued := by entry_known
  have paid : amount.eval ctx env = .ok amount_value := by entry_known
  refine ⟨env, to_value, amount_value, _, target, old, prior, paid, amount_given, ?_,
    ⟨valid.put to_fits balances_fits.1, supply_fits.1,
      by simp [after_is, updateRows], by simp [after_is]⟩, by simp [after_is]⟩
  rw [mintShape.2.1]
  exact .put target (known_sum old paid (by decide) (by omega)
      (fits_uint.mpr ⟨by decide, balances_fits⟩))
    (.issue (known_sum prior paid (by decide) (by omega)
      (fits_uint.mpr ⟨by decide, supply_fits⟩)) .done)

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
  obtain ⟨_, owner, writes⟩ := bind_ok.mp writes
  obtain ⟨_, zero, writes⟩ := bind_ok.mp writes
  cases writes
  obtain ⟨_, _, owner⟩ := bind_ok.mp owner
  cases owner
  obtain ⟨n, value, zero⟩ := bind_ok.mp zero
  cases zero
  rw [Expr.eval] at value
  split at value <;> try contradiction
  cases value
  exact ⟨⟨nofun, by decide, rfl, rfl⟩, List.nodup_nil, rfl⟩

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

theorem mintAuthorized {ctx : EvalContext} {inputs outputs : EvalEnv}
    {before after : LedgerState} (h : mint.run ctx inputs before = .ok (outputs, after)) :
    ∃ s owner, secret.eval ctx inputs = .ok s ∧ ctx.persistentHash32 s = .ok owner ∧
      before.cells.lookup "owner" = some (.bytes 32 owner) := by
  open_entry h
  exact ⟨secret_value, expected_value, secret_given, checked_1_hash, expected_stored⟩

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

private theorem coinFits {ctx : EvalContext} {n : Nat} (field : ctx.modulus = Field.modulus)
    (small : n ≤ 4294967295) : Fits ctx coin n :=
  fits_uint.mpr ⟨by decide, small, field ▸ Nat.lt_of_le_of_lt small (by decide +kernel)⟩

private theorem sumFits {ctx : EvalContext} {n : Nat} (field : ctx.modulus = Field.modulus)
    (small : n ≤ 4294967295) : Fits ctx (.uint (4294967295 + 4294967295)) n :=
  fits_uint.mpr ⟨by decide, by omega, (fits_uint.mp (coinFits field small)).2.2⟩

private theorem Valid.typed {ctx : EvalContext} {book : Book}
    (field : ctx.modulus = Field.modulus) (valid : Valid book) :
    TypedRows ctx key coin (rows book) := by
  intro row inside
  obtain ⟨⟨who, n⟩, listed, rfl⟩ := List.mem_map.mp inside
  exact ⟨who, n, rfl, fits_bytes.mpr (valid _ listed).1, coinFits field (valid _ listed).2⟩

private theorem listedOrZero (book : Book) (who : Account) :
    (((rows book).lookup (Value.pack key who)).isSome = _root_.Bool.false ∧ balance book who = 0) ∨
    (((rows book).lookup (Value.pack key who)).isSome = _root_.Bool.true ∧
      (rows book).lookup (Value.pack key who) = some (Value.pack coin (balance book who))) := by
  simp only [Value.pack, lookupRows]
  cases held : book.lookup who <;> simp [balance, held]

theorem transferAllowed {ctx : EvalContext} {before : LedgerState} {book : Book} {issued n : Nat}
    {code a b : List Nat} (field : ctx.modulus = Field.modulus) (sound : Sound before book issued)
    (code_fits : Fits ctx key code) (b_fits : Fits ctx key b) :
    (∃ result, transfer.run ctx [("secret", .bytes 32 code), ("sender", .bytes 32 a),
      ("receiver", .bytes 32 b), ("amount", .uint 4294967295 n)] before = .ok result) ↔
      ctx.persistentHash32 code = .ok a ∧ a ≠ b ∧ ∃ held, book.lookup a = some held ∧ n ≤ held := by
  have maps := sound.balances
  constructor
  · rintro ⟨⟨outputs, after⟩, ran⟩
    open_entry ran
    cases (ref_ok secret_given).1
    cases (ref_ok sender_given).1
    cases (ref_ok receiver_given).1
    cases (ref_ok amount_given).1
    rw [lookupRows] at held_stored
    obtain ⟨_, found, same⟩ := Option.map_eq_some_iff.mp held_stored
    cases same
    exact ⟨checked_1_hash, checked_2, _, found, checked_3⟩
  · rintro ⟨hash, apart, held, found, enough⟩
    have first := credit book a 0 sound.unique
    have second := credit (updateAssoc a 0 book) b 0 (distinct book a 0 sound.unique)
    rw [other b a apart.symm] at second
    have holds : balance book a = held := by simp [balance, found]
    have balanced := sound.balanced
    have small := sound.small
    obtain ⟨_, _, inside, _⟩ := List.lookup_eq_some_iff.mp found
    have a_bytes := (sound.valid (a, held) (by rw [inside]; simp)).1
    have a_fits : Fits ctx key a := fits_bytes.mpr a_bytes
    have n_fits := coinFits (n := n) field (by omega)
    have held_fits := coinFits (n := held) field (by omega)
    have rest_fits := coinFits (n := held - n) field (by omega)
    have into_fits := coinFits (n := balance book b) field (by omega)
    have sum_fits := coinFits (n := balance book b + n) field (by omega)
    have wide_fits := sumFits (n := balance book b + n) field (by omega)
    have typed := sound.valid.typed field
    have typed_next : TypedRows ctx key coin
        (updateAssoc (Value.pack key a) (Value.pack coin (held - n)) (rows book)) :=
      updateRows book a (held - n) ▸ (sound.valid.put a_bytes (by omega)).typed field
    have held_stored : (rows book).lookup (Value.pack key a) = some (Value.pack coin held) := by
      simp [Value.pack, lookupRows, found]
    rcases listedOrZero book b with ⟨unlisted, zero⟩ | ⟨listed, into_stored⟩
    · rw [zero] at into_fits sum_fits wide_fits
      accept_entry
    · accept_entry

theorem mintAllowed {ctx : EvalContext} {before : LedgerState} {book : Book} {issued n : Nat}
    {code owner to : List Nat} (field : ctx.modulus = Field.modulus)
    (sound : Sound before book issued)
    (stored : before.cells.lookup "owner" = some (.bytes 32 owner))
    (code_fits : Fits ctx key code) (owner_fits : Fits ctx key owner) (to_fits : Fits ctx key to) :
    (∃ result, mint.run ctx [("secret", .bytes 32 code), ("to", .bytes 32 to),
      ("amount", .uint 4294967295 n)] before = .ok result) ↔
      ctx.persistentHash32 code = .ok owner ∧ issued + n ≤ 4294967295 := by
  have maps := sound.balances
  have cells := sound.supply
  constructor
  · rintro ⟨⟨outputs, after⟩, ran⟩
    open_entry ran
    cases (ref_ok secret_given).1
    cases (ref_ok amount_given).1
    exact ⟨checked_1_hash, supply_fits.1⟩
  · rintro ⟨hash, enough⟩
    have part := credit book to 0 sound.unique
    have balanced := sound.balanced
    have n_fits := coinFits (n := n) field (by omega)
    have issued_fits := coinFits (n := issued) field (by omega)
    have next_fits := coinFits (n := issued + n) field enough
    have next_wide := sumFits (n := issued + n) field enough
    have old_fits := coinFits (n := balance book to) field (by omega)
    have sum_fits := coinFits (n := balance book to + n) field (by omega)
    have wide_fits := sumFits (n := balance book to + n) field (by omega)
    have typed := sound.valid.typed field
    rcases listedOrZero book to with ⟨unlisted, zero⟩ | ⟨listed, old_stored⟩
    · rw [zero] at old_fits sum_fits wide_fits
      accept_entry
    · accept_entry

theorem mintRule {ctx : EvalContext} {before : LedgerState} {book : Book} {issued : Nat}
    (secret owner to : Account) (quantity : Nat) (field : ctx.modulus = Field.modulus)
    (sound : Sound before book issued)
    (stored : before.cells.lookup "owner" = some (.bytes 32 owner))
    (secretFits : Fits ctx key secret) (ownerFits : Fits ctx key owner) (toFits : Fits ctx key to) :
    let call := mint.run ctx [("secret", .bytes 32 secret), ("to", .bytes 32 to),
      ("amount", .uint 4294967295 quantity)] before
    ((∃ result, call = .ok result) ↔
      ctx.persistentHash32 secret = .ok owner ∧ issued + quantity ≤ 4294967295) ∧
    ∀ outputs after, call = .ok (outputs, after) →
      outputs = [] ∧ after = setCell (setMap before.resetCallEffects "balances"
        (rows (updateAssoc to (balance book to + quantity) book)))
        "supply" (.uint 4294967295 (issued + quantity)) := by
  refine ⟨mintAllowed field sound stored secretFits ownerFits toFits, ?_⟩
  intro outputs after ran
  have maps := sound.balances
  have cells := sound.supply
  open_entry ran
  cases (ref_ok to_given).1
  cases (ref_ok amount_given).1
  cases stored_balance old_stored old_skipped
  exact ⟨outputs_are, by simpa only [updateRows] using after_is⟩

theorem transferRule {ctx : EvalContext} {before : LedgerState} {book : Book} {issued : Nat}
    (secret fromAccount toAccount : Account) (quantity : Nat)
    (field : ctx.modulus = Field.modulus) (sound : Sound before book issued)
    (secretFits : Fits ctx key secret) (toFits : Fits ctx key toAccount) :
    let call := transfer.run ctx [("secret", .bytes 32 secret), ("sender", .bytes 32 fromAccount),
      ("receiver", .bytes 32 toAccount), ("amount", .uint 4294967295 quantity)] before
    ((∃ result, call = .ok result) ↔
      ctx.persistentHash32 secret = .ok fromAccount ∧ fromAccount ≠ toAccount ∧
      ∃ held, book.lookup fromAccount = some held ∧ quantity ≤ held) ∧
    ∀ outputs after, call = .ok (outputs, after) →
      let debited := updateAssoc fromAccount (balance book fromAccount - quantity) book
      let credited := updateAssoc toAccount (balance book toAccount + quantity) debited
      outputs = [] ∧ after = setMap before.resetCallEffects "balances" (rows credited) := by
  refine ⟨transferAllowed field sound secretFits toFits, ?_⟩
  intro outputs after ran
  have maps := sound.balances
  open_entry ran
  cases (ref_ok sender_given).1
  cases (ref_ok receiver_given).1
  cases (ref_ok amount_given).1
  cases stored_balance (fun _ => held_stored) (by simp [held_stored])
  cases stored_balance into_stored into_skipped
  refine ⟨outputs_are, ?_⟩
  rw [after_is, updateRows, updateRows]
  simp [setMap, updateAssoc, List.filter_filter]

theorem firstState : Noctium.Verification.FirstState Mine fun (ownerHash : Account) => {
    allowed := ownerHash.length = 32 ∧ ∀ byte ∈ ownerHash, byte < 256
    ledger := {
      cells := [("supply", .uint 4294967295 0), ("owner", .bytes 32 ownerHash)]
      maps := [("balances", [])] } } := by
  refine .of_success ⟨List.replicate 32 0, by simp⟩ ?_ ?_
  · intro ctx field (hash : Account) bytes
    have given : Fits ctx key hash :=
      fits_bytes.mpr ⟨bytes.1, fun byte inside => Nat.le_of_lt_succ (bytes.2 byte inside)⟩
    exact accept_construction rfl rfl
      (initializes_cons (known_here given)
        (initializes_cons (known_uint (coinFits field (Nat.zero_le _))) initializes_nil)) rfl
  · intro ctx field (hash : Account) ledger ran
    obtain ⟨_, start, initialized, defaults, writes, _⟩ := (Constructor.run_iff _ _ _ _ _).mp ran
    cases Except.ok.inj defaults
    obtain ⟨_, owner, _⟩ := bind_ok.mp writes
    obtain ⟨held, given, _⟩ := bind_ok.mp owner
    have ⟨found, fits⟩ := ref_ok given
    cases Option.some.inj found
    have bytes := fits_bytes.mp fits
    exact ⟨bytes.1, fun byte inside => Nat.lt_succ_of_le (bytes.2 byte inside)⟩

end Mine.Accounting
