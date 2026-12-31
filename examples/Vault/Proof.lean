import Contract
import Noctium.Verification.EntryAcceptTactic
import Noctium.Verification.EntryTactic
import Noctium.Verification.FirstState

namespace Vault.Accounting
open Noctium Noctium.Verification.Entry Noctium.Verification.Outcomes

def deposit := Vault.entrypoints[0]'(by decide)
def withdraw := Vault.entrypoints[1]'(by decide)

abbrev Book := List (Nat × Nat)

def rows (book : Book) : List (Value × Value) :=
  book.map fun row => (.uint 255 row.1, .uint 65535 row.2)

structure Stored (state : LedgerState) (book : Book) (cap total : Nat) : Prop where
  balances : state.maps.lookup "balances" = some (rows book)
  limit : state.cells.lookup "limit" = some (.uint 65535 cap)
  sum : state.cells.lookup "total" = some (.uint 4294967295 total)
  capFits : cap ≤ 65535
  totalFits : total ≤ 4294967295
  valid : ∀ row ∈ book, row.1 ≤ 255 ∧ row.2 ≤ 65535

/-- Changes one balance and the total, keeping the limit and all other accounts. -/
def update (before : LedgerState) (book : Book) (account held total : Nat) : LedgerState :=
  setCell (setMap before.resetCallEffects "balances" (rows (updateAssoc account held book)))
    "total" (.uint 4294967295 total)

private theorem number {ctx : EvalContext} {maximum value : Nat}
    (field : ctx.modulus = Field.modulus) (bound : maximum ≤ 4294967295 + 65535)
    (small : value ≤ maximum) : Fits ctx (.uint maximum) value := by
  have wide : 4294967295 + 65535 < Field.modulus := by decide +kernel
  have scalar : 4294967295 + 65535 ≤ ScalarPolicy.maxUint := by decide
  exact fits_uint.mpr ⟨by omega, small, by omega⟩

theorem firstState : Noctium.Verification.FirstState Vault fun (cap : Nat) => {
    allowed := cap ≤ 65535
    ledger := {
      cells := [("total", .uint 4294967295 0), ("limit", .uint 65535 cap)]
      maps := [("balances", [])] } } := by
  refine .of_success ⟨(0 : Nat), by decide⟩ ?_ ?_
  · intro ctx field (cap : Nat) small
    have given := number field (by decide) (show cap ≤ 65535 from small)
    exact accept_construction rfl rfl
      (initializes_cons (known_here given)
        (initializes_cons (known_uint (number field (by decide) (Nat.zero_le 4294967295)))
          initializes_nil)) rfl
  · intro ctx _ (cap : Nat) ledger ran
    obtain ⟨_, _, _, _, writes, _⟩ := (Constructor.run_iff _ _ _ _ _).mp ran
    obtain ⟨_, limit, _⟩ := bind_ok.mp writes
    obtain ⟨_, given, _⟩ := bind_ok.mp limit
    obtain ⟨found, fits⟩ := ref_ok given
    cases Option.some.inj found
    exact (fits_uint.mp fits).2.1

private theorem lookupRows (book : Book) (account : Nat) :
    (rows book).lookup (.uint 255 account) = (book.lookup account).map (.uint 65535) := by
  induction book with
  | nil => rfl
  | cons row rest ih =>
    change ((Value.uint 255 row.1, Value.uint 65535 row.2) :: rows rest).lookup _ = _
    rw [List.lookup_cons, ih, List.lookup_cons]
    rw [show (Value.uint 255 account == Value.uint 255 row.1) = (account == row.1) from rfl]
    cases account == row.1 <;> rfl

private theorem updateRows (book : Book) (account held : Nat) :
    updateAssoc (.uint 255 account) (.uint 65535 held) (rows book) =
      rows (updateAssoc account held book) := by
  simp only [updateAssoc, rows, List.map_cons, List.filter_map]
  congr 2

private theorem Stored.typed {ctx : EvalContext} {state : LedgerState} {book : Book}
    {cap total : Nat} (stored : Stored state book cap total) (field : ctx.modulus = Field.modulus) :
    TypedRows ctx (.uint 255) (.uint 65535) (rows book) := by
  intro row inside
  obtain ⟨⟨account, held⟩, listed, rfl⟩ := List.mem_map.mp inside
  exact ⟨account, held, rfl, number field (by decide) (stored.valid _ listed).1,
    number field (by decide) (stored.valid _ listed).2⟩

theorem depositRule {ctx : EvalContext} {before : LedgerState} {book : Book} {cap total : Nat}
    (account amount : Nat) (field : ctx.modulus = Field.modulus)
    (stored : Stored before book cap total) :
    let call := deposit.run ctx
      [("account", .uint 255 account), ("amount", .uint 65535 amount)] before
    let old := (book.lookup account).getD 0
    let allowed := account ≤ 255 ∧ 0 < amount ∧ amount ≤ cap ∧
      old + amount ≤ 65535 ∧ total + amount ≤ 4294967295
    ((∃ result, call = .ok result) ↔ allowed) ∧
    ∀ outputs after, call = .ok (outputs, after) →
      outputs = [] ∧ after = update before book account (old + amount) (total + amount) := by
  have maps := stored.balances
  have limit := stored.limit
  have sum := stored.sum
  dsimp only
  constructor
  · constructor
    · rintro ⟨⟨outputs, after⟩, ran⟩
      open_entry ran
      cases (ref_ok account_given).1
      cases (ref_ok amount_given).1
      rw [lookupRows] at old_stored old_skipped
      cases found : book.lookup account <;> simp [found] at old_stored old_skipped ⊢ <;> omega
    · rintro ⟨accountFits, positive, below, room, enough⟩
      have typed := stored.typed field
      have key := number field (by decide) accountFits
      have capFits := number field (by decide) stored.capFits
      have sumFits := number field (by decide) stored.totalFits
      have amountFits := number field (by decide) (Nat.le_trans below stored.capFits)
      have next := number field (by decide) enough
      have wide := number (maximum := 4294967295 + 65535) (value := total + amount)
        field (by decide) (by omega)
      cases found : book.lookup account with
      | none =>
        have absent : ((rows book).lookup (.uint 255 account)).isSome = _root_.Bool.false := by
          simp [lookupRows, found]
        have empty := number field (by decide) (Nat.zero_le 65535)
        have credited : Fits ctx (.uint 65535) (0 + amount) := by rwa [Nat.zero_add]
        have added := number (maximum := 65535 + 65535) (value := 0 + amount)
          field (by decide) (by omega)
        accept_entry
      | some held =>
        have present : (rows book).lookup (.uint 255 account) = some (.uint 65535 held) := by
          simp [lookupRows, found]
        have listed := congrArg Option.isSome present
        simp [found] at room
        have old := number (maximum := 65535) (value := held) field (by decide) (by omega)
        have new := number field (by decide) room
        have added := number (maximum := 65535 + 65535) (value := held + amount)
          field (by decide) (by omega)
        accept_entry
  · intro outputs after ran
    open_entry ran
    cases (ref_ok account_given).1
    cases (ref_ok amount_given).1
    rw [lookupRows] at old_stored old_skipped
    cases found : book.lookup account <;> simp [found] at old_stored old_skipped <;>
      simp [update, updateRows, *]

theorem withdrawRule {ctx : EvalContext} {before : LedgerState} {book : Book} {cap total : Nat}
    (account amount : Nat) (field : ctx.modulus = Field.modulus)
    (stored : Stored before book cap total) :
    let call := withdraw.run ctx
      [("account", .uint 255 account), ("amount", .uint 65535 amount)] before
    ((∃ result, call = .ok result) ↔
      ∃ held, book.lookup account = some held ∧ amount ≤ held ∧ amount ≤ total) ∧
    ∀ outputs after, call = .ok (outputs, after) →
      outputs = [] ∧ ∃ held, book.lookup account = some held ∧
        after = update before book account (held - amount) (total - amount) := by
  have maps := stored.balances
  have sum := stored.sum
  dsimp only
  constructor
  · constructor
    · rintro ⟨⟨outputs, after⟩, ran⟩
      open_entry ran
      cases (ref_ok account_given).1
      cases (ref_ok amount_given).1
      rw [lookupRows] at held_stored
      obtain ⟨_, found, same⟩ := Option.map_eq_some_iff.mp held_stored
      cases same
      exact ⟨_, found, checked_1, by omega⟩
    · rintro ⟨held, found, enough, covered⟩
      obtain ⟨_, _, inside, _⟩ := List.lookup_eq_some_iff.mp found
      have ⟨keySmall, small⟩ := stored.valid (account, held) (by rw [inside]; simp)
      have key := number field (by decide) keySmall
      have value := number field (by decide) small
      have sumFits := number field (by decide) stored.totalFits
      have amountFits := number field (by decide) (Nat.le_trans enough small)
      have rest := number field (by decide) (Nat.le_trans (Nat.sub_le held amount) small)
      have next := number field (by decide) (Nat.le_trans (Nat.sub_le total amount) stored.totalFits)
      have typed := stored.typed field
      have present : (rows book).lookup (.uint 255 account) = some (.uint 65535 held) := by
        simp [lookupRows, found]
      accept_entry
  · intro outputs after ran
    open_entry ran
    cases (ref_ok account_given).1
    cases (ref_ok amount_given).1
    rw [lookupRows] at held_stored
    obtain ⟨_, found, same⟩ := Option.map_eq_some_iff.mp held_stored
    cases same
    exact ⟨outputs_are, _, found, by simpa only [update, updateRows] using after_is⟩

end Vault.Accounting
