import proofs.EligibilityEscrowPair

namespace Noctium.EligibilityEscrowPair

open Verification NativeRelation EligibilityEscrowAuthenticated
open EligibilityEscrowCompositionProof (attempt registry)

abbrev Submission := Request × Child
abbrev Owners := LedgerState × LedgerState

/-- Retain the exact submissions which committed, in order, and both final states. -/
def executeAll (ctx : EvalContext) : List Submission → Owners → List Submission × Owners
  | [], owners => ([], owners)
  | item :: rest, owners =>
    let result := attempt (submit ctx item.1 item.2) owners
    let tail := executeAll ctx rest result.2
    (if result.1 then item :: tail.1 else tail.1, tail.2)

def qualifies (h : Hash) (s : State) (item : Submission) : _root_.Bool :=
  let q := item.1
  decide (h [scalar 17, q.credential, q.beneficiary] = q.tag ∧
    s.registered = q.beneficiary ∧ s.registeredTag = q.tag ∧ s.used = Bool.false ∧
    0 < s.locked.val ∧ s.locked.val < 2^64 ∧ item.2 = linkedChild s q h)

theorem qualifies_iff (a : Artifacts) (h : Hash) (s : State) (item : Submission) :
    qualifies h s item = Bool.true ↔
    (∃ e, Verified a h item.1 s e) ∧ item.2 = linkedChild s item.1 h := by
  rw [verified_iff]
  simp only [qualifies, decide_eq_true_eq, Eligible, and_assoc]

variable {ctx : EvalContext} {h : Hash}

theorem spent_suffix (modulus : ctx.modulus = Field.modulus)
    (s : State) (vaultState : LedgerState) (items : List Submission) :
    let owners := (registryStateFor s.registered.val s.registeredTag.val Bool.true, vaultState)
    executeAll ctx items owners = ([], owners) := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    let q := item.1
    have small (x : Scalar) : x.val < ctx.modulus := modulus.symm ▸ x.isLt
    have canonical : EligibilityRegistryVerification.Canonical ctx q.beneficiary.val q.tag.val
        q.credential.val := ⟨modulus, small _, small _, small _⟩
    let spent := registryStateFor s.registered.val s.registeredTag.val Bool.true
    have failed : attempt (submit ctx q item.2) (spent, vaultState) = (Bool.false, spent, vaultState) := by
      unfold attempt submit composedWith
      cases run : registry.run ctx (registryInputsFor q.beneficiary.val q.tag.val q.credential.val)
          spent with
      | error _ => rfl
      | ok result =>
        obtain ⟨outputs, after⟩ := result
        have impossible := ((EligibilityRegistryVerification.authorize_iff (used := Bool.true)
          canonical (small s.registered) (small s.registeredTag) outputs after).mp run).2.2.2.1
        contradiction
    change executeAll ctx (item :: rest) (spent, vaultState) = _
    rw [executeAll, failed]
    exact ih

/-- Source replay and a first-match search agree on the entire committed
list and final states. Each request has its own opening, credential and child. -/
theorem first_qualified (a : Artifacts) (s : State)
    (positive : 0 < s.locked.val) (bound : s.locked.val < 2^64)
    (items : List Submission) (agreement : ∀ item ∈ items, Agreement ctx h item.1) :
    executeAll ctx items s.before =
      match items.find? (qualifies h s) with
      | none => ([], s.before)
      | some item => ([item], s.after item.1) := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    have current := agreement item List.mem_cons_self
    have tail := ih (fun x hx => agreement x (List.mem_cons_of_mem _ hx))
    rw [executeAll, funded_iff a current s positive bound item.2, List.find?_cons]
    simp only [← qualifies_iff a h s item]
    cases ok : qualifies h s item with
    | «false» => simpa only [Bool.false_eq_true, ite_false] using tail
    | «true» =>
      have done : executeAll ctx rest (s.after item.1) = ([], s.after item.1) :=
        spent_suffix current.registryHash.modulus s _ rest
      simp only [ite_true, done]

/-- Observe only the two final ledgers. The winning submission, attempt count,
failure details, transaction headers and timing are outside this observer. -/
def publicPayout (s : State) : Owners :=
  (registryStateFor s.registered.val s.registeredTag.val Bool.true,
   vaultStateAfterFor s.address.bytes s.locked.val s.registered.val)

theorem final_ledgers (a : Artifacts) (s : State)
    (positive : 0 < s.locked.val) (bound : s.locked.val < 2^64)
    (items : List Submission) (agreement : ∀ item ∈ items, Agreement ctx h item.1) :
    (executeAll ctx items s.before).2 =
      if items.any (qualifies h s) then publicPayout s else s.before := by
  rw [first_qualified a s positive bound items agreement, ← List.isSome_find?]
  cases found : items.find? (qualifies h s) with
  | none => rfl
  | some item =>
    have ok := List.find?_some found
    simp only [qualifies, decide_eq_true_eq] at ok
    change s.after item.1 = publicPayout s
    simp only [State.after, publicPayout, ← ok.2.1]

/-- For fixed initial ledgers, the exact information visible in their final
values is whether any submission qualified. No equality of secrets is assumed. -/
theorem final_ledgers_eq_iff (a : Artifacts) (s : State)
    (positive : 0 < s.locked.val) (bound : s.locked.val < 2^64)
    (left right : List Submission)
    (agreeLeft : ∀ item ∈ left, Agreement ctx h item.1)
    (agreeRight : ∀ item ∈ right, Agreement ctx h item.1) :
    (executeAll ctx left s.before).2 = (executeAll ctx right s.before).2 ↔
      left.any (qualifies h s) = right.any (qualifies h s) := by
  have distinct : publicPayout s ≠ s.before := by
    intro same
    have locked := congrArg (fun owners : Owners => owners.2.cells.lookup "locked") same
    change some (Value.uint (2^64 - 1) 0) = some (Value.uint (2^64 - 1) s.locked.val) at locked
    have zero := (Value.uint.inj (Option.some.inj locked)).2
    omega
  rw [final_ledgers a s positive bound left agreeLeft,
      final_ledgers a s positive bound right agreeRight]
  cases left.any (qualifies h s) <;> cases right.any (qualifies h s) <;>
    simp [distinct, Ne.symm distinct]

/-- The observer samples both ledgers after every attempt, including failures.
Each sample is the result of executing the corresponding prefix. -/
def ledgerTrace (ctx : EvalContext) (s : State) (items : List Submission) : List Owners :=
  (List.range items.length).map fun i => (executeAll ctx (items.take (i + 1)) s.before).2

private theorem prefix_paid (items : List Submission) (p : Submission → _root_.Bool)
    (i : Nat) (inside : i < items.length) :
    (items.take (i + 1)).any p = Bool.true ↔ items.findIdx p ≤ i := by
  rw [List.any_eq_true, ← List.findIdx_lt_length, List.findIdx_take, List.length_take]
  omega

/-- A trace exposes the number of attempts and the first qualifying index.
The list length doubles as the index when there is no qualifying request. -/
theorem ledgerTrace_eq_iff (a : Artifacts) (s : State)
    (positive : 0 < s.locked.val) (bound : s.locked.val < 2^64)
    (left right : List Submission)
    (agreeLeft : ∀ item ∈ left, Agreement ctx h item.1)
    (agreeRight : ∀ item ∈ right, Agreement ctx h item.1) :
    ledgerTrace ctx s left = ledgerTrace ctx s right ↔
      left.length = right.length ∧
      left.findIdx (qualifies h s) = right.findIdx (qualifies h s) := by
  let p := qualifies h s
  have samples (lengths : left.length = right.length) :
      ledgerTrace ctx s left = ledgerTrace ctx s right ↔
      ∀ i < left.length, (left.findIdx p ≤ i ↔ right.findIdx p ≤ i) := by
    unfold ledgerTrace
    rw [← lengths, List.map_inj_left]
    simp only [List.mem_range]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro inside
    rw [final_ledgers_eq_iff a s positive bound _ _
      (fun x hx => agreeLeft x ((List.take_sublist _ _).subset hx))
      (fun x hx => agreeRight x ((List.take_sublist _ _).subset hx))]
    rw [← prefix_paid left p i inside, ← prefix_paid right p i (lengths ▸ inside)]
    exact Bool.eq_iff_iff
  constructor
  · intro same
    have lengths : left.length = right.length := by
      simpa only [ledgerTrace, List.length_map, List.length_range] using congrArg List.length same
    refine ⟨lengths, ?_⟩
    have equal := (samples lengths).mp same
    have hl : left.findIdx p ≤ left.length := List.findIdx_le_length
    have hr : right.findIdx p ≤ right.length := List.findIdx_le_length
    change left.findIdx p = right.findIdx p
    rcases Nat.lt_trichotomy (left.findIdx p) (right.findIdx p) with lt | eq | gt
    · exact absurd ((equal _ (by omega : left.findIdx p < left.length)).mp (Nat.le_refl _)) (by omega)
    · exact eq
    · exact absurd ((equal _ (by omega : right.findIdx p < left.length)).mpr (Nat.le_refl _)) (by omega)
  · rintro ⟨lengths, same⟩
    apply (samples lengths).mpr
    intro i _
    change left.findIdx p = right.findIdx p at same
    rw [same]

/-- Moving one rejection before the winning request changes the first
observation, even though the final ledgers and number of attempts agree. -/
theorem reordered_attempts (a : Artifacts) (s : State)
    (positive : 0 < s.locked.val) (bound : s.locked.val < 2^64)
    (winner miss : Submission)
    (yes : qualifies h s winner = Bool.true) (no : qualifies h s miss = Bool.false)
    (agreeWinner : Agreement ctx h winner.1) (agreeMiss : Agreement ctx h miss.1) :
    (executeAll ctx [winner, miss] s.before).2 = (executeAll ctx [miss, winner] s.before).2 ∧
      ledgerTrace ctx s [winner, miss] ≠ ledgerTrace ctx s [miss, winner] := by
  have l : ∀ x ∈ [winner, miss], Agreement ctx h x.1 := by
    simp [agreeWinner, agreeMiss]
  have r : ∀ x ∈ [miss, winner], Agreement ctx h x.1 := by
    simp [agreeWinner, agreeMiss]
  rw [final_ledgers_eq_iff a s positive bound _ _ l r, ne_eq,
      ledgerTrace_eq_iff a s positive bound _ _ l r]
  simp [yes, no, List.findIdx_cons]

end Noctium.EligibilityEscrowPair
