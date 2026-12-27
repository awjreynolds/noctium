import Noctium.Verification.FlatImpact
import Noctium.Backend.Impact

namespace Noctium.Verification.ImpactGroupFraming

open NativeRelation ImpactStatementPayload ImpactNoopPreview

private inductive Need where
  | word (more : Nat)
  | aligned
  | atom (more : Nat)
  | key
  | state

private def operands (tag : Nat) : Option (List Need) :=
  if tag = 0x0c ∨ tag = 0x0d then some [.aligned]
  else if tag = 0x10 ∨ tag = 0x11 then some [.state]
  else if tag = 0x0e ∨ tag = 0x0f ∨ tag = 0x12 ∨ tag = 0x13 ∨
      tag = 0x16 ∨ tag = 0x17 then some [.word 0]
  else if 0x50 ≤ tag ∧ tag < 0x90 then some (List.replicate (tag % 16 + 1) .key)
  else if (0 < tag ∧ tag ≤ 0x1a) ∨ (0x30 ≤ tag ∧ tag < 0x50) ∨
      (0x90 ≤ tag ∧ tag < 0xb0) ∨ tag = 0xff then some []
  else none

private def counted (request : Nat → Need) : Nat → List Need
  | 0 => []
  | n+1 => [request n]

private def aligned (n : Nat) : Option (List Need) :=
  if n < 2^32 then some (counted .atom n) else none

private def advance : Need → Nat → Option (List Need)
  | .word more, _ => some (counted .word more)
  | .aligned, n => aligned n
  | .atom more, n =>
    if n = Field.modulus - 1 ∨ n = Field.modulus - 2 then some (counted .atom more ++ [.word 0])
    else if n < 2^32 then some (counted .atom more ++ counted .word ((n+30)/31))
    else none
  | .key, n => if n = Field.modulus - 1 then some [] else aligned n
  | .state, n =>
    if n = 0 then some []
    else if n = 1 then some [.aligned]
    else if n = 2 then some []
    else if n = 18 then some [.aligned, .state]
    else if n = 19 then some [.state]
    else if n = 35 then some [.state, .state]
    else if n = 51 then some [.state, .state, .state]
    else if n % 16 = 4 ∧ n < 4096 then some []
    else none

private def complete : List Need → List Scalar → Bool
  | [], [] => true
  | need :: needs, x :: xs =>
    match advance need x.val with
    | none => false
    | some extra => complete (extra ++ needs) xs
  | _, _ => false

def framed : List Scalar → Bool
  | [] => false
  | tag :: args => tag != zero && (operands tag.val).any (complete · args)

private def splitArgs : List Need → List Scalar → List Scalar × List Scalar
  | need :: needs, x :: xs =>
    let (args, tail) := splitArgs ((advance need x.val).getD [] ++ needs) xs
    (x :: args, tail)
  | _, xs => ([], xs)

private theorem split_complete (needs : List Need) (args tail : List Scalar)
    (ok : complete needs args = true) :
    splitArgs needs (args ++ tail) = (args, tail) := by
  induction args generalizing needs with
  | nil => cases needs <;> simp_all [complete, splitArgs]
  | cons x xs ih =>
    cases needs with
    | nil => contradiction
    | cons need needs =>
      cases h : advance need x.val with
      | none => simp [complete, h] at ok
      | some extra =>
        simp only [complete, h] at ok
        simp [splitArgs, h, ih _ ok]

private def readGroup (tag : Scalar) (xs : List Scalar) : List Scalar × List Scalar :=
  let (args, tail) := splitArgs ((operands tag.val).getD []) xs
  (tag :: args, tail)

theorem payload_eq_iff (xs ys : List (PreviewEntry (List Scalar)))
    (left : ∀ group ∈ activeProjection xs, framed group = true)
    (right : ∀ group ∈ activeProjection ys, framed group = true) :
    payload id xs = payload id ys ↔ coalesceNoops xs = coalesceNoops ys := by
  apply FlatImpact.payload_eq_iff_of_reader id readGroup (fun g => framed g = true) _ xs ys left right
  intro group ok
  cases group with
  | nil => contradiction
  | cons tag args =>
    cases h : operands tag.val with
    | none => simp [framed, h] at ok
    | some needs =>
      simp [framed, h] at ok
      exact ⟨tag, args, rfl, ok.1, fun tail => by
        simp [readGroup, h, split_complete needs args tail ok.2]⟩

theorem active_unique (groups : List (List Scalar)) (other : List (PreviewEntry (List Scalar)))
    (ok : groups.all framed = true)
    (valid : ∀ group ∈ activeProjection other, framed group = true)
    (same : payload id other = groups.flatten) :
    coalesceNoops other = groups.map PreviewEntry.active := by
  have projection : activeProjection (groups.map PreviewEntry.active) = groups := by
    clear ok same
    induction groups <;> simp_all only [List.map, activeProjection]
  have active : payload id (groups.map PreviewEntry.active) = groups.flatten := by
    clear projection ok same
    induction groups <;> simp_all [payload, entryFields]
  have normal : coalesceNoops (groups.map PreviewEntry.active) = groups.map PreviewEntry.active := by
    clear projection ok same active
    induction groups <;> simp_all [coalesceNoops]
  rw [← normal]
  apply (payload_eq_iff other (groups.map PreviewEntry.active) valid (by rw [projection]; exact List.all_eq_true.mp ok)).mp
  exact same.trans active.symm

def resolve (value : Backend.Impact.Scalar → Scalar) : Backend.Impact.Scalar → Scalar
  | .native n => scalar n
  | expr => value expr

theorem shielded_claim_framed (kind : ShieldedClaimKind) (digest : Expr (.bytes 32))
    (value : Backend.Impact.Scalar → Scalar) :
    ((Backend.Impact.Op.claimShielded kind digest).fieldGroups.map
      (List.map (resolve value))).all framed = true := by
  cases kind <;> with_unfolding_all rfl

open Backend.Impact in
theorem distinct_plan_ops_same_fields (slot : Nat) (path : Bool) :
    Op.index slot path ≠ Op.indexPath slot path [] ∧
    (Op.index slot path).fieldGroups = (Op.indexPath slot path []).fieldGroups := by
  constructor
  · intro h
    cases h
  · cases path <;> rfl

end Noctium.Verification.ImpactGroupFraming
