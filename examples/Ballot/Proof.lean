import Contract
import Noctium.Verification.EntryTactic
import Noctium.Verification.EntryTime

namespace Ballot.Accounting
open Noctium Noctium.Verification.Entry Noctium.Verification.Outcomes

variable {ctx : EvalContext} {env : EvalEnv} {digest : List Nat}

private theorem hashed {input : List Nat} (h : evaluatePersistentHash ctx input = .ok digest) :
    ctx.persistentHash32 input = .ok digest := by
  obtain ⟨_, found, h⟩ := bind_ok.mp h
  split at h <;> first | contradiction | (cases h; exact found)

@[entry_rule] theorem hashPair {a b : Expr (.bytes 32)}
    (h : (Expr.persistentHashVector32 [a, b]).eval ctx env = .ok digest) :
    ∃ x y, a.eval ctx env = .ok x ∧ b.eval ctx env = .ok y ∧
      ctx.persistentHash32 (x ++ y) = .ok digest := by
  rw [Expr.eval] at h
  simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind, List.nil_append] at h
  obtain ⟨x, first, h⟩ := bind_ok.mp h
  obtain ⟨y, second, h⟩ := bind_ok.mp h
  exact ⟨x, y, first, second, hashed h⟩

@[entry_rule] theorem hashTriple {a b c : Expr (.bytes 32)}
    (h : (Expr.persistentHashVector32 [a, b, c]).eval ctx env = .ok digest) :
    ∃ x y z, a.eval ctx env = .ok x ∧ b.eval ctx env = .ok y ∧ c.eval ctx env = .ok z ∧
      ctx.persistentHash32 (x ++ y ++ z) = .ok digest := by
  rw [Expr.eval] at h
  simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind, List.nil_append] at h
  obtain ⟨x, first, h⟩ := bind_ok.mp h
  obtain ⟨y, second, h⟩ := bind_ok.mp h
  obtain ⟨z, third, h⟩ := bind_ok.mp h
  exact ⟨x, y, z, first, second, third, hashed h⟩

@[entry_rule] theorem choiceBytes {choice : Expr (.uint 255)} {bytes : List Nat}
    (h : (Expr.concatBytes (.sliceBytes (.toBytes32 (.cast .native choice)) 0 1)
      (.bytesLiteral 31 (List.replicate 31 0))).eval ctx env = .ok bytes) :
    ∃ n, choice.eval ctx env = .ok n ∧ n % 256 :: List.replicate 31 0 = bytes := by
  rw [Expr.eval] at h
  obtain ⟨_, first, h⟩ := bind_ok.mp h
  obtain ⟨_, rest, h⟩ := bind_ok.mp h
  rw [Expr.eval] at first
  obtain ⟨_, full, first⟩ := bind_ok.mp first
  rw [Expr.eval] at full
  obtain ⟨n, field, full⟩ := bind_ok.mp full
  cases full
  split at first <;> first | contradiction | skip
  cases first
  rw [Expr.eval] at rest
  split at rest <;> first | contradiction | skip
  cases rest
  cases h
  exact ⟨n, value_cast_field field, rfl⟩

def vote := Ballot.entrypoints[0]'(by decide)
def tally := Ballot.entrypoints[1]'(by decide)

def recorded (state : LedgerState) (voter : List Nat) :=
  (state.maps.lookup "votes").bind (·.lookup (.bytes 32 voter))

def Opens (ctx : EvalContext) (voter salt : List Nat) (choice : Nat) (commitment : List Nat) :=
  ctx.persistentHash32 (voter ++ salt ++ (choice :: List.replicate 31 0)) = .ok commitment

theorem voteRecordsCommitment {ctx : EvalContext} {inputs outputs : EvalEnv}
    {before after : LedgerState} (h : vote.run ctx inputs before = .ok (outputs, after)) :
    ∃ voter commitment secret salt choice sibling root cutoff time,
      inputs.lookup "voter" = some (.bytes 32 voter) ∧
      inputs.lookup "commitment" = some (.bytes 32 commitment) ∧
      inputs.lookup "secret" = some (.bytes 32 secret) ∧
      inputs.lookup "salt" = some (.bytes 32 salt) ∧
      inputs.lookup "choice" = some (.uint 255 choice) ∧
      inputs.lookup "sibling" = some (.bytes 32 sibling) ∧
      before.cells.lookup "cutoff" = some (.uint (2^64 - 1) cutoff) ∧
      ctx.blockTimeSeconds = some time ∧ time < 2^64 ∧ time < cutoff ∧
      before.cells.lookup "root" = some (.bytes 32 root) ∧
      ctx.persistentHash32 secret = .ok voter ∧
      (ctx.persistentHash32 (voter ++ sibling) = .ok root ∨
        ctx.persistentHash32 (sibling ++ voter) = .ok root) ∧
      choice ≤ 1 ∧ Opens ctx voter salt choice commitment ∧
      recorded before voter = none ∧ recorded after voter = some (.bytes 32 commitment) ∧
      (∀ other, other ≠ voter → recorded after other = recorded before other) ∧
      after.cells = before.cells ∧ after.events = before.events ∧ outputs = [] := by
  open_entry h
  refine ⟨voter_value, commitment_value, secret_value, salt_value, choice_value, sibling_value,
    expectedRoot_value, deadline_value, live_time, (ref_ok voter_given).1, (ref_ok commitment_given).1,
    (ref_ok secret_given).1, (ref_ok salt_given).1, (ref_ok choice_given).1, (ref_ok sibling_given).1,
    deadline_stored, live_bound, live_bound_2, checked_1, expectedRoot_stored, checked_2_hash, ?_,
    checked_4, ?_, ?_, ?_, fun other apart => ?_, by rw [after_is]; rfl, by rw [after_is]; rfl,
    outputs_are⟩
  · simpa [checked_3_hash, checked_3_hash_2] using checked_3
  · simpa only [Opens, Nat.mod_eq_of_lt (show choice_value < 256 by omega)] using checked_5_hash
  · simp [recorded, votes_map, votes_absent]
  · simp [recorded, after_is, lookup_update]
  · simp [recorded, after_is, votes_map, lookup_update, apart]

theorem tallyCountsOpenings {ctx : EvalContext} {inputs outputs : EvalEnv}
    {before after : LedgerState} (h : tally.run ctx inputs before = .ok (outputs, after)) :
    after.maps = before.maps ∧
    ∃ left right saltA saltB choiceA choiceB total root cutoff time commitmentA commitmentB,
      inputs.lookup "left" = some (.bytes 32 left) ∧ inputs.lookup "right" = some (.bytes 32 right) ∧
      inputs.lookup "saltA" = some (.bytes 32 saltA) ∧ inputs.lookup "saltB" = some (.bytes 32 saltB) ∧
      inputs.lookup "choiceA" = some (.uint 255 choiceA) ∧
      inputs.lookup "choiceB" = some (.uint 255 choiceB) ∧ inputs.lookup "total" = some (.uint 255 total) ∧
      before.cells.lookup "cutoff" = some (.uint (2^64 - 1) cutoff) ∧
      ctx.blockTimeSeconds = some time ∧ time < 2^64 ∧ cutoff ≤ time ∧
      before.cells.lookup "root" = some (.bytes 32 root) ∧ left ≠ right ∧
      ctx.persistentHash32 (left ++ right) = .ok root ∧
      before.cells.lookup "counted" = some (.bool _root_.Bool.false) ∧
      choiceA ≤ 1 ∧ choiceB ≤ 1 ∧
      recorded before left = some (.bytes 32 commitmentA) ∧
      recorded before right = some (.bytes 32 commitmentB) ∧
      Opens ctx left saltA choiceA commitmentA ∧ Opens ctx right saltB choiceB commitmentB ∧
      choiceA + choiceB = total ∧ outputs = [] ∧
      after = setCell (setCell before.resetCallEffects "yesCount" (.uint 255 total))
        "counted" (.bool _root_.Bool.true) := by
  open_entry h
  refine ⟨by rw [after_is]; rfl, left_value, right_value, saltA_value, saltB_value, choiceA_value, choiceB_value,
    total_value, expectedRoot_value, deadline_value, due_time, commitmentA_value, commitmentB_value,
    (ref_ok left_given).1, (ref_ok right_given).1, (ref_ok saltA_given).1, (ref_ok saltB_given).1,
    (ref_ok choiceA_given).1, (ref_ok choiceB_given).1, (ref_ok total_given).1, deadline_stored,
    due_bound, due_bound_2, ?_, expectedRoot_stored, checked_2, checked_3_hash,
    checked_4 ▸ alreadyCounted_stored, checked_5, checked_6, ?_, ?_, ?_, ?_, checked_9,
    outputs_are, after_is⟩
  · simpa using checked_1
  · simp [recorded, votes_map, commitmentA_stored]
  · simp [recorded, votes_map, commitmentB_stored]
  · simpa only [Opens, Nat.mod_eq_of_lt (show choiceA_value < 256 by omega)] using checked_7_hash
  · simpa only [Opens, Nat.mod_eq_of_lt (show choiceB_value < 256 by omega)] using checked_8_hash

inductive History (start : LedgerState) : LedgerState → Prop where
  | startHere : History start start
  | voted {ctx inputs outputs before after} : History start before →
      vote.run ctx inputs before = .ok (outputs, after) → History start after
  | counted {ctx inputs outputs before after} : History start before →
      tally.run ctx inputs before = .ok (outputs, after) → History start after

private theorem cast {ctx inputs outputs before after}
    (h : vote.run ctx inputs before = .ok (outputs, after)) :
    ∃ voter commitment, inputs.lookup "voter" = some (.bytes 32 voter) ∧
      recorded before voter = none ∧ recorded after voter = some (.bytes 32 commitment) ∧
      ∀ other, other ≠ voter → recorded after other = recorded before other := by
  obtain ⟨voter, commitment, _, _, _, _, _, _, _, given, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    absent, stored, kept, _⟩ := voteRecordsCommitment h
  exact ⟨voter, commitment, given, absent, stored, kept⟩

theorem voteStays {start later : LedgerState} {voter commitment : List Nat}
    (stored : recorded start voter = some (.bytes 32 commitment)) (calls : History start later) :
    recorded later voter = some (.bytes 32 commitment) := by
  induction calls with
  | startHere => exact stored
  | voted _ h prior =>
    obtain ⟨who, _, _, absent, _, kept⟩ := cast h
    have apart : voter ≠ who := by
      rintro rfl
      rw [prior] at absent
      contradiction
    exact (kept voter apart).trans prior
  | counted _ h prior =>
    obtain ⟨maps, _⟩ := tallyCountsOpenings h
    simpa only [recorded, maps] using prior

theorem noSecondVote {ctx inputs outputs before after later ctx' outputs' next}
    {inputs' : EvalEnv}
    (first : vote.run ctx inputs before = .ok (outputs, after)) (calls : History after later)
    (same : inputs'.lookup "voter" = inputs.lookup "voter") :
    vote.run ctx' inputs' later ≠ .ok (outputs', next) := by
  intro second
  obtain ⟨_, _, given, _, stored, _⟩ := cast first
  obtain ⟨_, _, again, absent, _⟩ := cast second
  cases (again.symm.trans (same.trans given))
  rw [voteStays stored calls] at absent
  contradiction

run_cmd do
  for root in [``voteRecordsCommitment, ``tallyCountsOpenings, ``voteStays, ``noSecondVote] do
    for used in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains used do
        throwError "unapproved axiom {used} in {root}"

end Ballot.Accounting
