import Noctium.Verification.HelperCertificate

/-!
Rules for helper calls, finite loops, aggregates and repeated storage access in
the source semantics. `HelperCertificate.checked_entrypoint` carries each of them
to an accepted entrypoint, since it equates the two runs.
-/

namespace Noctium.Verification.HelperRules

open Helpers HelperSource HelperSymbolic

open Helpers.Internal (resolveUnchecked)

variable {m : Type → Type} [Monad m] {S : Type} {M : Machine m S}

/-! ### Calls -/

/-- A run of terms in order. -/
def evaluate (M : Machine m S) (program : Program) (fuel scope : Nat) (env : List (String × Val S))
    (span : SourceSpan) (arguments : List Term) : m (List (Val S)) :=
  arguments.mapM (term M program fuel scope env span)

/-- What a call does with its evaluated arguments. It has no access to the
caller's bindings, so a name in the callee can only mean one of its parameters. -/
def enter (M : Machine m S) (program : Program) (fuel scope : Nat) (span : SourceSpan)
    (name : String) (values : List (Val S)) : m (Val S) := do
  let declaration ← lift M (resolveUnchecked program scope name (values.map (·.type)) span)
    "call has no unique helper"
  let env ← bindParameters M declaration declaration.parameters values []
  match ← block M program fuel declaration env declaration.body with
  | some value => pure value
  | none =>
    if declaration.result == .unit then pure .unit
    else unsupported M "helper ends without a result"

/-- A call evaluates its arguments from left to right and then enters the helper.
Applied to a call inside a helper body, the same equation gives nested calls. -/
theorem call_rule (program : Program) (fuel scope : Nat) (env : List (String × Val S))
    (span : SourceSpan) (name : String) (arguments : List Term) :
    term M program (fuel + 1) scope env span (.call name arguments) =
      evaluate M program fuel scope env span arguments >>=
        enter M program fuel scope span name := by
  rw [term]
  rfl

/-- Changing the caller's bindings changes a call only through its arguments. -/
theorem call_isolated (program : Program) (fuel scope : Nat) (env env' : List (String × Val S))
    (span : SourceSpan) (name : String) (arguments : List Term)
    (same : evaluate M program fuel scope env span arguments =
      evaluate M program fuel scope env' span arguments) :
    term M program (fuel + 1) scope env span (.call name arguments) =
      term M program (fuel + 1) scope env' span (.call name arguments) := by
  rw [call_rule, call_rule, same]

/-- The latest binding of a name hides earlier ones. -/
theorem shadow_rule (program : Program) (fuel scope : Nat) (env : List (String × Val S))
    (span : SourceSpan) (name : String) (value : Val S) :
    term M program (fuel + 1) scope ((name, value) :: env) span (.ref name) = pure value := by
  simp [term]

section Failure

variable {hash : Hash} {values : EvalEnv}

theorem bind_failed {α β : Type} {first : Run α} {next : α → Run β} {state : LedgerState}
    {fault : Fault} (failed : first state = .error fault) :
    (first >>= next) state = .error fault := by
  change (first state).bind _ = _
  rw [failed]
  rfl

theorem bind_ok {α β : Type} {first : Run α} {next : α → Run β} {state after : LedgerState}
    {value : α} (done : first state = .ok (value, after)) :
    (first >>= next) state = next value after := by
  change (first state).bind _ = _
  rw [done]
  rfl

/-- A failing argument fails the call before the helper starts. -/
theorem argument_failure {program : Program} {fuel scope : Nat} {env : List (String × Val Nat)}
    {span : SourceSpan} {name : String} {arguments : List Term} {state : LedgerState}
    {fault : Fault}
    (failed : evaluate (concrete hash values) program fuel scope env span arguments state =
      .error fault) :
    term (concrete hash values) program (fuel + 1) scope env span (.call name arguments) state =
      .error fault := by
  rw [call_rule]
  exact bind_failed failed

/-- A failure inside a helper fails the call. The result has no ledger state, so
writes the helper made before it failed are gone. -/
theorem helper_failure {program : Program} {fuel scope : Nat} {env : List (String × Val Nat)}
    {span : SourceSpan} {name : String} {arguments : List Term} {state after : LedgerState}
    {found : List (Val Nat)} {fault : Fault}
    (evaluated : evaluate (concrete hash values) program fuel scope env span arguments state =
      .ok (found, after))
    (failed : enter (concrete hash values) program fuel scope span name found after =
      .error fault) :
    term (concrete hash values) program (fuel + 1) scope env span (.call name arguments) state =
      .error fault := by
  rw [call_rule, bind_ok evaluated, failed]

/-! ### Finite loops -/

/-- A loop over no indices does nothing. -/
theorem loop_zero (body : Nat → Run (Option (Val Nat))) (start stop : Nat) (empty : stop ≤ start) :
    iterate (concrete hash values) body (List.range' start (stop - start)) = pure () := by
  rw [Nat.sub_eq_zero_of_le empty]
  rfl

/-- A loop runs its first index and then the rest. -/
theorem loop_step (body : Nat → Run (Option (Val Nat))) (start stop : Nat) (more : start < stop) :
    iterate (concrete hash values) body (List.range' start (stop - start)) = (do
      if (← body start).isSome then
        unsupported (concrete hash values) "a loop body cannot return"
      iterate (concrete hash values) body (List.range' (start + 1) (stop - (start + 1)))) := by
  have length : stop - start = stop - (start + 1) + 1 := by omega
  rw [length, List.range'_succ]
  rfl

/-- Unrolling a loop at any index leaves it unchanged. -/
theorem loop_append (body : Nat → Run (Option (Val Nat))) (before after : List Nat) :
    iterate (concrete hash values) body (before ++ after) =
      iterate (concrete hash values) body before >>= fun _ =>
        iterate (concrete hash values) body after := by
  induction before with
  | nil => simp [iterate]
  | cons index rest ih =>
    simp only [List.cons_append, iterate, ih, bind_assoc]
    refine congrArg _ (funext fun answer => ?_)
    cases answer <;> simp

/-- A failing iteration fails the loop, whatever comes after it. -/
theorem loop_failure (body : Nat → Run (Option (Val Nat))) (before after : List Nat) (index : Nat)
    {state between : LedgerState} {fault : Fault}
    (ran : iterate (concrete hash values) body before state = .ok ((), between))
    (failed : body index between = .error fault) :
    iterate (concrete hash values) body (before ++ index :: after) state = .error fault := by
  rw [loop_append, bind_ok ran, iterate]
  exact bind_failed failed

/-- If every iteration preserves an invariant, so does the loop. -/
theorem loop_invariant (body : Nat → Run (Option (Val Nat))) (holds : Nat → LedgerState → Prop)
    (kept : ∀ index state value next, holds index state → body index state = .ok (value, next) →
      holds (index + 1) next)
    (count start : Nat) {state next : LedgerState} (initial : holds start state)
    (ran : iterate (concrete hash values) body (List.range' start count) state = .ok ((), next)) :
    holds (start + count) next := by
  induction count generalizing start state with
  | zero =>
    cases ran
    exact initial
  | succ count ih =>
    rw [List.range'_succ, iterate] at ran
    cases first : body start state with
    | error =>
      rw [bind_failed first] at ran
      cases ran
    | ok result =>
      obtain ⟨value, between⟩ := result
      rw [bind_ok first] at ran
      cases value with
      | some => cases ran
      | none =>
        have later := ih (start + 1) (kept start state none between initial first) ran
        rwa [Nat.add_right_comm] at later

end Failure

/-! ### Aggregates -/

section Aggregates

variable {hash : Hash} {values : EvalEnv}

/-- A dynamic index within bounds selects the leaves of that element. -/
theorem index_rule (width : Nat) (leaves : List Nat) (index later position : Nat)
    (above : position ≤ index) (below : index ≤ position + later) :
    pick (concrete hash values) width leaves index later position =
      pure ((leaves.drop (index * width)).take width) := by
  induction later generalizing position with
  | zero =>
    obtain rfl : index = position := by omega
    rfl
  | succ later ih =>
    change (if ((bit (index == position) != 0) = true) then _ else _ : Run (List Nat)) = _
    by_cases here : index = position
    · subst here
      simp
    · have other : (index == position) = false := by simpa using here
      simp only [other, bit_ne_zero]
      exact ih (position + 1) (by omega) (by omega)

private theorem conjunction_fold (pairs : List (Nat × Nat)) (start : Bool) :
    (pairs.map fun pair => bit (pair.1 == pair.2)).foldl (Op.apply .and) (bit start) =
      bit (start && pairs.all fun pair => pair.1 == pair.2) := by
  induction pairs generalizing start with
  | nil => simp
  | cons pair rest ih =>
    have step : Op.apply .and (bit start) (bit (pair.1 == pair.2)) =
        bit (start && pair.1 == pair.2) := by
      simp [Op.apply]
    simp only [List.map_cons, List.foldl_cons, step, ih, List.all_cons, Bool.and_assoc]

/-- Aggregates are equal exactly when all their leaves are. With no leaves the
answer is true. -/
theorem equality_rule (left right : List Nat) (same : left.length = right.length) :
    conjunction (concrete hash values) ((left.zip right).map fun (x, y) =>
      (concrete hash values).op .eq x y) = bit (decide (left = right)) := by
  have all : ∀ {left right : List Nat}, left.length = right.length →
      ((left.zip right).all fun pair => pair.1 == pair.2) = decide (left = right) := by
    intro left
    induction left with
    | nil => intro right same; cases right <;> simp_all
    | cons x xs ih =>
      intro right same
      cases right with
      | nil => cases same
      | cons y ys =>
        have rest := ih (right := ys) (by simpa using same)
        simp only [List.zip_cons_cons, List.all_cons, rest, List.cons.injEq, Bool.decide_and]
        rfl
  cases left with
  | nil =>
    cases right with
    | nil => rfl
    | cons => cases same
  | cons x xs =>
    cases right with
    | nil => cases same
    | cons y ys =>
      have folded := conjunction_fold (xs.zip ys) (x == y)
      have whole := all same
      simp only [List.zip_cons_cons, List.all_cons] at whole
      rw [← whole]
      exact folded

theorem equality_no_leaves : conjunction (concrete hash values) [] = 1 := rfl

/-- Building an aggregate and projecting a slice gives back the terms that were
put there. -/
theorem slice_rule (before chosen after : List Nat) :
    ((before ++ chosen ++ after).drop before.length).take chosen.length = chosen := by
  simp

end Aggregates

/-! ### Repeated storage access -/

section Storage

theorem encode_same {ty : Ty} (scalar : scalarTy ty = true) (number : Nat) :
    (encode ty number == encode ty number) = true := by
  cases ty <;> first | (cases scalar; done) | skip
  · exact beq_self_eq_true number
  · exact beq_self_eq_true (number != 0)
  · next maximum =>
    change (maximum == maximum && number == number) = true
    simp

/-- A number in range survives storage. -/
theorem stored_rule {ty : Ty} (scalar : scalarTy ty = true) {number : Nat}
    (fits : number ≤ largest ty) : decode ty (encode ty number) = some number := by
  have positive : 0 < Field.modulus := by decide
  cases ty <;> first | (cases scalar; done) | skip
  · simp only [largest] at fits
    simp only [encode, decode]
    rw [ite_eq_left (by omega)]
  · simp only [largest] at fits
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp fits with rfl | rfl <;> rfl
  · simp only [largest] at fits
    simp only [scalarTy, decide_eq_true_eq] at scalar
    simp [encode, decode, fits, scalar]

theorem lookup_kept {α β : Type} [BEq α] {key other : α} (entries : List (α × β))
    (apart : ∀ found, (other == found) = true → (found == key) = false) :
    (entries.filter fun item => !(item.1 == key)).lookup other = entries.lookup other := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨found, value⟩ := entry
    cases asked : other == found with
    | true => simp [apart found asked, List.lookup_cons, asked]
    | false =>
      cases dropped : found == key <;> simp [dropped, List.lookup_cons, asked, ih]

/-- An update leaves the entries of other keys alone. -/
theorem lookup_updated {α β : Type} [BEq α] {key other : α} {value : β}
    (entries : List (α × β)) (different : (other == key) = false)
    (apart : ∀ found, (other == found) = true → (found == key) = false) :
    (updateAssoc key value entries).lookup other = entries.lookup other := by
  simp only [updateAssoc, List.lookup_cons, different]
  exact lookup_kept entries apart

/-- Reading a Cell after writing it gives the written value. -/
theorem cell_read_after_write (state : LedgerState) (name : String) {ty : Ty}
    (scalar : scalarTy ty = true) {number : Nat} (fits : number ≤ largest ty) :
    cellValue (setCell state name ty number) name ty = some number := by
  simp [cellValue, setCell, updateAssoc, stored_rule scalar fits]

/-- Of two writes to one Cell, the state keeps the second. -/
theorem cell_last_write (state : LedgerState) (name : String) (ty : Ty) (first second : Nat) :
    setCell (setCell state name ty first) name ty second = setCell state name ty second := by
  simp [setCell, updateAssoc]

/-- A write to one Cell leaves another one alone. -/
theorem cell_other (state : LedgerState) (name other : String) (ty ty' : Ty) (number : Nat)
    (distinct : other ≠ name) :
    cellValue (setCell state name ty number) other ty' = cellValue state other ty' := by
  have kept := lookup_updated (value := encode ty number) state.cells
    (beq_eq_false_iff_ne.mpr distinct) fun found same => by
      rw [← eq_of_beq same]
      exact beq_eq_false_iff_ne.mpr distinct
  rw [cellValue, setCell, kept]
  rfl

/-- Reading a key after writing it gives the written value, even when the key
came from a different variable. -/
theorem map_read_after_write (state : LedgerState) (name : String) {keyTy valueTy : Ty}
    (keyScalar : scalarTy keyTy = true) (scalar : scalarTy valueTy = true) {key other number : Nat}
    (alias : other = key) (fits : number ≤ largest valueTy) :
    mapValue (setMap state name keyTy valueTy key number) name keyTy valueTy other =
      some number := by
  subst alias
  simp [mapValue, setMap, updateAssoc, List.lookup_cons, encode_same keyScalar,
    stored_rule scalar fits]

/-- Of two writes to one key, the state keeps the second. -/
theorem map_last_write (state : LedgerState) (name : String) {keyTy : Ty} (valueTy : Ty)
    (keyScalar : scalarTy keyTy = true) (key first second : Nat) :
    setMap (setMap state name keyTy valueTy key first) name keyTy valueTy key second =
      setMap state name keyTy valueTy key second := by
  simp [setMap, updateAssoc, encode_same keyScalar]

/-- A write to one Native key leaves every other key alone. -/
theorem map_other_key (state : LedgerState) (name : String) (valueTy : Ty)
    {key other number : Nat} (distinct : other ≠ key) :
    mapValue (setMap state name .native valueTy key number) name .native valueTy other =
      mapValue state name .native valueTy other := by
  have different : (other == key) = false := beq_eq_false_iff_ne.mpr distinct
  have kept (entries : List (Value × Value)) :
      (updateAssoc (.native key) (encode valueTy number) entries).lookup (.native other) =
        entries.lookup (.native other) :=
    lookup_updated entries different fun found same => by
      cases found <;> first | (cases same; done) | skip
      next found =>
        have same : other = found := eq_of_beq same
        subst same
        exact different
  have found : (updateAssoc name (updateAssoc (encode .native key) (encode valueTy number)
      ((state.maps.lookup name).getD [])) state.maps).lookup name =
        some (updateAssoc (encode .native key) (encode valueTy number)
          ((state.maps.lookup name).getD [])) := by
    simp [updateAssoc]
  simp only [mapValue, setMap, found, Option.bind_eq_bind, Option.bind_some]
  change ((updateAssoc (Value.native key) (encode valueTy number) _).lookup
    (Value.native other)).bind _ = _
  rw [kept]
  cases state.maps.lookup name <;> rfl

end Storage

end Noctium.Verification.HelperRules
