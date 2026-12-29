import Noctium.Verification.LedgerInstructionMeaning
import Noctium.Verification.LedgerInstructionOperations
import Noctium.Verification.LedgerInstructionValue

namespace Noctium.Verification.LedgerInstructionMatches

open LedgerInstruction LedgerInstructionCells LedgerInstructionLayouts LedgerInstructionOperations
  LedgerInstructionFields LedgerInstructionUnique LedgerInstructionValue LedgerInstructionMeaning
  EvaluatedBounds
open Backend.Impact (Scalar Aligned Op operandGroup slotKey ledgerFieldPayloads ledgerFieldAtomCount)

variable {ctx : EvalContext} {env : EvalEnv}

def Settles (ctx : EvalContext) (env : EvalEnv) (first second : List Scalar) : Prop :=
  ∀ words, Evaluates ctx env first words → Evaluates ctx env second words

def Match (ctx : EvalContext) (env : EvalEnv) (group : List Scalar) (meaning : Meaning) : Prop :=
  group ≠ [] → Settles ctx env group (fields .native meaning) ∧ Shaped (Ready ctx env) meaning

def Good (ctx : EvalContext) (env : EvalEnv) (written : List Scalar) (cell : Cell Scalar) : Prop :=
  Settles ctx env written (cellFields .native cell) ∧ CellShaped (Ready ctx env) cell

private theorem settles_append {first second third fourth : List Scalar} (one : Settles ctx env first second)
    (two : Settles ctx env third fourth) : Settles ctx env (first ++ third) (second ++ fourth) := by
  intro words same
  obtain ⟨front, rest, front_same, rest_same, rfl⟩ := evaluates_append.mp same
  exact evaluates_append.mpr ⟨front, rest, one _ front_same, two _ rest_same, rfl⟩

private theorem settles_self {written : List Scalar} : Settles ctx env written written := fun _ => id

private theorem settles_flat {items : List α} {first second : α → List Scalar}
    (one : ∀ item ∈ items, Settles ctx env (first item) (second item)) :
    Settles ctx env (items.flatMap first) (items.flatMap second) := by
  induction items with
  | nil => exact settles_self
  | cons item items ih =>
    exact settles_append (one item (List.mem_cons_self ..))
      (ih fun other inside => one other (List.mem_cons_of_mem _ inside))

private theorem settles_empty (name : String) (value : Expr (.bytes 0)) :
    Settles ctx env [.letE name value (.native 0)] [.native 0] := by
  intro words same
  obtain ⟨word, one, rfl⟩ := evaluates_one.mp same
  rw [Expr.eval] at one
  obtain ⟨_, _, one⟩ := bind_ok.mp one
  refine evaluates_one.mpr ⟨word, ?_, rfl⟩
  rw [Expr.eval] at one ⊢
  exact one

private theorem field_ready (value : Scalar) : Ready ctx env (fieldAtom value) :=
  ready_of ⟨rfl, nofun⟩

private theorem compress_ready (value : Scalar) : Ready ctx env (compressAtom value) :=
  ready_of ⟨rfl, nofun⟩

private theorem word_ready {width : Nat} (value : Scalar) (positive : 0 < width) (small : width ≤ 31) :
    Ready ctx env (wordAtom width value) :=
  ready_of ⟨show 1 = (width + 30) / 31 by omega, fun length same => by cases same; omega⟩

private theorem bytes_ready {length : Nat} (small : length < 2 ^ 32) (value : Expr (.bytes length)) :
    Ready ctx env (bytesAtom length value) :=
  ready_of ⟨by simp [bytesAtom, Alignment.wordCount], fun _ same => by cases same; exact small⟩

private theorem pair_ready (first second : Scalar) : Ready ctx env ⟨.bytes 32, [first, second]⟩ :=
  ready_of ⟨rfl, fun _ same => by cases same; decide⟩

private theorem evaluated_ready {width : Nat} {value : Scalar}
    (fits : ∀ word, value.eval ctx env = .ok word → 0 < width ∧ width ≤ 31) :
    Ready ctx env (wordAtom width value) := by
  intro words same
  obtain ⟨word, one, rfl⟩ := evaluates_one.mp same
  have ⟨positive, small⟩ := fits word one
  exact ⟨show 1 = (width + 30) / 31 by omega, fun length same => by cases same; omega⟩

macro "ready" : tactic => `(tactic| repeat' first
  | exact List.forall_mem_nil _
  | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  | exact field_ready _
  | exact compress_ready _
  | exact word_ready _ (by decide) (by decide)
  | exact bytes_ready (by decide) _
  | exact pair_ready _ _)

private theorem foreign_good (kind : Foreign.Kind) (value : Expr (.foreign kind)) :
    (foreignAtoms kind value).length ≤ 5 ∧ ∀ atom ∈ foreignAtoms kind value, Ready ctx env atom := by
  rcases kind with c | c | c <;> cases c <;> exact ⟨Nat.le_of_ble_eq_true rfl, by ready⟩

private theorem uint_ready (modulus : ctx.modulus = Field.modulus) {maximum : Nat}
    (value : Expr (.uint maximum)) :
    Ready ctx env (wordAtom (Nat.log2 maximum / 8 + 1) (.cast .native value)) :=
  evaluated_ready fun _ evaluated => let ⟨positive, small, _⟩ := uint_word modulus evaluated; ⟨positive, small⟩

theorem aligned_good (modulus : ctx.modulus = Field.modulus) (value : Aligned) (fits : Fitting value) :
    Good ctx env value.fields (alignedCell value) := by
  cases value with
  | foreignKey kind value =>
    refine ⟨?_, Nat.lt_of_le_of_lt (foreign_good (ctx := ctx) (env := env) kind value).1 (by decide),
      (foreign_good kind value).2⟩
    rcases kind with c | c | c <;> cases c <;> exact settles_self
  | bytes length value =>
    refine ⟨?_, by simp [alignedCell], List.forall_mem_singleton.mpr (bytes_ready fits value)⟩
    cases length with
    | zero => exact settles_append (settles_self (written := [.native 1])) (settles_empty _ value)
    | succ length =>
      have same : (Aligned.bytes (length + 1) value).fields =
          cellFields .native (alignedCell (.bytes (length + 1) value)) := by
        simp [cellFields, alignedCell, bytesAtom, tag, Aligned.fields, Backend.Impact.alignedByteChunkCount]
      exact same ▸ settles_self
  | nativeFields values =>
    refine ⟨?_, by rw [alignedCell, List.length_map]; exact fits, fun atom inside => ?_⟩
    · have same : (Aligned.nativeFields values).fields = cellFields .native (alignedCell (.nativeFields values)) := by
        change [.native values.length] ++ List.replicate values.length (.native (Field.modulus - 2)) ++ values = _
        simp [cellFields, alignedCell, fieldAtom, tag, List.flatMap_map, Function.comp_def, List.map_const']
      rw [same]
      exact settles_self
    · obtain ⟨value, _, rfl⟩ := List.mem_map.mp inside
      exact field_ready value
  | sized width value =>
    exact ⟨settles_self, by simp [alignedCell], List.forall_mem_singleton.mpr (evaluated_ready
      fun word evaluated => let ⟨positive, small, _⟩ := fits ctx env word modulus evaluated; ⟨positive, small⟩)⟩
  | _ => exact ⟨settles_self, by simp [alignedCell], by unfold alignedCell; ready⟩

private theorem record_atoms (modulus : ctx.modulus = Field.modulus) (value : LedgerFieldExpr)
    (sized : Sized value) :
    Settles ctx env (recordTags value) ((recordAtoms value).map (Expr.native <| tag ·.alignment)) ∧
      (recordAtoms value).flatMap (·.words) = ledgerFieldPayloads value ∧
      (recordAtoms value).length = ledgerFieldAtomCount value ∧
      ∀ atom ∈ recordAtoms value, Ready ctx env atom := by
  obtain ⟨ty, value⟩ := value
  cases ty with
  | bytes length =>
    refine ⟨?_, by simp [recordAtoms, bytesAtom, ledgerFieldPayloads]; rfl, rfl,
      List.forall_mem_singleton.mpr (bytes_ready sized value)⟩
    cases length with
    | zero => exact settles_empty _ value
    | succ length => exact settles_self
  | «foreign» kind =>
    refine ⟨?_, ?_, ?_, (foreign_good kind value).2⟩ <;>
      rcases kind with c | c | c <;> cases c <;> first | exact settles_self | rfl
  | uint maximum => exact ⟨settles_self, rfl, rfl, List.forall_mem_singleton.mpr (uint_ready modulus value)⟩
  | _ => exact ⟨settles_self, rfl, rfl, by unfold recordAtoms; ready⟩

private theorem fold_count (values : List LedgerFieldExpr) (start : Nat)
    (same : ∀ value ∈ values, (recordAtoms value).length = ledgerFieldAtomCount value) :
    values.foldl (fun count value => count + ledgerFieldAtomCount value) start =
      start + (recordCell values).length := by
  induction values generalizing start with
  | nil => rfl
  | cons value values ih =>
    rw [List.foldl_cons, ih _ fun other inside => same other (List.mem_cons_of_mem _ inside), recordCell,
      recordCell, List.flatMap_cons, List.length_append, same value (List.mem_cons_self ..), Nat.add_assoc]

theorem record_good (modulus : ctx.modulus = Field.modulus) {values : List LedgerFieldExpr}
    (fits : FittingRecord values) : Good ctx env (recordSequence values) (recordCell values) := by
  have each := fun value inside => record_atoms (ctx := ctx) (env := env) modulus value (fits.1 value inside)
  have count := fold_count values 0 fun value inside => (each value inside).2.2.1
  rw [Nat.zero_add] at count
  have payload : (recordCell values).flatMap (·.words) = values.flatMap ledgerFieldPayloads := by
    rw [recordCell, List.flatMap_assoc]
    rw [List.flatMap_def, List.flatMap_def, List.map_congr_left fun value inside => (each value inside).2.1]
  refine ⟨?_, ?_, fun atom inside => ?_⟩
  · change Settles ctx env (recordFields values) _
    unfold recordFields
    split
    · next native =>
      have cells : recordCell values = (values.flatMap ledgerFieldPayloads).map fieldAtom := by
        clear each count payload fits
        induction values with
        | nil => rfl
        | cons value values ih =>
          have ⟨head, rest⟩ := Bool.and_eq_true_iff.mp (List.all_cons ▸ native)
          have rest := ih rest
          rw [recordCell] at rest ⊢
          rw [List.flatMap_cons, List.flatMap_cons, List.map_append, rest]
          obtain ⟨ty, value⟩ := value
          cases ty <;> first | rfl | cases head
      rw [cells]
      simp only [cellFields, List.length_map, List.map_map, List.flatMap_map]
      have ones : (values.flatMap ledgerFieldPayloads).flatMap (fun value => (fieldAtom value).words) =
          values.flatMap ledgerFieldPayloads := by simp [fieldAtom]
      rw [ones]
      simp only [Function.comp_def, fieldAtom, tag, List.map_const']
      exact settles_self
    · rw [count, cellFields, payload, recordCell, List.map_flatMap]
      exact settles_append (settles_append (settles_self (written := [_]))
        (settles_flat fun value inside => (each value inside).1)) settles_self
  · have small := fits.2
    rw [show atoms values = values.foldl (fun count value => count + ledgerFieldAtomCount value) 0 from
      (atoms_count values).symm, count] at small
    exact small
  · obtain ⟨value, member, inside⟩ := List.mem_flatMap.mp inside
    exact (each value member).2.2.2 atom inside

private theorem plain {group : List Scalar} {meaning : Meaning} (same : group = fields .native meaning)
    (shaped : Shaped (Ready ctx env) meaning) : Match ctx env group meaning :=
  fun _ => ⟨same ▸ settles_self, shaped⟩

private theorem cell_good {written : List Scalar} {cell : Cell Scalar} (same : written = cellFields .native cell)
    (few : cell.length < 2 ^ 32) (ready : ∀ atom ∈ cell, Ready ctx env atom) : Good ctx env written cell :=
  ⟨same ▸ settles_self, few, ready⟩

private theorem push_match (storage : _root_.Bool) {written : List Scalar} {cell : Cell Scalar}
    (good : Good ctx env written cell) :
    Match ctx env ([.native (if storage then 0x11 else 0x10), .native 1] ++ written) (pushCell storage cell) :=
  fun _ => ⟨settles_append (settles_self (written := [_, _])) good.1, good.2⟩

private theorem popeq_match (cached : _root_.Bool) {written : List Scalar} {cell : Cell Scalar}
    (good : Good ctx env written cell) :
    Match ctx env ([.native (if cached then 0x0d else 0x0c)] ++ written) (.popeq cached cell) :=
  fun _ => ⟨settles_append (settles_self (written := [_])) good.1, good.2⟩

private theorem operand_match {family : Fin 16} {operand : Nat} {payload : List Scalar} {meaning : Meaning}
    (matched : operand < 16 → Match ctx env (.native (16 * family.val + operand) :: payload) meaning) :
    Match ctx env (operandGroup family operand payload) meaning := by
  intro present
  by_cases small : operand < 16
  · have same : operandGroup family operand payload = .native (16 * family.val + operand) :: payload := by
      simp [operandGroup, small]
    rw [same]
    exact matched small (List.cons_ne_nil _ _)
  · exact absurd (by simp [operandGroup, small]) present

private theorem write_match (levels : Nat) : Match ctx env (operandGroup 9 levels) (write levels) :=
  operand_match fun small => plain rfl small

private theorem cached_match (levels : Nat) : Match ctx env (operandGroup 10 levels) (cachedWrite levels) :=
  operand_match fun small => plain rfl small

private theorem byte_shaped (value : Nat) : KeyShaped (Ready ctx env) (byte value) :=
  ⟨by simp [number], List.forall_mem_singleton.mpr (word_ready _ (by decide) (by decide))⟩

private theorem at_shaped (cached pushPath : _root_.Bool) (index : Nat) :
    Shaped (Ready ctx env) (.idx cached pushPath [byte index]) :=
  ⟨List.cons_ne_nil _ _, by simp, List.forall_mem_singleton.mpr (byte_shaped index)⟩

private theorem keys_good (modulus : ctx.modulus = Field.modulus) {keys : List Aligned} (fits : FittingKeys keys) :
    Settles ctx env (keys.flatMap Aligned.fields)
        ((keys.map fun key => Key.value (alignedCell key)).flatMap (keyFields .native)) ∧
      ∀ key ∈ keys.map fun key => Key.value (alignedCell key), KeyShaped (Ready ctx env) key := by
  constructor
  · rw [List.flatMap_map]
    exact settles_flat fun key inside => (aligned_good modulus key (fits key inside)).1
  · intro key inside
    obtain ⟨value, member, rfl⟩ := List.mem_map.mp inside
    exact (aligned_good modulus value (fits value member)).2

private theorem path_match (modulus : ctx.modulus = Field.modulus) (pushPath : _root_.Bool) (slot : Nat)
    {keys : List Aligned} (fits : FittingKeys keys) :
    Match ctx env (operandGroup (if pushPath then 7 else 5) keys.length
      ((slotKey slot).fields ++ keys.flatMap Aligned.fields)) (.idx false pushPath (path slot keys)) := by
  refine operand_match fun small _ => ?_
  have good := keys_good (ctx := ctx) (env := env) modulus fits
  refine ⟨?_, List.cons_ne_nil _ _, by simp [path]; omega, List.forall_mem_cons.mpr ⟨byte_shaped slot, good.2⟩⟩
  have length : (path slot keys).length - 1 = keys.length := by simp [path]
  rw [fields, length]
  cases pushPath <;>
    exact settles_append (settles_self (written := [_]))
      (settles_append (settles_self (written := (slotKey slot).fields)) good.1)

private theorem record_path_match (modulus : ctx.modulus = Field.modulus) (slot : Nat) {keys : List Aligned}
    {values : List LedgerFieldExpr} (fits : FittingKeys keys) (record : FittingRecord values) :
    Match ctx env (operandGroup 5 (keys.length + 1)
      ((slotKey slot).fields ++ keys.flatMap Aligned.fields ++ recordSequence values))
      (.idx false false (path slot keys ++ [.value (recordCell values)])) := by
  refine operand_match fun small _ => ?_
  have good := keys_good (ctx := ctx) (env := env) modulus fits
  have last := record_good (ctx := ctx) (env := env) modulus record
  refine ⟨?_, by simp [path], by simp [path]; omega, List.forall_mem_append.mpr
    ⟨List.forall_mem_cons.mpr ⟨byte_shaped slot, good.2⟩, List.forall_mem_singleton.mpr last.2⟩⟩
  have length : (path slot keys ++ [Key.value (recordCell values)]).length - 1 = keys.length + 1 := by simp [path]
  rw [fields, length, List.flatMap_append]
  refine settles_append (settles_self (written := [_])) (settles_append
    (settles_append (settles_self (written := (slotKey slot).fields)) good.1) ?_)
  simpa [keyFields] using last.1

private theorem token_path_match {written : List Scalar} {cell : Cell Scalar} (good : Good ctx env written cell) :
    Match ctx env ([.native 0x50] ++ written) (.idx false false [.value cell]) :=
  fun _ => ⟨by
    have same : fields Expr.native (.idx false false [.value cell]) = [.native 0x50] ++ cellFields .native cell := by
      simp [fields, keyFields, pathOpcode]
    rw [same]
    exact settles_append settles_self good.1,
    List.cons_ne_nil _ _, by simp, List.forall_mem_singleton.mpr good.2⟩

private theorem map_path_match (modulus : ctx.modulus = Field.modulus) (slot : Nat) {key : Aligned}
    (fits : Fitting key) :
    Match ctx env ([.native 0x51] ++ (slotKey slot).fields ++ key.fields) (look slot [key]) := by
  have found := path_match (ctx := ctx) (env := env) modulus false slot
    (List.forall_mem_singleton.mpr fits : FittingKeys [key])
  have same : operandGroup 5 1 ((slotKey slot).fields ++ [key].flatMap Aligned.fields) =
      [.native 0x51] ++ (slotKey slot).fields ++ key.fields := by simp [operandGroup]; rfl
  exact same ▸ found

inductive Paired (related : α → β → Prop) : List α → List β → Prop
  | nil : Paired related [] []
  | cons {first second firsts seconds} (head : related first second) (tail : Paired related firsts seconds) :
    Paired related (first :: firsts) (second :: seconds)

theorem Paired.append {related : α → β → Prop} {first third : List α} {second fourth : List β}
    (one : Paired related first second) (two : Paired related third fourth) :
    Paired related (first ++ third) (second ++ fourth) := by
  induction one with
  | nil => exact two
  | cons head _ ih => exact .cons head ih

private theorem flag_good (name : String) :
    Good ctx env (Aligned.bitExpr (.ref name)).fields (flag name) :=
  cell_good rfl (by simp [flag]) (by unfold flag flagAtom; ready)

private theorem counter_good (value : Expr (.uint (2 ^ 64 - 1))) :
    Good ctx env (Aligned.counter value).fields (counter value) :=
  cell_good rfl (by simp [counter]) (by unfold counter; ready)

private theorem number_good (width value : Nat) (positive : 0 < width) (small : width ≤ 31) :
    Good ctx env [.native 1, .native width, .native value] (number width value) :=
  cell_good rfl (by simp [number]) (List.forall_mem_singleton.mpr (word_ready _ positive small))

private theorem amount_good (value : Expr (.uint balanceMaximum)) :
    Good ctx env [.native 1, .native 16, .cast .native value] (amountCell value) :=
  cell_good rfl (by simp [amountCell]) (by unfold amountCell; ready)

private theorem digest_good (value : Expr (.bytes 32)) :
    Good ctx env (Aligned.bytes32 value).fields [bytesAtom 32 value] :=
  cell_good rfl (by simp) (by ready)

private theorem state_match {group : List Scalar} {storage : _root_.Bool} {items : List (State Scalar)}
    (same : group = fields .native (.push storage (.array items)))
    (shaped : ItemsShaped (Ready ctx env) items) : Match ctx env group (.push storage (.array items)) :=
  plain same shaped

macro "pairs" : tactic => `(tactic| repeat' first
  | exact Paired.nil
  | refine Paired.cons ?_ ?_
  | exact plain rfl trivial
  | exact plain rfl (show (_ : Nat) < 16 by decide)
  | exact plain rfl (at_shaped _ _ _)
  | exact path_match (by assumption) _ _ (by assumption)
  | exact write_match _
  | exact cached_match _
  | exact push_match false (counter_good _)
  | exact push_match true (counter_good _)
  | exact push_match false (number_good _ _ (by decide) (by decide))
  | exact push_match false (amount_good _)
  | exact push_match false (digest_good _)
  | exact push_match true (digest_good _)
  | exact push_match false (aligned_good (by assumption) (.field _) trivial)
  | exact push_match false (aligned_good (by assumption) _ (by assumption))
  | exact push_match true (aligned_good (by assumption) _ (by assumption))
  | exact push_match false (record_good (by assumption) (by assumption))
  | exact push_match true (record_good (by assumption) (by assumption))
  | exact popeq_match false (counter_good _)
  | exact popeq_match false (flag_good _)
  | exact popeq_match true (flag_good _)
  | exact popeq_match false (amount_good _)
  | exact popeq_match false (digest_good _)
  | exact popeq_match false (aligned_good (by assumption) _ (by assumption))
  | exact popeq_match false (record_good (by assumption) (by assumption)))

abbrev Pairs (ctx : EvalContext) (env : EvalEnv) (op : Op) : Prop :=
  Paired (Match ctx env) op.fieldGroups (meaning op)

private theorem noKeys : FittingKeys [] := List.forall_mem_nil _

macro "literal_cell" : tactic => `(tactic| exact cell_good rfl (by simp [token, eitherBytes, callerCell, contractCaller]) (by
  first
    | (ready; done)
    | (simp only [token, eitherBytes, callerCell, contractCaller, List.take, List.drop]
       ready)))

private theorem token_good (color : Expr (.bytes 32)) (isUnshielded : Expr .bool) :
    Good ctx env (.native 3 :: .native 1 :: .native 32 :: .native 32 ::
      [.select isUnshielded (.native 1) (.native 0),
        .select isUnshielded (.bytesField color 0) (.native 0),
        .select isUnshielded (.bytesField color 1) (.native 0),
        .select isUnshielded (.native 0) (.bytesField color 0),
        .select isUnshielded (.native 0) (.bytesField color 1)]) (token color isUnshielded) := by
  literal_cell

private theorem claim_slot (kind : ShieldedClaimKind) : claimSlot kind = kind.slot := by
  cases kind <;> rfl

private theorem action_slot (action : ShieldedAction) : actionSlot action = action.kind.slot := by
  cases action <;> rfl

private theorem recipient_tag (isContract : Expr .bool) :
    Wire.recipientTag isContract = contractOrUser isContract := by
  cases isContract with
  | bool value => cases value <;> rfl
  | _ => rfl

private theorem action_hash (action : ShieldedAction) (nonce color : Expr (.bytes 32))
    (amount : Expr (.uint (2 ^ 128 - 1))) (address : Expr (.bytes 32)) :
    actionHash action nonce color amount address =
      Wire.shieldedActionDigest action nonce color amount address := by
  cases action with
  | receive | input => rfl
  | output isContract =>
    unfold actionHash
    dsimp only
    rw [← recipient_tag]
    rfl

private theorem event_tag (kind : EventKind) : eventTag kind = kind.tag := by cases kind <;> rfl

private theorem event_cell (kind : EventKind) (payload : Expr (.bytes kind.payloadSize)) :
    eventCell kind payload = [bytesAtom kind.payloadSize payload] := by
  have size : eventSize kind = kind.payloadSize := by cases kind <;> rfl
  rw [eventCell, size, bytesAtom]

private theorem effect_set (effect : Nat) (digest : Expr (.bytes 32)) (kind : ShieldedClaimKind)
    (same : effect = kind.slot) : Paired (Match ctx env) (Op.claimShielded kind digest).fieldGroups
      (effectSet effect digest) := by
  subst same
  refine .cons (plain rfl (show 0 < 16 by decide)) (.cons (plain rfl (at_shaped _ _ _))
    (.cons (push_match false (digest_good _)) (.cons (plain rfl ⟨trivial, trivial⟩) ?_)))
  refine .cons (plain rfl (show 2 < 16 by decide)) (.cons (plain rfl (show 2 < 16 by decide))
    (.cons (plain rfl trivial) (.cons (plain rfl ?_) (.cons (plain rfl (show 2 < 16 by decide))
      (.cons (plain rfl (show 0 < 16 by decide)) .nil)))))
  exact ⟨List.cons_ne_nil _ _, by simp, List.forall_mem_singleton.mpr trivial⟩

private theorem stack_shaped (cached pushPath : _root_.Bool) :
    Shaped (Ready ctx env) (.idx cached pushPath [.stack]) :=
  ⟨List.cons_ne_nil _ _, by simp, List.forall_mem_singleton.mpr trivial⟩

private theorem tree_state_shaped (depth : Nat) (historic emptyHistory : _root_.Bool) :
    Shaped (Ready ctx env) (emptyTree depth historic emptyHistory) := by
  have count := (counter_good (ctx := ctx) (env := env) zero).2
  cases historic <;> cases emptyHistory
  · exact ⟨trivial, count, trivial⟩
  · exact ⟨trivial, count, trivial⟩
  · exact ⟨trivial, count, ⟨by simp, by ready⟩, trivial⟩
  · exact ⟨trivial, count, trivial, trivial⟩

private theorem list_state_shaped : Shaped (Ready ctx env) emptyList :=
  ⟨trivial, trivial, (number_good 8 0 (by decide) (by decide)).2, trivial⟩

macro "all_pairs" : tactic => `(tactic| repeat' first
  | exact Paired.nil
  | refine Paired.cons ?_ ?_
  | exact plain rfl (stack_shaped _ _)
  | exact token_path_match (token_good _ _)
  | exact push_match false (token_good _ _)
  | exact push_match false (number_good _ _ (by decide) (by decide))
  | exact plain rfl list_state_shaped
  | exact plain rfl (tree_state_shaped _ _ _)
  | pairs)

private theorem record_node_match (modulus : ctx.modulus = Field.modulus) {values : List LedgerFieldExpr}
    (record : FittingRecord values) :
    Match ctx env ([.native 0x11, .native 51, .native 1] ++ recordSequence values ++ [.native 0, .native 0])
      (.push true (.array [.cell (recordCell values), .null, .null])) := by
  have good := record_good (ctx := ctx) (env := env) modulus record
  refine fun _ => ⟨?_, good.2, trivial, trivial, trivial⟩
  have same : fields Expr.native (.push true (.array [.cell (recordCell values), .null, .null])) =
      [.native 0x11, .native 51, .native 1] ++ cellFields .native (recordCell values) ++
        [.native 0, .native 0] := by simp [fields, stateFields, itemFields]
  rw [same]
  exact settles_append (settles_append settles_self good.1) settles_self

private theorem resets_match (modulus : ctx.modulus = Field.modulus) (slot depth : Nat) {keys : List Aligned}
    (fits : FittingKeys keys) (historic emptyHistory : _root_.Bool) :
    Pairs ctx env (.merkleTreeReset slot depth) ∧ Pairs ctx env (.historicMerkleTreeReset slot depth) ∧
      Pairs ctx env (.merkleTreeResetAt slot depth historic keys emptyHistory) ∧
      Pairs ctx env (.listReset slot keys) ∧ Pairs ctx env (.mapRemove slot keys) := by
  have parents : FittingKeys (keys.take (keys.length - 1)) := fun key inside => fits key (List.mem_of_mem_take inside)
  refine ⟨by all_pairs, by all_pairs, ?_⟩
  cases last : keys.getLast? with
  | none => cases List.getLast?_eq_none_iff.mp last; exact ⟨.nil, by all_pairs, .nil⟩
  | some key =>
    have fit := fits key (List.mem_of_getLast? last)
    have filled : keys.isEmpty = false := by
      cases keys with
      | nil => cases last
      | cons => rfl
    have opened := path_match (ctx := ctx) (env := env) modulus true slot parents
    have pushed := push_match false (aligned_good (ctx := ctx) (env := env) modulus key fit)
    have written := write_match (ctx := ctx) (env := env) (keys.length + 1)
    have replaced : ∀ value, replace slot keys value = [enter slot (keys.take (keys.length - 1)),
        pushCell false (alignedCell key), value, write (keys.length + 1)] := fun _ => by rw [replace, last]
    refine ⟨?_, ?_, ?_⟩
    · have groups : (Op.merkleTreeResetAt slot depth historic keys emptyHistory).fieldGroups =
          match keys.getLast? with
          | none => []
          | some key => [operandGroup 7 (keys.take (keys.length - 1)).length
              ((slotKey slot).fields ++ (keys.take (keys.length - 1)).flatMap Aligned.fields),
            [.native 0x10, .native 1] ++ key.fields,
            fields .native (emptyTree depth historic emptyHistory), operandGroup 9 (keys.length + 1)] := by
        cases historic <;> cases emptyHistory <;> rfl
      have meant : meaning (.merkleTreeResetAt slot depth historic keys emptyHistory) =
          if keys.isEmpty then [] else replace slot keys (emptyTree depth historic emptyHistory) := rfl
      rw [Pairs, groups, meant, last, filled, replaced]
      exact .cons opened (.cons pushed (.cons (plain rfl (tree_state_shaped _ _ _)) (.cons written .nil)))
    · have groups : (Op.listReset slot keys).fieldGroups =
          match keys.getLast? with
          | none => [[.native 0x10, .native 1] ++ (slotKey slot).fields, fields .native emptyList, [.native 0x91]]
          | some key => [operandGroup 7 (keys.take (keys.length - 1)).length
              ((slotKey slot).fields ++ (keys.take (keys.length - 1)).flatMap Aligned.fields),
            [.native 0x10, .native 1] ++ key.fields, fields .native emptyList,
            operandGroup 9 (keys.length + 1)] := by
        cases keys <;> rfl
      have meant : meaning (.listReset slot keys) = replace slot keys emptyList := rfl
      rw [Pairs, groups, meant, last, replaced]
      exact .cons opened (.cons pushed (.cons (plain rfl list_state_shaped) (.cons written .nil)))
    · have groups : (Op.mapRemove slot keys).fieldGroups =
          match keys.getLast? with
          | none => []
          | some key => [operandGroup 7 (keys.take (keys.length - 1)).length
              ((slotKey slot).fields ++ (keys.take (keys.length - 1)).flatMap Aligned.fields),
            [.native 0x10, .native 1] ++ key.fields, [.native 0x19], operandGroup 9 keys.length] := rfl
      have meant : meaning (.mapRemove slot keys) = match keys.getLast? with
          | none => []
          | some key => [enter slot (keys.take (keys.length - 1)), pushCell false (alignedCell key),
              .rem false, write keys.length] := rfl
      rw [Pairs, groups, meant, last]
      exact .cons opened (.cons pushed (.cons (plain rfl trivial) (.cons (write_match _) .nil)))

private theorem call_good (address entryPointHash : Expr (.bytes 32)) (commitment : Scalar) :
    Good ctx env [.native 3, .native 32, .native 32, .native (Field.modulus - 2),
        .bytesField address 0, .bytesField address 1, .bytesField entryPointHash 0,
        .bytesField entryPointHash 1, commitment]
      [bytesAtom 32 address, bytesAtom 32 entryPointHash, fieldAtom commitment] := by
  literal_cell

private theorem claims_match (address entryPointHash : Expr (.bytes 32)) (commitment : Scalar) :
    Pairs ctx env (.claimContractCall address entryPointHash commitment) :=
  .cons (plain rfl (show 0 < 16 by decide)) <| .cons (plain rfl (at_shaped _ _ _)) <|
    .cons (plain rfl (show 0 < 16 by decide)) <| .cons (plain rfl trivial) <|
    .cons (push_match false (call_good address entryPointHash commitment)) <| .cons (plain rfl trivial) <|
    .cons (plain rfl trivial) <| .cons (plain rfl (show 2 < 16 by decide)) <|
    .cons (plain rfl (show 0 < 16 by decide)) .nil

private theorem sum_match (effect : Nat) {writtenKey writtenAmount : List Scalar} {key amount : Cell Scalar}
    (keyGood : Good ctx env writtenKey key) (amountGood : Good ctx env writtenAmount amount) :
    Paired (Match ctx env) [[.native 0x40], [.native 0x80, .native 1, .native 1, .native effect],
      [.native 0x10, .native 1] ++ writtenKey, [.native 0x31], [.native 0x31], [.native 0x18],
      [.native 0x10, .native 1] ++ writtenAmount, [.native 0x40], [.native 0x08], [.native 0x12, .native 4],
      [.native 0x32], [.native 0x32], [.native 0x60, .native (Field.modulus - 1)],
      [.native 0x14], [.native 0xa2], [.native 0x40]] (effectSum effect key amount) :=
  .cons (plain rfl (show 0 < 16 by decide)) <| .cons (plain rfl (at_shaped _ _ _)) <|
    .cons (push_match false keyGood) <| .cons (plain rfl (show 1 < 16 by decide)) <|
    .cons (plain rfl (show 1 < 16 by decide)) <| .cons (plain rfl trivial) <|
    .cons (push_match false amountGood) <| .cons (plain rfl (show 0 < 16 by decide)) <|
    .cons (plain rfl trivial) <| .cons (plain rfl trivial) <| .cons (plain rfl (show 2 < 16 by decide)) <|
    .cons (plain rfl (show 2 < 16 by decide)) <| .cons (plain rfl (stack_shaped _ _)) <|
    .cons (plain rfl trivial) <| .cons (plain rfl (show 2 < 16 by decide)) <|
    .cons (plain rfl (show 0 < 16 by decide)) .nil

private theorem spend_key_good (color recipient : Expr (.bytes 32)) (isUnshielded isContract : Expr .bool) :
    Good ctx env ([.native 6, .native 1, .native 32, .native 32, .native 1, .native 32, .native 32] ++
      [.select isUnshielded (.native 1) (.native 0),
        .select isUnshielded (.bytesField color 0) (.native 0),
        .select isUnshielded (.bytesField color 1) (.native 0),
        .select isUnshielded (.native 0) (.bytesField color 0),
        .select isUnshielded (.native 0) (.bytesField color 1)] ++
      [.select isContract (.native 1) (.native 0),
        .select isContract (.bytesField recipient 0) (.native 0),
        .select isContract (.bytesField recipient 1) (.native 0),
        .select isContract (.native 0) (.bytesField recipient 0),
        .select isContract (.native 0) (.bytesField recipient 1)])
      (token color isUnshielded ++ eitherBytes isContract recipient recipient) := by
  refine cell_good rfl (by simp [token, eitherBytes]) ?_
  simp only [token, eitherBytes, List.cons_append, List.nil_append]
  ready

private theorem required_match (address : Expr (.bytes 32)) :
    Pairs ctx env (.requireContractCaller address) :=
  .cons (plain rfl (show 2 < 16 by decide)) <| .cons (plain rfl (at_shaped _ _ _)) <|
    .cons (popeq_match false (written := [.native 3, .native 1, .native 32, .native 32, .native 1,
      .bytesField address 0, .bytesField address 1, .native 0, .native 0]) (by literal_cell)) .nil

private theorem caller_good (present isContract first second third fourth : Scalar) :
    Good ctx env [.native 4, .native 1, .native 1, .native 32, .native 32, present, isContract, first, second,
      third, fourth] (callerCell present isContract [first, second, third, fourth]) := by
  literal_cell

private theorem caller_match (names : CallerBindings) : Pairs ctx env (.readCaller names) :=
  .cons (plain rfl (show 2 < 16 by decide)) <| .cons (plain rfl (at_shaped _ _ _)) <|
    .cons (plain rfl (show 0 < 16 by decide)) <| .cons (plain rfl trivial) <|
    .cons (push_match false (number_good 1 1 (by decide) (by decide))) <| .cons (plain rfl trivial) <|
    .cons (plain rfl trivial) <| .cons (push_match false (number_good 1 1 (by decide) (by decide))) <|
    .cons (plain rfl (show 0 < 16 by decide)) <| .cons (plain rfl trivial) <| .cons (plain rfl trivial) <|
    .cons (plain rfl trivial) <| .cons (push_match false (caller_good _ _ _ _ _ _)) <|
    .cons (popeq_match false (caller_good _ _ _ _ _ _)) .nil

private theorem balance_match (destination : String) (color : Expr (.bytes 32)) (isUnshielded : Expr .bool)
    (query : BalanceQuery) : Pairs ctx env (.readTokenBalance destination color isUnshielded query) := by
  cases query with
  | exact => all_pairs
  | compare less limit => cases less <;> all_pairs

private def eventData (kind : EventKind) (payload : Expr (.bytes kind.payloadSize)) : List Scalar :=
  if kind.payloadSize == 0 then [.native 1, .letE "_noctium_empty_event" payload (.native 0)]
  else (Aligned.bytes kind.payloadSize payload).fields

private theorem data_good (modulus : ctx.modulus = Field.modulus) (kind : EventKind)
    (payload : Expr (.bytes kind.payloadSize)) :
    Good ctx env (eventData kind payload) [bytesAtom kind.payloadSize payload] := by
  have small : kind.payloadSize < 2 ^ 32 := by cases kind <;> decide
  have good := aligned_good (ctx := ctx) (env := env) modulus (.bytes kind.payloadSize payload) small
  refine ⟨?_, good.2⟩
  unfold eventData
  split
  · cases kind <;> first
      | contradiction
      | exact settles_append (settles_self (written := [.native 1])) (settles_empty _ payload)
  · exact good.1

private theorem event_match (modulus : ctx.modulus = Field.modulus) (kind : EventKind)
    (payload : Expr (.bytes kind.payloadSize)) : Pairs ctx env (.emitEvent kind payload) := by
  have good := data_good (ctx := ctx) (env := env) modulus kind payload
  have groups : (Op.emitEvent kind payload).fieldGroups =
      [[.native 0x10, .native 0x33, .native 1, .native 1, .native 4, .native 1,
        .native 1, .native 1, .native 1, .native kind.tag, .native 1] ++ eventData kind payload,
        [.native 0x09]] := rfl
  have meant : meaning (.emitEvent kind payload) = [.push false (.array [.cell (number 4 1),
      .cell (number 1 (eventTag kind)), .cell (eventCell kind payload)]), .log] := rfl
  rw [Pairs, groups, meant, event_tag, event_cell]
  refine .cons (fun _ => ⟨?_, (number_good 4 1 (by decide) (by decide)).2,
    (number_good 1 kind.tag (by decide) (by decide)).2, good.2, trivial⟩) (.cons (plain rfl trivial) .nil)
  have same : fields Expr.native (.push false (.array [.cell (number 4 1), .cell (number 1 kind.tag),
      .cell [bytesAtom kind.payloadSize payload]])) =
      [.native 0x10, .native 0x33, .native 1, .native 1, .native 4, .native 1,
        .native 1, .native 1, .native 1, .native kind.tag, .native 1] ++
          cellFields .native [bytesAtom kind.payloadSize payload] := by
    simp [fields, stateFields, itemFields, number, wordAtom, cellFields, tag]
  rw [same]
  exact settles_append settles_self good.1

theorem operation_matches (modulus : ctx.modulus = Field.modulus) (op : Op) (placed : Placed op) :
    Pairs ctx env op := by
  have none := noKeys
  cases op <;> simp only [Placed] at placed
  case index slot pushPath => cases pushPath <;> exact .cons (plain rfl (at_shaped _ _ _)) .nil
  case mapIndex => exact .cons (map_path_match modulus _ placed.2) .nil
  case indexRecordPath => exact .cons (record_path_match modulus _ placed.2.1 placed.2.2) .nil
  case indexPath => exact .cons (path_match modulus _ _ placed.2) .nil
  case push value storage => exact .cons (push_match storage (aligned_good modulus value placed)) .nil
  case pushFields storage => exact .cons (push_match storage (record_good modulus placed)) .nil
  case numberedInsert advance =>
    have keys := placed.2.1
    have key := placed.2.2
    cases advance <;> pairs
  case counterBound bound _ =>
    have keys := placed.2
    cases bound <;> pairs
  case listLength | mapSize | mapIsEmpty | counterLessThan | merkleTreeResetHistoryAt | listPopFront =>
    have keys := placed.2
    pairs
  case merkleTreeIsFullAt =>
    have keys := placed.2.2
    pairs
  case merkleTreeCheckRootAt historic _ _ _ | merkleTreeInsertHashAt historic _ _ |
      merkleTreeInsertHashIndexAt historic _ _ _ =>
    have keys := placed.2
    cases historic <;> pairs
  case listHead | listPushFront | mapRemoveRecord =>
    have keys := placed.2.1
    have record := placed.2.2
    pairs
    all_goals exact record_node_match modulus record
  case blockTimeCompare before _ => cases before <;> pairs
  case merkleTreeReset => exact (resets_match modulus _ _ none false false).1
  case historicMerkleTreeReset => exact (resets_match modulus _ _ none false false).2.1
  case merkleTreeResetAt => exact (resets_match modulus _ _ placed.2.2 _ _).2.2.1
  case listReset => exact (resets_match modulus _ 0 placed.2 false false).2.2.2.1
  case mapRemove => exact (resets_match modulus _ 0 placed.2 false false).2.2.2.2
  case claimContractCall => exact claims_match _ _ _
  case claimShielded => exact effect_set _ _ _ (claim_slot _)
  case shielded action nonce color amount address =>
    rw [Pairs, meaning, action_hash]
    exact effect_set _ _ action.kind (action_slot action)
  case mintShielded => exact sum_match 4 (digest_good _) (counter_good _)
  case mintUnshielded => exact sum_match 5 (digest_good _) (counter_good _)
  case incUnshieldedInputs => exact sum_match 6 (token_good _ _) (amount_good _)
  case incUnshieldedOutputs => exact sum_match 7 (token_good _ _) (amount_good _)
  case claimUnshieldedCoinSpend => exact sum_match 8 (spend_key_good _ _ _ _) (amount_good _)
  case requireContractCaller => exact required_match _
  case readCaller => exact caller_match _
  case readTokenBalance => exact balance_match _ _ _ _
  case emitEvent => exact event_match modulus _ _
  all_goals pairs

end Noctium.Verification.LedgerInstructionMatches
