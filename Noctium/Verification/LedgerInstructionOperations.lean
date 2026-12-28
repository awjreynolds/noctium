import Noctium.Verification.LedgerInstructionGroups

namespace Noctium.Verification.LedgerInstructionOperations

open LedgerInstruction LedgerInstructionCells LedgerInstructionLayouts LedgerInstructionGroups
  EvaluatedBounds
open Backend.Impact (Scalar Aligned Op operandGroup slotKey)

abbrev FittingKeys (keys : List Aligned) : Prop := ∀ key ∈ keys, Fitting key

abbrev TreeHeight (depth : Nat) : Prop := 2 ≤ depth ∧ depth ≤ 32

def Placed : Op → Prop
  | .dup | .newMap | .member | .insert _ | .addImmediate _ | .subImmediate _ | .checkpoint
  | .claimContractCall .. | .claimShielded .. | .shielded .. | .mintShielded .. | .mintUnshielded ..
  | .incUnshieldedInputs .. | .incUnshieldedOutputs .. | .claimUnshieldedCoinSpend ..
  | .requireContractCaller _ | .readCaller _ | .readContractAddress _ | .readTokenBalance ..
  | .blockTimeCompare .. | .emitEvent .. => True
  | .push value _ | .popeq value => Fitting value
  | .pushFields _ values _ | .popeqFields _ values => FittingRecord values
  | .index slot _ | .merkleTreeCheckRoot slot .. | .merkleTreeInsertHash slot ..
  | .merkleTreeInsertHashIndex slot .. | .historicMerkleTreeCheckRoot slot ..
  | .historicMerkleTreeInsertHash slot .. | .historicMerkleTreeInsertHashIndex slot ..
  | .merkleTreeResetHistory slot _ => slot < 256
  | .merkleTreeIsFull slot depth _ | .merkleTreeReset slot depth
  | .historicMerkleTreeReset slot depth => slot < 256 ∧ TreeHeight depth
  | .mapIndex slot key => slot < 256 ∧ Fitting key
  | .indexPath slot _ keys | .listLength slot keys _ | .mapSize slot keys _
  | .mapIsEmpty slot keys _ | .counterBound slot keys .. | .counterLessThan slot keys ..
  | .merkleTreeCheckRootAt slot _ _ keys .. | .merkleTreeInsertHashAt slot _ _ keys _
  | .merkleTreeInsertHashIndexAt slot _ _ keys .. | .merkleTreeResetHistoryAt slot _ keys
  | .listPopFront slot keys | .listReset slot keys | .mapRemove slot keys =>
    slot < 256 ∧ FittingKeys keys
  | .merkleTreeIsFullAt slot depth keys _ | .merkleTreeResetAt slot depth _ keys _ =>
    slot < 256 ∧ TreeHeight depth ∧ FittingKeys keys
  | .numberedInsert slot keys key _ => slot < 256 ∧ FittingKeys keys ∧ Fitting key
  | .indexRecordPath slot _ values keys | .listHead slot keys _ values
  | .listPushFront slot keys _ values | .mapRemoveRecord slot _ keys values =>
    slot < 256 ∧ FittingKeys keys ∧ FittingRecord values

variable {ctx : EvalContext} {env : EvalEnv}

abbrev Decodes (ctx : EvalContext) (env : EvalEnv) (group : List Scalar) : Prop :=
  group ≠ [] → ReadsAs ctx env instruction group

theorem slot_fits {slot : Nat} (small : slot < 256) : Fitting (slotKey slot) := by
  refine ⟨by decide, by decide, fun ctx env word modulus evaluated => ?_⟩
  rw [(native_eval modulus evaluated).1]
  exact small

private theorem one {a : Nat} (modulus : ctx.modulus = Field.modulus)
    (known : ∃ value, Reads instruction [a] value) : Decodes ctx env [.native a] :=
  fun _ => literals_read modulus [a] known

private theorem two {a b : Nat} (modulus : ctx.modulus = Field.modulus)
    (known : ∃ value, Reads instruction [a, b] value) : Decodes ctx env [.native a, .native b] :=
  fun _ => literals_read modulus [a, b] known

private theorem three {a b c : Nat} (modulus : ctx.modulus = Field.modulus)
    (known : ∃ value, Reads instruction [a, b, c] value) :
    Decodes ctx env [.native a, .native b, .native c] :=
  fun _ => literals_read modulus [a, b, c] known

private theorem four {a b c d : Nat} (modulus : ctx.modulus = Field.modulus)
    (known : ∃ value, Reads instruction [a, b, c, d] value) :
    Decodes ctx env [.native a, .native b, .native c, .native d] :=
  fun _ => literals_read modulus [a, b, c, d] known

private theorem five {a b c d e : Nat} (modulus : ctx.modulus = Field.modulus)
    (known : ∃ value, Reads instruction [a, b, c, d, e] value) :
    Decodes ctx env [.native a, .native b, .native c, .native d, .native e] :=
  fun _ => literals_read modulus [a, b, c, d, e] known

private theorem pushed (modulus : ctx.modulus = Field.modulus) {value : Aligned} (fits : Fitting value) :
    Decodes ctx env ([.native 0x10, .native 1] ++ value.fields) :=
  fun _ => push_reads modulus false (aligned_reads modulus value fits)

private theorem stored (modulus : ctx.modulus = Field.modulus) {value : Aligned} (fits : Fitting value) :
    Decodes ctx env ([.native 0x11, .native 1] ++ value.fields) :=
  fun _ => push_reads modulus true (aligned_reads modulus value fits)

private theorem popped (modulus : ctx.modulus = Field.modulus) {value : Aligned} (fits : Fitting value) :
    Decodes ctx env ([.native 0x0c] ++ value.fields) :=
  fun _ => popeq_reads modulus false (aligned_reads modulus value fits)

private theorem compared (modulus : ctx.modulus = Field.modulus) {value : Aligned} (fits : Fitting value) :
    Decodes ctx env ([.native 0x0d] ++ value.fields) :=
  fun _ => popeq_reads modulus true (aligned_reads modulus value fits)

private theorem operand {family : Fin 16} {number : Nat} {payload : List Scalar}
    (read : (small : number < 16) →
      ReadsAs ctx env instruction (.native (16 * family.val + number) :: payload)) :
    Decodes ctx env (operandGroup family number payload) := by
  intro present
  unfold operandGroup at present ⊢
  split at present
  · next small => simpa [small] using read small
  · exact absurd rfl present

private theorem path (modulus : ctx.modulus = Field.modulus) (pushPath : Bool) {slot : Nat}
    {keys : List Aligned} (small : slot < 256) (fits : FittingKeys keys) :
    Decodes ctx env (operandGroup (if pushPath then 7 else 5) keys.length
      ((slotKey slot).fields ++ keys.flatMap Aligned.fields)) := by
  refine operand fun few => ?_
  have read := path_reads (ctx := ctx) (env := env) (keys := (slotKey slot :: keys).map Aligned.fields)
    modulus pushPath (low := keys.length) (by simp) few (fun fields inside => by
      obtain ⟨key, member, rfl⟩ := List.mem_map.mp inside
      refine aligned_reads modulus key ?_
      rcases List.mem_cons.mp member with rfl | member
      · exact slot_fits small
      · exact fits key member)
  simp only [List.map_cons, List.flatten_cons] at read
  cases pushPath <;> exact read

private theorem inserted (modulus : ctx.modulus = Field.modulus) (levels : Nat) :
    Decodes ctx env (operandGroup 9 levels) :=
  operand fun small => insert_reads modulus false small

private theorem inserted_cached (modulus : ctx.modulus = Field.modulus) (levels : Nat) :
    Decodes ctx env (operandGroup 10 levels) :=
  operand fun small => insert_reads modulus true small

private theorem single_path (modulus : ctx.modulus = Field.modulus) (pushPath : Bool)
    {fields : List Scalar} (good : ReadsAs ctx env cell fields) :
    Decodes ctx env ([.native (if pushPath then 0x70 else 0x50)] ++ fields) := by
  have read := path_reads (keys := [fields]) (low := 0) modulus pushPath rfl (by decide)
    (fun other inside => List.mem_singleton.mp inside ▸ good)
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at read
  cases pushPath <;> exact fun _ => read

private theorem immediate (modulus : ctx.modulus = Field.modulus) (amount : Expr (.uint (2 ^ 32 - 1))) :
    Decodes ctx env [.native 0x0e, .cast .native amount] ∧
      Decodes ctx env [.native 0x0f, .cast .native amount] :=
  ⟨fun _ => immediate_reads modulus .addi (by decide) (fun _ => rfl) amount,
    fun _ => immediate_reads modulus .subi (by decide) (fun _ => rfl) amount⟩

private theorem slot_reads (modulus : ctx.modulus = Field.modulus) {slot : Nat} (small : slot < 256) :
    ReadsAs ctx env cell (slotKey slot).fields := aligned_reads modulus _ (slot_fits small)

private theorem mapped (modulus : ctx.modulus = Field.modulus) {slot : Nat} {key : Aligned}
    (small : slot < 256) (fits : Fitting key) :
    Decodes ctx env ([.native 0x51] ++ (slotKey slot).fields ++ key.fields) := by
  have read := path_reads (ctx := ctx) (env := env) (keys := [(slotKey slot).fields, key.fields])
    (low := 1) modulus false rfl (by decide) (fun fields inside => by
      rcases List.mem_cons.mp inside with rfl | inside
      · exact slot_reads modulus small
      · cases List.mem_singleton.mp inside
        exact aligned_reads modulus key fits)
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at read
  exact fun _ => by simpa using read

private theorem record_path (modulus : ctx.modulus = Field.modulus) {slot : Nat} {keys : List Aligned}
    {values : List LedgerFieldExpr} (small : slot < 256) (fits : FittingKeys keys)
    (record : FittingRecord values) :
    Decodes ctx env (operandGroup 5 (keys.length + 1)
      ((slotKey slot).fields ++ keys.flatMap Aligned.fields ++ recordSequence values)) := by
  refine operand fun few => ?_
  have read := path_reads (ctx := ctx) (env := env)
    (keys := (slotKey slot).fields :: keys.map Aligned.fields ++ [recordSequence values])
    modulus false (low := keys.length + 1) (by simp) few (fun fields inside => by
      rcases List.mem_append.mp inside with inside | inside
      · rcases List.mem_cons.mp inside with rfl | inside
        · exact slot_reads modulus small
        · obtain ⟨key, member, rfl⟩ := List.mem_map.mp inside
          exact aligned_reads modulus key (fits key member)
      · cases List.mem_singleton.mp inside
        exact record_sequence_reads modulus record)
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] at read
  exact read

private theorem pushed_record (modulus : ctx.modulus = Field.modulus) (storage : Bool)
    {values : List LedgerFieldExpr} (record : FittingRecord values) :
    Decodes ctx env ([.native (if storage then 0x11 else 0x10), .native 1] ++ recordSequence values) :=
  fun _ => push_reads modulus storage (record_sequence_reads modulus record)

private theorem popped_record (modulus : ctx.modulus = Field.modulus)
    {values : List LedgerFieldExpr} (record : FittingRecord values) :
    Decodes ctx env ([.native 0x0c] ++ recordSequence values) :=
  fun _ => popeq_reads modulus false (record_sequence_reads modulus record)

macro "read_groups" modulus:ident small:term " and " keys:term : tactic =>
  `(tactic| repeat' first
    | exact List.forall_mem_nil _
    | exact one $modulus ⟨_, fun _ => rfl⟩
    | exact two $modulus ⟨_, fun _ => rfl⟩
    | exact three $modulus ⟨_, fun _ => rfl⟩
    | exact four $modulus ⟨_, fun _ => rfl⟩
    | exact five $modulus ⟨_, fun _ => rfl⟩
    | exact path $modulus false $small $keys
    | exact path $modulus true $small $keys
    | exact inserted $modulus _
    | exact inserted_cached $modulus _
    | exact pushed $modulus trivial
    | exact stored $modulus trivial
    | exact popped $modulus trivial
    | exact compared $modulus trivial
    | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩)

abbrev AllDecode (ctx : EvalContext) (env : EvalEnv) (op : Op) : Prop :=
  ∀ group ∈ op.fieldGroups, Decodes ctx env group

variable {slot depth : Nat} {keys : List Aligned}

private theorem sizes_decode (modulus : ctx.modulus = Field.modulus) (small : slot < 256)
    (fits : FittingKeys keys) (value : Expr (.uint (2 ^ 64 - 1))) (destination : String) :
    AllDecode ctx env (.listLength slot keys value) ∧ AllDecode ctx env (.mapSize slot keys value) ∧
      AllDecode ctx env (.mapIsEmpty slot keys destination) := by
  refine ⟨?_, ?_, ?_⟩ <;> read_groups modulus small and fits

private theorem counters_decode (modulus : ctx.modulus = Field.modulus) (small : slot < 256)
    (fits : FittingKeys keys) (bound : CounterBound) (threshold : Expr (.uint (2 ^ 64 - 1)))
    (destination : String) :
    AllDecode ctx env (.counterBound slot keys bound threshold) ∧
      AllDecode ctx env (.counterLessThan slot keys threshold destination) := by
  refine ⟨?_, ?_⟩
  · cases bound <;> read_groups modulus small and fits
  · read_groups modulus small and fits

private theorem numbered_decode (modulus : ctx.modulus = Field.modulus) (small : slot < 256)
    (fits : FittingKeys keys) {key : Aligned} (keyFits : Fitting key) (advance : _root_.Bool) :
    AllDecode ctx env (.numberedInsert slot keys key advance) := by
  have push := pushed (ctx := ctx) (env := env) modulus keyFits
  cases advance <;> read_groups modulus small and fits <;> exact push

private theorem tree_queries_decode (modulus : ctx.modulus = Field.modulus) (small : slot < 256)
    (fits : FittingKeys keys) (depth : Nat) (historic : _root_.Bool) (expected : Expr .native)
    (destination : String) :
    AllDecode ctx env (.merkleTreeIsFullAt slot depth keys destination) ∧
      AllDecode ctx env (.merkleTreeCheckRootAt slot depth historic keys expected destination) := by
  refine ⟨?_, ?_⟩
  · read_groups modulus small and fits
  · cases historic <;> read_groups modulus small and fits

private theorem tree_inserts_decode (modulus : ctx.modulus = Field.modulus) (small : slot < 256)
    (fits : FittingKeys keys) (depth : Nat) (historic : _root_.Bool) (hash : Expr (.bytes 32)) :
    AllDecode ctx env (.merkleTreeInsertHashAt slot depth historic keys hash) := by
  cases historic <;> read_groups modulus small and fits

private theorem tree_indexed_inserts_decode (modulus : ctx.modulus = Field.modulus) (small : slot < 256)
    (fits : FittingKeys keys) (depth : Nat) (historic : _root_.Bool) (hash : Expr (.bytes 32))
    (index : Expr (.uint (2 ^ 64 - 1))) :
    AllDecode ctx env (.merkleTreeInsertHashIndexAt slot depth historic keys hash index) := by
  cases historic <;> read_groups modulus small and fits

private theorem history_reset_decode (modulus : ctx.modulus = Field.modulus) (small : slot < 256)
    (fits : FittingKeys keys) (depth : Nat) :
    AllDecode ctx env (.merkleTreeResetHistoryAt slot depth keys) := by
  read_groups modulus small and fits

private theorem blank_tree (modulus : ctx.modulus = Field.modulus) (height : TreeHeight depth)
    (historic emptyHistory : _root_.Bool) :
    Decodes ctx env (((Op.merkleTreeResetAt 0 depth historic [slotKey 0] emptyHistory).fieldGroups.drop 2).headD []) := by
  have tree := state_tree (ctx := ctx) (env := env) modulus height.1 height.2
  have count := state_cell modulus (aligned_reads (ctx := ctx) (env := env) modulus
    (.counter (.uint (2 ^ 64 - 1) 0)) trivial)
  intro _
  cases historic
  · exact push_state_reads modulus true (state_array (items := [_, _]) modulus (by simp) (by simp)
      (List.forall_mem_cons.mpr ⟨tree, List.forall_mem_cons.mpr ⟨count, List.forall_mem_nil _⟩⟩))
  · cases emptyHistory
    · have history := state_entry modulus (aligned_reads (ctx := ctx) (env := env) modulus
        (.field (.native 0)) trivial)
      exact push_state_reads modulus true (state_array (items := [_, _, _]) modulus (by simp) (by simp)
        (List.forall_mem_cons.mpr ⟨tree, List.forall_mem_cons.mpr ⟨count, List.forall_mem_cons.mpr
          ⟨history, List.forall_mem_nil _⟩⟩⟩))
    · have history := state_literal (ctx := ctx) (env := env) (code := 2) modulus ⟨.emptyMap, fun _ _ => rfl⟩
      exact push_state_reads modulus true (state_array (items := [_, _, _]) modulus (by simp) (by simp)
        (List.forall_mem_cons.mpr ⟨tree, List.forall_mem_cons.mpr ⟨count, List.forall_mem_cons.mpr
          ⟨history, List.forall_mem_nil _⟩⟩⟩))

private theorem tree_resets_decode (modulus : ctx.modulus = Field.modulus) (small : slot < 256)
    (height : TreeHeight depth) (fits : FittingKeys keys) (historic emptyHistory : _root_.Bool) :
    AllDecode ctx env (.merkleTreeReset slot depth) ∧
      AllDecode ctx env (.historicMerkleTreeReset slot depth) ∧
      AllDecode ctx env (.merkleTreeResetAt slot depth historic keys emptyHistory) := by
  refine ⟨?_, ?_, ?_⟩
  · refine List.forall_mem_cons.mpr ⟨pushed modulus (slot_fits small), List.forall_mem_cons.mpr
      ⟨blank_tree modulus height false false, List.forall_mem_cons.mpr
        ⟨one modulus ⟨_, fun _ => rfl⟩, List.forall_mem_nil _⟩⟩⟩
  · refine List.forall_mem_cons.mpr ⟨pushed modulus (slot_fits small), List.forall_mem_cons.mpr
      ⟨blank_tree modulus height true false, List.forall_mem_cons.mpr
        ⟨one modulus ⟨_, fun _ => rfl⟩, List.forall_mem_nil _⟩⟩⟩
  · intro group inside
    cases last : keys.getLast? with
    | none =>
      cases List.getLast?_eq_none_iff.mp last
      cases inside
    | some key =>
      have shape : (Op.merkleTreeResetAt slot depth historic keys emptyHistory).fieldGroups =
          match keys.getLast? with
          | none => []
          | some key => [operandGroup 7 (keys.take (keys.length - 1)).length
              ((slotKey slot).fields ++ (keys.take (keys.length - 1)).flatMap Aligned.fields),
            [.native 0x10, .native 1] ++ key.fields,
            ((Op.merkleTreeResetAt 0 depth historic [slotKey 0] emptyHistory).fieldGroups.drop 2).headD [],
            operandGroup 9 (keys.length + 1)] := rfl
      rw [last] at shape
      rw [shape] at inside
      revert group
      exact List.forall_mem_cons.mpr ⟨path modulus true small (fun key member =>
          fits key (List.mem_of_mem_take member)), List.forall_mem_cons.mpr
        ⟨pushed modulus (fits key (List.mem_of_getLast? last)), List.forall_mem_cons.mpr
          ⟨blank_tree modulus height historic emptyHistory, List.forall_mem_cons.mpr
            ⟨inserted modulus _, List.forall_mem_nil _⟩⟩⟩⟩

private theorem last_split {shape : Aligned → List (List Scalar)} {groups : List (List Scalar)}
    (known : groups = match keys.getLast? with
      | none => []
      | some key => shape key)
    (good : ∀ key ∈ keys, ∀ group ∈ shape key, Decodes ctx env group) :
    ∀ group ∈ groups, Decodes ctx env group := by
  subst known
  cases last : keys.getLast? with
  | none => exact List.forall_mem_nil _
  | some key => exact good key (List.mem_of_getLast? last)

private theorem empty_list_push (modulus : ctx.modulus = Field.modulus) :
    Decodes ctx env [.native 0x11, .native 51, .native 0, .native 0, .native 1, .native 1, .native 8,
      .native 0] :=
  fun _ => literals_read modulus [0x11, 51, 0, 0, 1, 1, 8, 0] ⟨_, fun _ => rfl⟩

private theorem parents_fit (fits : FittingKeys keys) : FittingKeys (keys.take (keys.length - 1)) :=
  fun key member => fits key (List.mem_of_mem_take member)

private theorem list_node (modulus : ctx.modulus = Field.modulus) {values : List LedgerFieldExpr}
    (record : FittingRecord values) :
    Decodes ctx env ([.native 0x11, .native 51, .native 1] ++ recordSequence values ++
      [.native 0, .native 0]) := by
  intro _
  have cell := state_cell modulus (record_sequence_reads (ctx := ctx) (env := env) modulus record)
  have null := state_literal (ctx := ctx) (env := env) (code := 0) modulus ⟨.null, fun _ _ => rfl⟩
  have read := push_state_reads modulus true (state_array (items := [_, _, _]) modulus (by simp) (by simp)
    (List.forall_mem_cons.mpr ⟨cell, List.forall_mem_cons.mpr ⟨null, List.forall_mem_cons.mpr
      ⟨null, List.forall_mem_nil _⟩⟩⟩))
  simpa using read

private theorem lists_decode (modulus : ctx.modulus = Field.modulus) (small : slot < 256)
    (fits : FittingKeys keys) :
    AllDecode ctx env (.listPopFront slot keys) ∧ AllDecode ctx env (.listReset slot keys) ∧
      AllDecode ctx env (.mapRemove slot keys) := by
  refine ⟨?_, ?_, ?_⟩
  · read_groups modulus small and fits
  · cases keys with
    | nil =>
      exact List.forall_mem_cons.mpr ⟨pushed modulus (slot_fits small), List.forall_mem_cons.mpr
        ⟨empty_list_push modulus, List.forall_mem_cons.mpr
          ⟨one modulus ⟨_, fun _ => rfl⟩, List.forall_mem_nil _⟩⟩⟩
    | cons first rest =>
      refine last_split (keys := first :: rest) (shape := fun key =>
        [operandGroup 7 ((first :: rest).take ((first :: rest).length - 1)).length
            ((slotKey slot).fields ++
              ((first :: rest).take ((first :: rest).length - 1)).flatMap Aligned.fields),
          [.native 0x10, .native 1] ++ key.fields,
          [.native 0x11, .native 51, .native 0, .native 0, .native 1, .native 1, .native 8, .native 0],
          operandGroup 9 ((first :: rest).length + 1)]) rfl fun key member => ?_
      exact List.forall_mem_cons.mpr ⟨path modulus true small (parents_fit fits), List.forall_mem_cons.mpr
        ⟨pushed modulus (fits key member), List.forall_mem_cons.mpr
          ⟨empty_list_push modulus, List.forall_mem_cons.mpr ⟨inserted modulus _, List.forall_mem_nil _⟩⟩⟩⟩
  · refine last_split rfl fun key member => ?_
    exact List.forall_mem_cons.mpr ⟨path modulus true small (parents_fit fits), List.forall_mem_cons.mpr
      ⟨pushed modulus (fits key member), List.forall_mem_cons.mpr
        ⟨one modulus ⟨_, fun _ => rfl⟩, List.forall_mem_cons.mpr
          ⟨inserted modulus _, List.forall_mem_nil _⟩⟩⟩⟩

private theorem record_lists_decode (modulus : ctx.modulus = Field.modulus) (small : slot < 256)
    (fits : FittingKeys keys) {values : List LedgerFieldExpr} (record : FittingRecord values)
    (schema : Lean.Json) :
    AllDecode ctx env (.listHead slot keys schema values) ∧
      AllDecode ctx env (.listPushFront slot keys schema values) ∧
      AllDecode ctx env (.mapRemoveRecord slot schema keys values) := by
  have node := list_node (ctx := ctx) (env := env) modulus record
  have pop := popped_record (ctx := ctx) (env := env) modulus record
  have push := pushed_record (ctx := ctx) (env := env) modulus false record
  refine ⟨?_, ?_, ?_⟩ <;> read_groups modulus small and fits
  all_goals first | exact pop | exact node | exact push

macro "read_parts" : tactic =>
  `(tactic| repeat' first
    | exact List.forall_mem_nil _
    | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩)

private abbrev colorParts (color : Expr (.bytes 32)) (isUnshielded : Expr .bool) : List Part :=
  [⟨.native 1, [.select isUnshielded (.native 1) (.native 0)]⟩,
    ⟨.native 32, [.select isUnshielded (.bytesField color 0) (.native 0),
      .select isUnshielded (.bytesField color 1) (.native 0)]⟩,
    ⟨.native 32, [.select isUnshielded (.native 0) (.bytesField color 0),
      .select isUnshielded (.native 0) (.bytesField color 1)]⟩]

private theorem color_parts (modulus : ctx.modulus = Field.modulus) (color : Expr (.bytes 32))
    (isUnshielded : Expr .bool) : ∀ part ∈ colorParts color isUnshielded, part.Reads ctx env :=
  List.forall_mem_cons.mpr ⟨bit_part modulus _, List.forall_mem_cons.mpr
    ⟨(chosen_digest_part modulus isUnshielded color).1, List.forall_mem_cons.mpr
      ⟨(chosen_digest_part modulus isUnshielded color).2, List.forall_mem_nil _⟩⟩⟩

private theorem claims_decode (modulus : ctx.modulus = Field.modulus)
    (address entryPointHash digest : Expr (.bytes 32)) (commitment : Scalar) (kind : ShieldedClaimKind) :
    AllDecode ctx env (.claimContractCall address entryPointHash commitment) ∧
      AllDecode ctx env (.claimShielded kind digest) := by
  have call := parts_cell (ctx := ctx) (env := env) modulus
    (parts := [⟨.native 32, (List.range 2).map (.bytesField address)⟩,
      ⟨.native 32, (List.range 2).map (.bytesField entryPointHash)⟩,
      ⟨.native (Field.modulus - 2), [commitment]⟩]) (by simp)
    (List.forall_mem_cons.mpr ⟨bytes_part modulus (by decide) address, List.forall_mem_cons.mpr
      ⟨bytes_part modulus (by decide) entryPointHash, List.forall_mem_cons.mpr
        ⟨field_part modulus commitment, List.forall_mem_nil _⟩⟩⟩)
  refine ⟨?_, ?_⟩
  · read_groups modulus (Nat.zero_lt_succ _) and (List.forall_mem_nil _)
    exact fun _ => push_reads modulus false call
  · have push := pushed (ctx := ctx) (env := env) modulus (value := .bytes32 digest) trivial
    cases kind <;> read_groups modulus (Nat.zero_lt_succ _) and (List.forall_mem_nil _) <;> exact push

private theorem mints_decode (modulus : ctx.modulus = Field.modulus) (domain : Expr (.bytes 32))
    (amount : Expr (.uint (2 ^ 64 - 1))) :
    AllDecode ctx env (.mintShielded domain amount) ∧ AllDecode ctx env (.mintUnshielded domain amount) := by
  have push := pushed (ctx := ctx) (env := env) modulus (value := .bytes32 domain) trivial
  refine ⟨?_, ?_⟩ <;> read_groups modulus (Nat.zero_lt_succ _) and (List.forall_mem_nil _) <;> exact push

private theorem accumulated_decode (modulus : ctx.modulus = Field.modulus) {parts : List Part}
    (few : parts.length < 256) (good : ∀ part ∈ parts, part.Reads ctx env)
    (amount : Expr (.uint balanceMaximum)) :
    Decodes ctx env ([.native 0x10, .native 1] ++
        (.native parts.length :: parts.map (·.tag) ++ parts.flatMap (·.payload))) ∧
      Decodes ctx env ([.native 0x10, .native 1] ++ [.native 1, .native 16, .cast .native amount]) ∧
      Decodes ctx env ([.native 0x0c] ++ [.native 1, .native 16, .cast .native amount]) :=
  ⟨fun _ => push_reads modulus false (parts_cell modulus few good),
    fun _ => push_reads modulus false (amount_reads modulus amount),
    fun _ => popeq_reads modulus false (amount_reads modulus amount)⟩

private theorem unshielded_decode (modulus : ctx.modulus = Field.modulus) (color recipient : Expr (.bytes 32))
    (amount : Expr (.uint balanceMaximum)) (isUnshielded isContract : Expr .bool) :
    AllDecode ctx env (.incUnshieldedInputs color amount isUnshielded) ∧
      AllDecode ctx env (.incUnshieldedOutputs color amount isUnshielded) ∧
      AllDecode ctx env (.claimUnshieldedCoinSpend color amount isUnshielded isContract recipient) := by
  have token := accumulated_decode modulus (by simp) (color_parts (ctx := ctx) (env := env) modulus color isUnshielded) amount
  have spend := accumulated_decode (parts := colorParts color isUnshielded ++ colorParts recipient isContract)
    modulus (by simp) (fun part inside => (List.mem_append.mp inside).elim
      (color_parts (ctx := ctx) (env := env) modulus color isUnshielded part)
      (color_parts modulus recipient isContract part)) amount
  refine ⟨?_, ?_, ?_⟩ <;> read_groups modulus (Nat.zero_lt_succ _) and (List.forall_mem_nil _)
  all_goals first | exact token.1 | exact token.2.1 | exact spend.1

private theorem callers_decode (modulus : ctx.modulus = Field.modulus) (address : Expr (.bytes 32))
    (names : CallerBindings) (destination : String) :
    AllDecode ctx env (.requireContractCaller address) ∧ AllDecode ctx env (.readCaller names) ∧
      AllDecode ctx env (.readContractAddress destination) := by
  have required := parts_cell (ctx := ctx) (env := env) modulus
    (parts := [⟨.native 1, [.native 1]⟩, ⟨.native 32, (List.range 2).map (.bytesField address)⟩,
      ⟨.native 32, [.native 0, .native 0]⟩]) (by simp)
    (List.forall_mem_cons.mpr ⟨width_part modulus (by decide) (by decide)
        (fun _ evaluated => by rw [(native_eval modulus evaluated).1]; decide), List.forall_mem_cons.mpr
      ⟨bytes_part modulus (by decide) address, List.forall_mem_cons.mpr
        ⟨zero_digest_part modulus, List.forall_mem_nil _⟩⟩⟩)
  have result := parts_cell (ctx := ctx) (env := env) modulus
    (parts := [⟨.native 1, [.select (.ref names.present) (.native 1) (.native 0)]⟩,
      ⟨.native 1, [.select (.ref names.isContract) (.native 1) (.native 0)]⟩,
      ⟨.native 32, (List.range 2).map (.bytesField (.ref names.contractAddress))⟩,
      ⟨.native 32, (List.range 2).map (.bytesField (.ref names.userAddress))⟩]) (by simp)
    (List.forall_mem_cons.mpr ⟨bit_part modulus _, List.forall_mem_cons.mpr ⟨bit_part modulus _,
      List.forall_mem_cons.mpr ⟨bytes_part modulus (by decide) _, List.forall_mem_cons.mpr
        ⟨bytes_part modulus (by decide) _, List.forall_mem_nil _⟩⟩⟩⟩)
  have blank : Decodes ctx env ([0x10, 1, 4, 1, 1, 32, 32, 0, 0, 0, 0, 0, 0].map .native) :=
    fun _ => literals_read modulus _ ⟨_, fun _ => rfl⟩
  refine ⟨?_, ?_, ?_⟩ <;> read_groups modulus (Nat.zero_lt_succ _) and (List.forall_mem_nil _)
  · exact fun _ => popeq_reads modulus false required
  · exact blank
  · exact fun _ => popeq_reads modulus false result

private theorem balances_decode (modulus : ctx.modulus = Field.modulus) (destination : String)
    (color : Expr (.bytes 32)) (isUnshielded : Expr .bool) (query : BalanceQuery) :
    AllDecode ctx env (.readTokenBalance destination color isUnshielded query) := by
  have cell := parts_cell modulus (by simp) (color_parts (ctx := ctx) (env := env) modulus color isUnshielded)
  have token := fun amount => accumulated_decode modulus (by simp)
    (color_parts (ctx := ctx) (env := env) modulus color isUnshielded) amount
  have found := single_path modulus false cell
  cases query with
  | exact =>
    read_groups modulus (Nat.zero_lt_succ _) and (List.forall_mem_nil _)
    all_goals first | exact (token (.uint balanceMaximum 0)).1 | exact (token _).2.1 | exact found | exact (token _).2.2
  | compare less limit =>
    cases less <;> read_groups modulus (Nat.zero_lt_succ _) and (List.forall_mem_nil _)
    all_goals first | exact (token (.uint balanceMaximum 0)).1 | exact (token _).2.1 | exact found

private theorem time_decode (modulus : ctx.modulus = Field.modulus) (destination : String)
    (before : _root_.Bool) (deadline : Expr (.uint (2 ^ 64 - 1))) :
    AllDecode ctx env (.blockTimeCompare destination before deadline) := by
  cases before <;> read_groups modulus (Nat.zero_lt_succ _) and (List.forall_mem_nil _)

private theorem event_push (modulus : ctx.modulus = Field.modulus) {tag : Nat} {data : List Scalar}
    (small : tag < 256) (good : ReadsAs ctx env cell data) :
    Decodes ctx env ([.native 0x10, .native 0x33, .native 1, .native 1, .native 4, .native 1,
      .native 1, .native 1, .native 1, .native tag, .native 1] ++ data) := by
  intro _
  have version := state_cell modulus (literals_read (ctx := ctx) (env := env) modulus [1, 4, 1]
    (read := cell) ⟨_, fun _ => rfl⟩)
  have kind := state_cell modulus (slot_reads (ctx := ctx) (env := env) modulus small)
  have read := push_state_reads modulus false (state_array (items := [_, _, _]) modulus (by simp) (by simp)
    (List.forall_mem_cons.mpr ⟨version, List.forall_mem_cons.mpr ⟨kind, List.forall_mem_cons.mpr
      ⟨state_cell modulus good, List.forall_mem_nil _⟩⟩⟩))
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at read
  exact read

private theorem event_decode (modulus : ctx.modulus = Field.modulus) (kind : EventKind)
    (payload : Expr (.bytes kind.payloadSize)) : AllDecode ctx env (.emitEvent kind payload) := by
  have empty := fun (value : Expr (.bytes 0)) =>
    empty_reads (ctx := ctx) (env := env) modulus "_noctium_empty_event" value
  have filled := fun (length : Nat) (small : length < 2 ^ 32) (value : Expr (.bytes length)) =>
    aligned_reads (ctx := ctx) (env := env) modulus (.bytes length value) small
  cases kind <;> refine List.forall_mem_cons.mpr ⟨event_push modulus (by decide) ?_,
    List.forall_mem_cons.mpr ⟨one modulus ⟨_, fun _ => rfl⟩, List.forall_mem_nil _⟩⟩
  all_goals first | exact empty payload | exact filled _ (by decide) payload

private abbrev noKeys : FittingKeys [] := List.forall_mem_nil _

theorem operation_decodes (modulus : ctx.modulus = Field.modulus) (op : Op) (placed : Placed op) :
    AllDecode ctx env op := by
  cases op
  case dup | newMap | member | checkpoint =>
    exact List.forall_mem_cons.mpr ⟨one modulus ⟨_, fun _ => rfl⟩, List.forall_mem_nil _⟩
  case index slot pushPath =>
    exact List.forall_mem_cons.mpr ⟨single_path modulus pushPath (slot_reads modulus placed), List.forall_mem_nil _⟩
  case mapIndex =>
    exact List.forall_mem_cons.mpr ⟨mapped modulus placed.1 placed.2, List.forall_mem_nil _⟩
  case indexRecordPath =>
    exact List.forall_mem_cons.mpr ⟨record_path modulus placed.1 placed.2.1 placed.2.2, List.forall_mem_nil _⟩
  case indexPath slot pushPath keys =>
    exact List.forall_mem_cons.mpr ⟨path modulus pushPath placed.1 placed.2, List.forall_mem_nil _⟩
  case push value storage =>
    exact List.forall_mem_cons.mpr
      ⟨fun _ => push_reads modulus storage (aligned_reads modulus value placed), List.forall_mem_nil _⟩
  case popeq => exact List.forall_mem_cons.mpr ⟨popped modulus placed, List.forall_mem_nil _⟩
  case pushFields schema values storage =>
    exact List.forall_mem_cons.mpr ⟨pushed_record modulus storage placed, List.forall_mem_nil _⟩
  case popeqFields => exact List.forall_mem_cons.mpr ⟨popped_record modulus placed, List.forall_mem_nil _⟩
  case insert levels => exact List.forall_mem_cons.mpr ⟨inserted modulus levels, List.forall_mem_nil _⟩
  case addImmediate amount => exact List.forall_mem_cons.mpr ⟨(immediate modulus amount).1, List.forall_mem_nil _⟩
  case subImmediate amount => exact List.forall_mem_cons.mpr ⟨(immediate modulus amount).2, List.forall_mem_nil _⟩
  case listLength _ _ value => exact (sizes_decode modulus placed.1 placed.2 value "").1
  case mapSize _ _ value => exact (sizes_decode modulus placed.1 placed.2 value "").2.1
  case mapIsEmpty _ _ destination =>
    exact (sizes_decode modulus placed.1 placed.2 (.ref "") destination).2.2
  case numberedInsert _ _ _ advance => exact numbered_decode modulus placed.1 placed.2.1 placed.2.2 advance
  case counterBound _ _ bound threshold =>
    exact (counters_decode modulus placed.1 placed.2 bound threshold "").1
  case counterLessThan _ _ threshold destination =>
    exact (counters_decode modulus placed.1 placed.2 .raiseTo threshold destination).2
  case merkleTreeIsFull _ depth destination =>
    exact (tree_queries_decode modulus placed.1 noKeys depth false (.native 0) destination).1
  case merkleTreeCheckRoot _ depth expected destination =>
    exact (tree_queries_decode modulus placed noKeys depth false expected destination).2
  case historicMerkleTreeCheckRoot _ depth expected destination =>
    exact (tree_queries_decode modulus placed noKeys depth true expected destination).2
  case merkleTreeIsFullAt _ depth _ destination =>
    exact (tree_queries_decode modulus placed.1 placed.2.2 depth false (.native 0) destination).1
  case merkleTreeCheckRootAt _ depth historic _ expected destination =>
    exact (tree_queries_decode modulus placed.1 placed.2 depth historic expected destination).2
  case merkleTreeInsertHash _ depth hash =>
    exact tree_inserts_decode modulus placed noKeys depth false hash
  case historicMerkleTreeInsertHash _ depth hash =>
    exact tree_inserts_decode modulus placed noKeys depth true hash
  case merkleTreeInsertHashAt _ depth historic _ hash =>
    exact tree_inserts_decode modulus placed.1 placed.2 depth historic hash
  case merkleTreeInsertHashIndex _ depth hash index =>
    exact tree_indexed_inserts_decode modulus placed noKeys depth false hash index
  case historicMerkleTreeInsertHashIndex _ depth hash index =>
    exact tree_indexed_inserts_decode modulus placed noKeys depth true hash index
  case merkleTreeInsertHashIndexAt _ depth historic _ hash index =>
    exact tree_indexed_inserts_decode modulus placed.1 placed.2 depth historic hash index
  case merkleTreeReset => exact (tree_resets_decode modulus placed.1 placed.2 noKeys false false).1
  case historicMerkleTreeReset => exact (tree_resets_decode modulus placed.1 placed.2 noKeys false false).2.1
  case merkleTreeResetAt _ _ historic _ emptyHistory =>
    exact (tree_resets_decode modulus placed.1 placed.2.1 placed.2.2 historic emptyHistory).2.2
  case merkleTreeResetHistory _ depth => exact history_reset_decode modulus placed noKeys depth
  case merkleTreeResetHistoryAt _ depth _ => exact history_reset_decode modulus placed.1 placed.2 depth
  case listHead _ _ schema _ =>
    exact (record_lists_decode modulus placed.1 placed.2.1 placed.2.2 schema).1
  case listPushFront _ _ schema _ =>
    exact (record_lists_decode modulus placed.1 placed.2.1 placed.2.2 schema).2.1
  case mapRemoveRecord _ schema _ _ =>
    exact (record_lists_decode modulus placed.1 placed.2.1 placed.2.2 schema).2.2
  case listPopFront => exact (lists_decode modulus placed.1 placed.2).1
  case listReset => exact (lists_decode modulus placed.1 placed.2).2.1
  case mapRemove => exact (lists_decode modulus placed.1 placed.2).2.2
  case claimContractCall address entryPointHash commitment =>
    exact (claims_decode modulus address entryPointHash address commitment .receive).1
  case claimShielded kind digest => exact (claims_decode modulus digest digest digest (.native 0) kind).2
  case shielded action nonce color amount address =>
    exact (claims_decode modulus address address
      (Wire.shieldedActionDigest action nonce color amount address) (.native 0) action.kind).2
  case mintShielded domain amount => exact (mints_decode modulus domain amount).1
  case mintUnshielded domain amount => exact (mints_decode modulus domain amount).2
  case incUnshieldedInputs color amount isUnshielded =>
    exact (unshielded_decode modulus color color amount isUnshielded isUnshielded).1
  case incUnshieldedOutputs color amount isUnshielded =>
    exact (unshielded_decode modulus color color amount isUnshielded isUnshielded).2.1
  case claimUnshieldedCoinSpend color amount isUnshielded isContract recipient =>
    exact (unshielded_decode modulus color recipient amount isUnshielded isContract).2.2
  case requireContractCaller address =>
    exact (callers_decode modulus address ⟨"", "", "", ""⟩ "").1
  case readCaller names => exact (callers_decode modulus (.ref "") names "").2.1
  case readContractAddress destination =>
    exact (callers_decode modulus (.ref "") ⟨"", "", "", ""⟩ destination).2.2
  case readTokenBalance destination color isUnshielded query =>
    exact balances_decode modulus destination color isUnshielded query
  case blockTimeCompare destination before deadline => exact time_decode modulus destination before deadline
  case emitEvent kind payload => exact event_decode modulus kind payload

end Noctium.Verification.LedgerInstructionOperations
