import Noctium.Verification.LedgerInstructionPlacement

namespace Noctium.Verification.LedgerInstructionEffects

open EvaluatedBounds LedgerInstructionCells LedgerInstructionLayouts LedgerInstructionOperations
  LedgerInstructionPlacement
open Backend Backend.Impact

def Yields (good : α → Prop) (step : Except ε α) : Prop := ∀ value, step = .ok value → good value

theorem yields_bind {before : α → Prop} {after : β → Prop} {first : Except ε α}
    {next : α → Except ε β} (one : Yields before first) (two : ∀ value, before value → Yields after (next value)) :
    Yields after (first >>= next) := by
  intro result same
  obtain ⟨value, found, same⟩ := bind_ok.mp same
  exact two value (one value found) result same

theorem yields_pure {good : α → Prop} {value : α} (holds : good value) :
    Yields good (pure value : Except ε α) := fun _ same => Except.ok.inj same ▸ holds

theorem yields_throw {good : α → Prop} {message : ε} : Yields good (throw message : Except ε α) :=
  fun _ same => nomatch same

theorem yields_guard {good : α → Prop} {p : Prop} [Decidable p] {message : ε}
    {stopped : β → Except ε α} {next : Except ε α} (rest : Yields good next) :
    Yields good (if p then (throw message : Except ε β) >>= stopped else next) :=
  fun value same => rest value (guard_ok same)

theorem yields_any {step : Except ε α} : Yields (fun _ => True) step := fun _ _ => trivial

theorem uint_narrow {maximum : Nat} (value : Expr (.uint maximum)) :
    Narrow (storedAligned (.uint maximum) (.cast .native value)) :=
  ⟨fun _ _ _ modulus => uint_word modulus, nofun⟩

theorem bit_narrow (value : Expr .bool) :
    Narrow (storedAligned .bool (.select value (.native 1) (.native 0))) :=
  ⟨fun _ _ _ modulus evaluated =>
    ⟨by decide, by decide, Nat.lt_of_le_of_lt (bit_word modulus evaluated) (by decide)⟩, nofun⟩

theorem flag_narrow (value : Expr .bool) : Narrow (storedAligned .bool (.cast .native value)) := by
  refine ⟨?_, nofun⟩
  intro ctx env word modulus evaluated
  refine ⟨by decide, by decide, ?_⟩
  rw [Expr.eval] at evaluated
  obtain ⟨_, _, evaluated⟩ := bind_ok.mp evaluated
  obtain ⟨_, same, evaluated⟩ := bind_ok.mp evaluated
  cases Except.ok.inj same
  obtain ⟨_, rfl⟩ := number_fits evaluated
  split <;> decide

theorem aligned_narrow (ty : Ty) (value : Expr ty) : Yields Narrow (nativeAligned ty value) := by
  unfold nativeAligned
  split
  all_goals first
    | exact yields_pure trivial
    | exact yields_pure (uint_narrow _)
    | exact yields_pure (bit_narrow _)

theorem keys_narrow (keys : List PathKey) :
    Yields (fun aligned => ∀ key ∈ aligned, Narrow key) (nativePathKeys keys) := by
  unfold nativePathKeys
  induction keys with
  | nil => exact yields_pure (List.forall_mem_nil _)
  | cons key keys ih =>
    obtain ⟨ty, value⟩ := key
    rw [List.mapM_cons]
    exact yields_bind (aligned_narrow ty value) fun first one =>
      yields_bind ih fun rest more => yields_pure (List.forall_mem_cons.mpr ⟨one, more⟩)

theorem slot_below (state : List StateDecl) (name : String) (message : String) :
    Yields (· < state.length) (match state.findIdx? (·.name == name) with
      | some index => pure index
      | none => throw message : Except String Nat) := by
  split
  · next found => exact yields_pure (List.findIdx?_eq_some_iff_findIdx_eq.mp found).1
  · exact yields_throw

theorem free {limit : Nat} {op : Op} (noSlot : slots op = []) (noHeight : heights op = [])
    (narrow : ∀ value ∈ cells op, Narrow value) : Positioned limit op :=
  ⟨noSlot ▸ List.forall_mem_nil _, noHeight ▸ List.forall_mem_nil _, narrow⟩

theorem placed {limit slot : Nat} {op : Op} {keys : List Aligned} (oneSlot : slots op = [slot])
    (noHeight : heights op = []) (some : cells op = keys) (below : slot < limit)
    (narrow : ∀ value ∈ keys, Narrow value) : Positioned limit op :=
  ⟨oneSlot ▸ List.forall_mem_singleton.mpr below, noHeight ▸ List.forall_mem_nil _, some ▸ narrow⟩

theorem rooted {limit slot height : Nat} {op : Op} {keys : List Aligned} (oneSlot : slots op = [slot])
    (oneHeight : heights op = [height]) (some : cells op = keys) (below : slot < limit)
    (tall : TreeHeight height) (narrow : ∀ value ∈ keys, Narrow value) : Positioned limit op :=
  ⟨oneSlot ▸ List.forall_mem_singleton.mpr below, oneHeight ▸ List.forall_mem_singleton.mpr tall,
    some ▸ narrow⟩

theorem write_positioned (limit : Nat) (ty : Ty) (value : Expr ty) :
    Yields (Positioned limit) (storageWriteValue ty value) := by
  cases ty
  case bytes =>
    unfold storageWriteValue
    split <;> first
      | exact yields_pure (free rfl rfl (List.forall_mem_singleton.mpr trivial))
      | contradiction
      | exact fun _ same => nomatch same
  all_goals first
    | exact yields_pure (free rfl rfl (List.forall_mem_nil _))
    | exact yields_pure (free rfl rfl (List.forall_mem_singleton.mpr trivial))
    | exact yields_pure (free rfl rfl (List.forall_mem_singleton.mpr (uint_narrow _)))
    | exact yields_pure (free rfl rfl (List.forall_mem_singleton.mpr (bit_narrow _)))

theorem read_positioned (limit : Nat) (ty : Ty) (name : String) :
    Yields (Positioned limit) (storageReadValue ty name) := by
  cases ty
  case bytes =>
    unfold storageReadValue
    split <;> first
      | exact yields_pure (free rfl rfl (List.forall_mem_singleton.mpr trivial))
      | contradiction
      | exact fun _ same => nomatch same
  all_goals first
    | exact yields_pure (free rfl rfl (List.forall_mem_nil _))
    | exact yields_pure (free rfl rfl (List.forall_mem_singleton.mpr trivial))
    | exact yields_pure (free rfl rfl (List.forall_mem_singleton.mpr (uint_narrow _)))
    | exact yields_pure (free rfl rfl (List.forall_mem_singleton.mpr (flag_narrow _)))

def Extends (limit : Nat) (before after : Plan) : Prop :=
  ∃ added, after.operations = before.operations ++ added ∧ ∀ op ∈ added, Positioned limit op

private theorem tree_config (state : List StateDecl) (name : String) :
    Yields (fun found : Nat × Nat × _root_.Bool => found.1 < state.length ∧ TreeHeight found.2.1) (do
      let slot ← (match state.findIdx? (·.name == name) with
        | some index => pure index
        | none => throw s!"unknown ledger state '{name}'" : Except String Nat)
      let some declaration := state[slot]? | throw s!"unknown MerkleTree state '{name}'"
      let some depth := declaration.kind.merkleTreeDepth?
        | throw s!"unknown MerkleTree state '{name}'"
      unless 2 ≤ depth && depth ≤ 32 do
        throw "MerkleTree depth must be between 2 and 32"
      pure (slot, depth, declaration.kind.isHistoricMerkleTree)) := by
  refine yields_bind (slot_below _ _ _) fun slot below => ?_
  split
  · split
    · split
      · next bounds => exact yields_pure ⟨below, by simpa using bounds⟩
      · exact yields_throw
    · exact yields_throw
  · exact yields_throw

private theorem height_config (schema : LedgerValueType) (keys : List PathKey) :
    Yields (fun found : Nat × _root_.Bool => TreeHeight found.1) (schema.merkleTreePathConfig keys) := by
  unfold LedgerValueType.merkleTreePathConfig
  intro found same
  replace same := guard_ok same
  replace same := guard_ok same
  obtain ⟨selected, _, same⟩ := bind_ok.mp same
  split at same
  · dsimp only at same
    split at same
    · next bounds => cases Except.ok.inj same; simpa using bounds
    · cases same
  · cases same

private theorem path_config (state : List StateDecl) (name : String) (keys : List PathKey) :
    Yields (fun found : Nat × Nat × _root_.Bool × List Aligned => found.1 < state.length ∧
        TreeHeight found.2.1 ∧ ∀ key ∈ found.2.2.2, Narrow key) (do
      let slot ← (match state.findIdx? (·.name == name) with
        | some index => pure index
        | none => throw s!"unknown ledger state '{name}'" : Except String Nat)
      let some declaration := state[slot]?
        | throw s!"unknown MerkleTree state '{name}'"
      let .tree schema := declaration.kind
        | throw s!"state '{name}' is not a recursive tree"
      let (depth, historic) ← schema.merkleTreePathConfig keys
      pure (slot, depth, historic, ← nativePathKeys keys)) := by
  refine yields_bind (slot_below _ _ _) fun slot below => ?_
  split
  · split
    · exact yields_bind (height_config _ _) fun _ tall =>
        yields_bind (keys_narrow _) fun _ narrow => yields_pure ⟨below, tall, narrow⟩
    · exact yields_throw
  · exact yields_throw

theorem slot_narrow {limit slot : Nat} (below : slot < limit) (small : limit ≤ 256) :
    Narrow (slotKey slot) := slot_literal (Nat.lt_of_lt_of_le below small)

private theorem split_narrow (keys : List Aligned) (narrow : ∀ key ∈ keys, Narrow key) :
    Yields (fun found : List Aligned × Aligned => (∀ key ∈ found.1, Narrow key) ∧ Narrow found.2) (do
      if keys.isEmpty then throw "nested map path must contain at least one key"
      let some finalKey := keys.getLast? | throw "nested map path must contain at least one key"
      pure (keys.take (keys.length - 1), finalKey) : Except String (List Aligned × Aligned)) := by
  intro found same
  replace same := guard_ok same
  split at same
  · next last =>
    cases Except.ok.inj same
    exact ⟨fun key inside => narrow key (List.mem_of_mem_take inside),
      narrow _ (List.mem_of_getLast? last)⟩
  · cases same

theorem key_positioned {limit : Nat} {key : Aligned} (narrow : Narrow key) : Positioned limit (pushKey key) := by
  cases key <;> first
    | exact free rfl rfl (List.forall_mem_nil _)
    | exact free rfl rfl (List.forall_mem_singleton.mpr narrow)

private theorem unchanged {limit : Nat} {plan : Plan} {guards : List (Expr .bool)} :
    Extends limit plan {plan with guards} := ⟨[], (List.append_nil _).symm, List.forall_mem_nil _⟩

macro "settle" : tactic => `(tactic| repeat' first
  | exact List.forall_mem_nil _
  | assumption
  | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  | refine List.forall_mem_append.mpr ⟨?_, ?_⟩
  | exact key_positioned (by assumption)
  | exact free rfl rfl (List.forall_mem_nil _)
  | exact free rfl rfl (List.forall_mem_singleton.mpr trivial)
  | exact free rfl rfl (List.forall_mem_singleton.mpr (by assumption))
  | exact free rfl rfl (List.forall_mem_singleton.mpr (slot_narrow (by assumption) (by assumption)))
  | exact placed rfl rfl rfl (by assumption) (by assumption)
  | exact placed rfl rfl rfl (by assumption) (List.forall_mem_nil _)
  | exact placed rfl rfl rfl (by assumption) (List.forall_mem_singleton.mpr (by assumption))
  | exact rooted rfl rfl rfl (by assumption) (by assumption) (List.forall_mem_nil _)
  | exact rooted rfl rfl rfl (by assumption) (by assumption) (by assumption)
  | exact rooted rfl rfl rfl (by assumption) (by simp_all [TreeHeight]) (by assumption)
  | split)

macro "follow" limit:term : tactic => `(tactic| repeat' first
  | exact yields_throw
  | (refine yields_bind (tree_config _ _) fun ⟨_, _, _⟩ ⟨_, _⟩ => ?_)
  | (refine yields_bind (path_config _ _ _) fun ⟨_, _, _, _⟩ ⟨_, _, _⟩ => ?_)
  | (refine yields_bind (split_narrow _ (by assumption)) fun ⟨_, _⟩ ⟨_, _⟩ => ?_)
  | (refine yields_bind (slot_below _ _ _) fun _ _ => ?_)
  | (refine yields_bind (keys_narrow _) fun _ _ => ?_)
  | (refine yields_bind (aligned_narrow _ _) fun _ _ => ?_)
  | (refine yields_bind (write_positioned $limit _ _) fun _ _ => ?_)
  | (refine yields_bind (read_positioned $limit _ _) fun _ _ => ?_)
  | (cases ‹(_, _) = (_, _)›)
  | (refine yields_pure (⟨_, rfl, ?_⟩ : Extends _ _ _))
  | exact yields_pure unchanged
  | (refine yields_guard ?_)
  | dsimp only
  | (refine yields_bind (before := Positioned $limit) ?_ fun _ _ => ?_)
  | (refine yields_bind (before := fun ops : List Op => ∀ op ∈ ops, Positioned $limit op) ?_ fun _ _ => ?_)
  | (refine yields_bind (before := fun found : Nat × Lean.Json => found.1 < $limit) ?_ fun ⟨_, _⟩ _ => ?_)
  | (refine yields_bind (before := fun found : Nat × Lean.Json × Ty => found.1 < $limit) ?_ fun ⟨_, _, _⟩ _ => ?_)
  | (refine yields_bind (before := fun found : Nat × Lean.Json × Lean.Json × Types.CompositeType =>
      found.1 < $limit) ?_ fun ⟨_, _, _, _⟩ _ => ?_)
  | (refine yields_bind yields_any fun _ _ => ?_)
  | (refine yields_pure ?_)
  | split)

private inductive Family where
  | cells
  | maps
  | records
  | composites
  | lists
  | trees
  | others

private def family : Effect → Family
  | .readCell .. | .writeCell .. | .requireAbsent .. | .counterRead .. | .counterLessThan ..
  | .counterBound .. | .counterAdjust .. => .cells
  | .readMap .. | .readMember .. | .writeMap .. | .readPath .. | .memberPath .. | .mapIsEmpty ..
  | .mapSize .. | .numberedInsert .. | .counterReset .. | .insertPath .. | .writePath ..
  | .emptyMapPath .. | .setInsert .. | .removePath .. => .maps
  | .readRecordMap .. | .memberRecordMap .. | .writeRecordMap .. | .removeRecordMap ..
  | .setInsertRecord .. => .records
  | .readRecordMapComposite .. | .writeRecordMapComposite .. | .readCompositePath ..
  | .writeCompositePath .. => .composites
  | .merkleTreeIsFull .. | .merkleTreeCheckRoot .. | .merkleTreeInsertHash ..
  | .merkleTreeInsertHashIndex .. | .merkleTreeReset .. | .merkleTreeResetHistory ..
  | .merkleTreeIsFullAt .. | .merkleTreeCheckRootAt .. | .merkleTreeInsertHashAt ..
  | .merkleTreeInsertHashIndexAt .. | .merkleTreeResetAt .. | .merkleTreeResetHistoryAt .. => .trees
  | .readContractAddress .. | .require .. | .claimContractCall .. | .claimShielded ..
  | .mintShielded .. | .mintUnshielded .. | .incUnshieldedInputs .. | .incUnshieldedOutputs ..
  | .claimUnshieldedCoinSpend .. | .requireContractCaller .. | .checkpoint .. | .readCaller ..
  | .readTokenBalance .. | .blockTimeCompare .. | .emitEvent .. | .shielded .. => .others
  | .memberRecordSet .. | .listLength .. | .listHead .. | .listPushFront .. | .listPopFront ..
  | .listReset .. | .removeRecordSet .. => .lists

private theorem cells_extend (state : List StateDecl) (effect : Effect) (plan : Plan)
    (small : state.length ≤ 256) (kind : family effect = .cells) :
    Yields (Extends state.length plan) (appendEffect state effect plan) := by
  cases effect <;> first
    | (cases kind; done)
    | (follow state.length <;> settle)

private theorem maps_extend (state : List StateDecl) (effect : Effect) (plan : Plan)
    (small : state.length ≤ 256) (kind : family effect = .maps) :
    Yields (Extends state.length plan) (appendEffect state effect plan) := by
  cases effect <;> first
    | (cases kind; done)
    | (follow state.length <;> settle)

private theorem records_extend (state : List StateDecl) (effect : Effect) (plan : Plan)
    (kind : family effect = .records) :
    Yields (Extends state.length plan) (appendEffect state effect plan) := by
  cases effect <;> first
    | (cases kind; done)
    | (follow state.length <;> settle)

private theorem composites_extend (state : List StateDecl) (effect : Effect) (plan : Plan)
    (small : state.length ≤ 256) (kind : family effect = .composites) :
    Yields (Extends state.length plan) (appendEffect state effect plan) := by
  cases effect <;> first
    | (cases kind; done)
    | (follow state.length <;> settle)

private theorem lists_extend (state : List StateDecl) (effect : Effect) (plan : Plan)
    (kind : family effect = .lists) :
    Yields (Extends state.length plan) (appendEffect state effect plan) := by
  cases effect <;> first
    | (cases kind; done)
    | (follow state.length <;> settle)

private theorem trees_extend (state : List StateDecl) (effect : Effect) (plan : Plan)
    (kind : family effect = .trees) :
    Yields (Extends state.length plan) (appendEffect state effect plan) := by
  cases effect <;> first
    | (cases kind; done)
    | (follow state.length <;> settle)

private theorem others_extend (state : List StateDecl) (effect : Effect) (plan : Plan)
    (kind : family effect = .others) :
    Yields (Extends state.length plan) (appendEffect state effect plan) := by
  cases effect <;> first
    | (cases kind; done)
    | (follow state.length <;> settle)

theorem effect_extends (state : List StateDecl) (effect : Effect) (plan : Plan)
    (small : state.length ≤ 256) :
    Yields (Extends state.length plan) (appendEffect state effect plan) := by
  cases kind : family effect
  case cells => exact cells_extend state effect plan small kind
  case maps => exact maps_extend state effect plan small kind
  case records => exact records_extend state effect plan kind
  case composites => exact composites_extend state effect plan small kind
  case lists => exact lists_extend state effect plan kind
  case trees => exact trees_extend state effect plan kind
  case others => exact others_extend state effect plan kind

end Noctium.Verification.LedgerInstructionEffects
