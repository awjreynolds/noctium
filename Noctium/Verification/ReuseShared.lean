import Noctium.Verification.ReusePairs

/-! Reuses that stand for more than one row. The side without reuse emits every
row of the group again, one at a time. -/
namespace Noctium.Verification.ReuseTwin

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseReroute ReuseBounds ReuseHelpers

open Noctium.Zkir (Atom Digest Gate Lane WrittenRow)
open Noctium.Backend.Zkir.Internal (rejectLowering lowerPointCoordinates lowerPointFromCoordinates
  lowerPointFromCoordinatesFresh lowerTypedBoolConstant lowerNativeToBool lowerBoolGate)

variable {layout : String → Json} {pairs : Pairs} {one two : LowerState} {a b a' b' : String}

/-- Allocator names paired with the next unused ones. -/
def renewed (olds : List Nat) (next : Nat) : Pairs := olds.zip (List.range' next olds.length)

theorem renewed_first (olds : List Nat) (next : Nat) : (renewed olds next).map Prod.fst = olds :=
  List.map_fst_zip (by simp)

theorem renewed_second (olds : List Nat) (next : Nat) :
    (renewed olds next).map Prod.snd = List.range' next olds.length :=
  List.map_snd_zip (by simp)

/-- The names a row gets when it is emitted again. -/
def renames (olds : List Nat) (next : Nat) : List String :=
  (List.range' next olds.length).map freshName

/-- The side without reuse emits a row the other side already has. -/
theorem Matched.again (matched : Matched layout pairs one two) {body other : Body}
    (op : body.op = other.op) (plural : body.plural = other.plural)
    (fixed : Each (FieldLinked pairs) body.fixed other.fixed) (plain : body.Plain)
    (ordinary : other.Plain) {olds : List Nat} (below : ∀ old ∈ olds, old < one.next)
    (here : Rejected one ∨ body.row (olds.map freshName) ∈ one.instructions.toList)
    (named : body.plural = true ∨ olds.length = 1)
    {emitted : Emitted} (written : emitted.write = other.row (renames olds two.next))
    (expressions : List (Zkir.ExpressionKey × String))
    (points : List (String × (String × String))) :
    Matched layout (renewed olds two.next ++ pairs) one {two with
      next := two.next + olds.length
      rows := two.rows.push emitted
      expressions := expressions, pointCoordinates := points} := by
  have spelled : ∀ (body : Body), (body.plural = true ∨ olds.length = 1) → ∀ names : List String,
      names.length = olds.length → body.names names = names := by
    intro body named names length
    unfold Body.names
    rcases named with many | single
    · rw [ite_eq_left many]
    · split
      · rfl
      · rw [single] at length
        obtain ⟨name, rfl⟩ := List.length_eq_one_iff.mp length
        rfl
  have outs : outputs (other.row (renames olds two.next)) =
      (renewed olds two.next).map fun pair => freshName pair.2 := by
    rw [ordinary.outputs, spelled other (plural ▸ named) _ (by simp [renames]), renames,
      ← renewed_second, List.map_map]
    rfl
  have paired : Each (Linked (renewed olds two.next ++ pairs)) (olds.map freshName)
      (renames olds two.next) := by
    rw [renames, ← renewed_second, List.map_map]
    conv => arg 2; rw [← renewed_first olds two.next, List.map_map]
    exact .of_map fun pair member => .fresh (List.mem_append_left _ member)
  have mirror : Mirror (renewed olds two.next ++ pairs) (body.row (olds.map freshName))
      (other.row (renames olds two.next)) := by
    unfold Body.row
    rw [op]
    refine .row (.append (fixed.mono fun _ _ link => link.mono (List.subset_append_right _ _)) ?_)
    rw [plural]
    split
    · exact .cons (.list paired) .nil
    · exact .cons (.text (each_headD paired)) .nil
  have placed : ∀ pair ∈ renewed olds two.next, pair.1 < one.next ∧ two.next ≤ pair.2 ∧
      pair.2 < two.next + olds.length := fun pair member => by
    have parts := List.of_mem_zip (a := pair.1) (b := pair.2) member
    have range := List.mem_range'_1.mp parts.2
    exact ⟨below _ parts.1, range⟩
  rw [← written] at outs mirror
  refine matched.copied (fun pair member => (placed pair member).1)
    (fun pair member => (placed pair member).2) (Nat.le_add_right ..)
    (by rw [renewed_second]; exact List.nodup_range')
    (below_pair matched (Nat.le_add_right ..) (fun pair member => ?_) mirror.names.2)
    (by rw [written]; exact ordinary.unobserved _) outs
    (here.imp id fun here evaluate _ left right accepted fits => ?_) _ _
  · exact (List.mem_append.mp member).elim (fun new => .inr (placed pair new).2.2) .inl
  · have computes := rows_compute op plural fixed fits (olds.map freshName)
      (renames olds two.next)
    rw [written, ← computes.1, ← computes.2, (accepted _ here).resolve_left
      (by simp [(plain.unobserved _).1]), plain.outputs, spelled body named _ (by simp)]
    conv => lhs; rw [← renewed_first olds two.next, List.map_map, List.map_map]
    rfl

/-- The side without reuse repeats a check the other side already makes. -/
theorem Matched.checked (matched : Matched layout pairs one two) {op : String}
    {fields others : List (String × Json)} (linked : Each (FieldLinked pairs) fields others)
    (here : Rejected one ∨ instruction op fields ∈ one.instructions.toList)
    (plain : Plainly (instruction op fields) [])
    (ordinary : Plainly (instruction op others) []) {emitted : Emitted}
    (written : emitted.write = instruction op others) :
    Matched layout pairs one {two with rows := two.rows.push emitted} := by
  have mirror := Mirror.row (op := op) linked
  rw [← written] at mirror ordinary
  refine matched.copied (made := []) (by simp) (by simp) (Nat.le_refl _) .nil
    (below_pair matched (Nat.le_refl _) (fun _ member => .inl member) mirror.names.2) ordinary.2
    ordinary.1 (here.imp id fun here evaluate _ left right accepted fits => ?_) _ _
  rw [← mirror.parameters, ← mirror.operands _ _ fits,
    (accepted _ here).resolve_left (by simp [plain.2.1]), plain.1]
  rfl

/-- Every single-row step leaves a compound key alone, so its record needs no row. -/
theorem Matched.recorded (matched : Matched layout pairs one two) {key : Zkir.ExpressionKey}
    (many : compound key = true) (out : String)
    (expressions : List (Zkir.ExpressionKey × String)) :
    Matched layout pairs {one with expressions := (key, out) :: one.expressions}
      {two with expressions := expressions} := by
  have grows : Grows one {one with expressions := (key, out) :: one.expressions} :=
    ⟨Nat.le_refl _, ⟨[], (List.append_nil _).symm⟩, fun _ member => List.mem_cons_of_mem _ member⟩
  refine matched.move (List.Subset.refl _) grows matched.left matched.right matched.single
    matched.names ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun found name member => ?_) (.inr id)
  rcases List.mem_cons.mp member with same | old
  · cases same
    exact .inr (.inr fun simple => absurd simple (by simp [many]))
  · exact .inl old

/-- Return a cached name, or run `miss`. The side without reuse always runs its own
copy of `miss`. -/
theorem Twin.reused {context : Pairs → LowerState → Prop} {key : Zkir.ExpressionKey}
    {inputs : List String} {operation miss apart : StateM LowerState String}
    (keeps : Keeps True layout inputs operation)
    (known : ∀ pairs state, context pairs state →
      ∀ text ∈ inputs, ∃ other, Linked pairs text other)
    (shape : operation = (do
      match (← get).expressions.lookup key with
      | some out => Pure.pure out
      | none => miss))
    (hit : ∀ one two pairs out, Traced layout one → Matched layout pairs one two →
      context pairs one → Allocated one.next out →
        (Rejected one ∨ Justified layout one key out) →
      ∃ more, pairs ⊆ more ∧
        Matched layout more one (apart.run two).2 ∧ Linked more out (apart.run two).1)
    (missed : ∀ one two pairs, Traced layout one → Matched layout pairs one two →
      (∀ more later, pairs ⊆ more → Grows one later → context more later) →
      ∃ more, pairs ⊆ more ∧ Matched layout more (miss.run one).2 (apart.run two).2 ∧
        Linked more (miss.run one).1 (apart.run two).1) :
    Twin layout Anywhere context operation apart := by
  intro one two pairs _ traced matched holds
  have here := holds pairs one (List.Subset.refl _) (.refl _)
  obtain ⟨after, grows⟩ := advance keeps traced matched (.inr trivial) (known _ _ here)
  suffices paired : ∃ more, pairs ⊆ more ∧
      Matched layout more (operation.run one).2 (apart.run two).2 ∧
        Linked more (operation.run one).1 (apart.run two).1 from
    have ⟨more, subset, held, link⟩ := paired
    ⟨more, subset, after, grows, held, link⟩
  clear after grows
  subst shape
  cases found : one.expressions.lookup key with
  | some out =>
    have member := ScalarValidationMeaning.lookup_member found
    simp only [StateT.run_bind, StateT.run_get, pure_bind, found]
    exact hit one two pairs out traced matched here (traced.results _ _ member)
      (traced.cache.imp id fun cached => cached _ _ member)
  | none =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind, found]
    exact missed one two pairs traced matched holds

theorem below_index {next index : Nat} (below : Below next (freshName index)) : index < next :=
  Nat.lt_of_not_le fun outside => below index outside rfl

/-- A name some row of a traced state mentions was allocated. -/
theorem named_index (traced : Traced layout one) {raw : Json} {name : String} (named : Named name)
    (here : raw ∈ one.instructions.toList) (shown : name ∈ mentions raw) :
    ∃ index < one.next, name = freshName index := by
  obtain ⟨index, rfl⟩ := named
  exact ⟨index, below_index (traced.rows raw here _ shown), rfl⟩

/-- The row that loads a Boolean constant. -/
def boolBody (value : _root_.Bool) : Body := ⟨"load_constant", [("type", toJson ("Bool" : String)),
  ("encoding", toJson [if value then "0x01" else "0x00"])], false⟩

theorem boolBody_row (layout : String → Json) (value : _root_.Bool) (out : String) :
    keyRow layout ("load_constant:Bool", [if value then "0x01" else "0x00"], none) [out] =
      (boolBody value).row [out] := constant_row layout out _ "Bool"

theorem boolBody_plain (value : _root_.Bool) : (boolBody value).Plain :=
  ⟨by simp [boolBody], by simp [boolBody]⟩

theorem boolBody_linked (value : _root_.Bool) :
    Each (FieldLinked pairs) (boolBody value).fixed (boolBody value).fixed :=
  .cons (.constant _ _) (.cons (.constant _ _) .nil)

theorem freeBool_run (value : _root_.Bool) (state : LowerState) :
    (ReuseFree.lowerTypedBoolConstant value).run state = (freshName state.next, {state with
      next := state.next + 1
      rows := state.rows.push (.row (.constant "Bool" [if value then "0x01" else "0x00"] (freshName state.next)))
      expressions := [(("load_constant:Bool", [if value then "0x01" else "0x00"], none),
        freshName state.next)]}) := rfl

/-- The row that turns a native bit into a Boolean constant. -/
def selectBody (bit yes no : String) : Body :=
  ⟨"cond_select", [("bit", toJson bit), ("a", toJson yes), ("b", toJson no)], false⟩

theorem selectBody_plain (bit yes no : String) : (selectBody bit yes no).Plain :=
  ⟨by simp [selectBody], by simp [selectBody]⟩

private theorem native_not_point : ("native_to_bool" : String) ≠ "from_coordinates_jubjub" := by
  decide

private theorem native_parts (traced : Traced layout one) {value out : String}
    (allocated : Allocated one.next out)
    (justified : Rejected one ∨ Justified layout one ("native_to_bool", [value], none) out) :
    ∃ yes < one.next, ∃ no < one.next, ∃ last < one.next, out = freshName last ∧
      (Rejected one ∨ ((boolBody true).row [freshName yes] ∈ one.instructions.toList ∧
        (boolBody false).row [freshName no] ∈ one.instructions.toList ∧
        (selectBody value (freshName yes) (freshName no)).row [freshName last] ∈
          one.instructions.toList)) := by
  obtain ⟨last, below, rfl⟩ := allocated
  rcases justified with rejected | justified
  · exact ⟨last, below, last, below, last, below, rfl, .inl rejected⟩
  generalize shape : (("native_to_bool", [value], none) : Zkir.ExpressionKey) = key at justified
  cases justified with
  | row simple => subst shape; exact absurd simple (by
      simp [compound, show family "native_to_bool" = "native_to_bool" from by decide])
  | nativeToBool yesNamed noNamed yesRow noRow emitted =>
    cases shape
    rw [select_row] at emitted
    obtain ⟨yes, first, rfl⟩ := named_index traced yesNamed emitted (by
      simp [mentions, instruction, field_mkObj, texts_string])
    obtain ⟨no, second, rfl⟩ := named_index traced noNamed emitted (by
      simp [mentions, instruction, field_mkObj, texts_string])
    refine ⟨yes, first, no, second, last, below, rfl, .inr ⟨?_, ?_, emitted⟩⟩
    · exact boolBody_row layout true _ ▸ yesRow
    · exact boolBody_row layout false _ ▸ noRow
  | boolGate =>
    rename_i opcode _ _ _ _ _ _ _
    have names := congrArg (fun key : Zkir.ExpressionKey => family key.1) shape
    have gate := (tagged opcode "typed_bool" (by decide)).1
    rw [show family ("native_to_bool" : String) = "native_to_bool" from by decide] at names
    exact absurd (names.trans gate) (by decide)
  | jubjubPoint => exact absurd (congrArg Prod.fst shape) native_not_point

theorem native_compound (operands : List String) (number : Option Nat) :
    compound ("native_to_bool", operands, number) = true := by
  simp [compound, show family "native_to_bool" = "native_to_bool" from by decide]

theorem freeNative_run (value : String) (before : LowerState) :
    (ReuseFree.lowerNativeToBool value).run before = (freshName (before.next + 2), {before with
      next := before.next + 3
      rows := ((before.rows.push (.row (.constant "Bool" ["0x01"] (freshName before.next)))).push
        (.row (.constant "Bool" ["0x00"] (freshName (before.next + 1))))).push
          (.row (.select value (freshName before.next) (freshName (before.next + 1))
            (freshName (before.next + 2))))
      expressions := [(("native_to_bool", [value], none), freshName (before.next + 2))]}) := rfl

theorem selectBody_linked {bit bit' yes yes' no no' : String} (one : Linked pairs bit bit')
    (two : Linked pairs yes yes') (three : Linked pairs no no') :
    Each (FieldLinked pairs) (selectBody bit yes no).fixed (selectBody bit' yes' no').fixed :=
  .cons (.text one) (.cons (.text two) (.cons (.text three) .nil))

theorem renewed_here {old next : Nat} {pairs : Pairs} :
    (old, next) ∈ renewed [old] next ++ pairs := by
  simp [renewed]

@[twin_rule] theorem twin_nativeToBool : Twin layout Anywhere (One a a')
    (lowerNativeToBool a) (ReuseFree.lowerNativeToBool a') := by
  refine Twin.reused (key := ("native_to_bool", [a], none)) (inputs := [a])
    (keeps_nativeToBool a) (fun _ _ held text member => ?_)
    (by lookup_shape lowerNativeToBool ("native_to_bool", [a], none)) ?_ ?_
  · rw [List.mem_singleton.mp member]
    exact ⟨a', held⟩
  · intro one two pairs out traced matched held allocated justified
    obtain ⟨yes, first, no, second, last, third, rfl, rows⟩ :=
      native_parts traced allocated justified
    have one_ := matched.again (body := boolBody true) (other := boolBody true) rfl rfl
      (boolBody_linked true) (boolBody_plain true) (boolBody_plain true) (olds := [yes])
      (by simpa using first) (rows.imp id And.left) (.inr rfl)
      (emitted := .row (.constant "Bool" ["0x01"] (freshName two.next))) rfl [] []
    have two_ := one_.again (body := boolBody false) (other := boolBody false) rfl rfl
      (boolBody_linked false) (boolBody_plain false) (boolBody_plain false) (olds := [no])
      (by simpa using second) (rows.imp id (·.2.1)) (.inr rfl)
      (emitted := .row (.constant "Bool" ["0x00"] (freshName (two.next + 1)))) rfl [] []
    have three_ := two_.again (body := selectBody a (freshName yes) (freshName no))
      (other := selectBody a' (freshName two.next) (freshName (two.next + 1))) rfl rfl
      (selectBody_linked
        ((held.mono (List.subset_append_right _ _)).mono (List.subset_append_right _ _))
        ((Linked.fresh (renewed_here (old := yes) (next := two.next))).mono
          (List.subset_append_right _ _))
        (.fresh (renewed_here (old := no) (next := two.next + 1))))
      (selectBody_plain ..) (selectBody_plain ..) (olds := [last]) (by simpa using third)
      (rows.imp id (·.2.2)) (.inr rfl)
      (emitted := .row (.select a' (freshName two.next) (freshName (two.next + 1))
        (freshName (two.next + 2)))) rfl
      [(("native_to_bool", [a'], none), freshName (two.next + 2))] two.pointCoordinates
    rw [freeNative_run]
    exact ⟨_, fun _ member => List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ member)), three_, .fresh renewed_here⟩
  · intro one two pairs traced matched holds
    obtain ⟨more, subset, first, grown, held, yes⟩ :=
      twin_boolConstant true one two pairs trivial traced matched fun _ _ _ _ => trivial
    obtain ⟨last, wider, second, later, final, no⟩ :=
      twin_boolConstant false _ _ more trivial first held fun _ _ _ _ => trivial
    have link := holds last _ (List.Subset.trans subset wider) (grown.trans later)
    let one_ := (lowerTypedBoolConstant false).run ((lowerTypedBoolConstant true).run one).2
    let two_ := (ReuseFree.lowerTypedBoolConstant false).run
      ((ReuseFree.lowerTypedBoolConstant true).run two).2
    let new : Pairs := (one_.2.next, two_.2.next) :: last
    have keep : last ⊆ new := List.subset_cons_self _ _
    have here : (one_.2.next, two_.2.next) ∈ new := List.mem_cons_self ..
    refine ⟨new, List.Subset.trans subset (List.Subset.trans wider keep),
      final.both (first := .row (.select a _ _ (freshName one_.2.next)))
        (second := .row (.select a' _ _ (freshName two_.2.next))) second
        (grows_push _ (Nat.le_succ _) fun _ member => List.mem_cons_of_mem _ member)
        ⟨rfl, rfl, rfl, rfl⟩ (.row (.cons (.text (link.mono keep)) (.cons (.text
          ((yes.mono wider).mono keep)) (.cons (.text (no.mono keep))
            (.cons (.text (.fresh here)) .nil))))) (fun key out member => ?_) _ _, .fresh here⟩
    rcases List.mem_cons.mp member with same | old
    · cases same
      exact .inr (.inr fun simple => absurd simple (by simp [native_compound]))
    · exact .inl old

/-- The row of a Boolean gate. -/
def gateBody (opcode left right : String) : Body :=
  ⟨opcode, [("inputs", toJson [left, right])], false⟩

/-- The row that turns the gate's Boolean back into a native value. -/
def encodeBody (value : String) : Body := ⟨"encode", [("input", toJson value)], true⟩

theorem encodeBody_plain (value : String) : (encodeBody value).Plain :=
  ⟨by simp [encodeBody], by simp [encodeBody]⟩

theorem gateBody_plain {opcode : String} (known : opcode ∈ ["and", "or", "xor"])
    (left right : String) : (gateBody opcode left right).Plain := by
  refine ⟨?_, by simp [gateBody]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl <;> simp [gateBody]

theorem gate_compound (opcode : String) (operands : List String) (number : Option Nat) :
    compound ("typed_bool:" ++ opcode, operands, number) = true := by
  have named : family ("typed_bool:" ++ opcode) = "typed_bool" :=
    (tagged opcode "typed_bool" (by decide)).1
  simp [compound, named]

private theorem gate_parts (traced : Traced layout one) {opcode left right out : String}
    (allocated : Allocated one.next out)
    (justified : Rejected one ∨
      Justified layout one ("typed_bool:" ++ opcode, [left, right], none) out) :
    ∃ middle < one.next, ∃ last < one.next, out = freshName last ∧
      (Rejected one ∨ ((gateBody opcode left right).row [freshName middle] ∈
          one.instructions.toList ∧
        (encodeBody (freshName middle)).row [freshName last] ∈ one.instructions.toList)) := by
  obtain ⟨last, below, rfl⟩ := allocated
  rcases justified with rejected | justified
  · exact ⟨last, below, last, below, rfl, .inl rejected⟩
  have gate := (tagged opcode "typed_bool" (by decide)).1
  generalize shape : (("typed_bool:" ++ opcode, [left, right], none) : Zkir.ExpressionKey) = key
    at justified
  cases justified with
  | row simple => subst shape; exact absurd simple (by simp [gate_compound])
  | nativeToBool =>
    have names := congrArg (fun key : Zkir.ExpressionKey => family key.1) shape
    exact absurd (gate.symm.trans names) (by
      show ¬"typed_bool" = family "native_to_bool"
      decide)
  | boolGate known named gate emitted =>
    have same := Prod.mk.inj shape
    have lists := Prod.mk.inj same.2
    have opcodes := String.append_right_inj _ |>.mp same.1
    cases lists.1
    cases opcodes
    obtain ⟨middle, first, rfl⟩ := named_index traced named gate (by
      simp [mentions, outputs, instruction, field_mkObj, texts_string])
    rw [encodeByte_row] at emitted
    exact ⟨middle, first, last, below, rfl, .inr ⟨gate, emitted⟩⟩
  | jubjubPoint =>
    have names := congrArg (fun key : Zkir.ExpressionKey => family key.1) shape
    exact absurd (gate.symm.trans names) (by
      show ¬"typed_bool" = family "from_coordinates_jubjub"
      decide)

theorem freeGate_run (kind : Gate) (left right : String) (before : LowerState) :
    (ReuseFree.boolGateTail kind left right).run before = (freshName (before.next + 1),
      {before with
        next := before.next + 2
        rows := (before.rows.push (.row (.gate kind [left, right] (freshName before.next)))).push
          (.row (.encode (freshName before.next) [freshName (before.next + 1)]))
        expressions := [(("typed_bool:" ++ kind.opcode, [left, right], none),
          freshName (before.next + 1))]}) := rfl

@[twin_rule] theorem twin_boolGateTail (kind : Gate) :
    Twin layout Anywhere (Two a a' b b') (boolGateTail kind a b)
      (ReuseFree.boolGateTail kind a' b') := by
  refine Twin.reused (key := ("typed_bool:" ++ kind.opcode, [a, b], none)) (inputs := [a, b])
    (keeps_boolGateTail kind a b) (fun _ _ held text member => ?_)
    (by lookup_shape boolGateTail ("typed_bool:" ++ kind.opcode, [a, b], none)) ?_ ?_
  · rcases List.mem_cons.mp member with rfl | member
    · exact ⟨a', held.1⟩
    · rw [List.mem_singleton.mp member]
      exact ⟨b', held.2⟩
  · intro one two pairs out traced matched held allocated justified
    obtain ⟨middle, first, last, second, rfl, rows⟩ := gate_parts traced allocated justified
    have one_ := matched.again (body := gateBody kind.opcode a b) (other := gateBody kind.opcode a' b')
      rfl rfl (.cons (.list (.cons held.1 (.cons held.2 .nil))) .nil) (gateBody_plain (gate_known kind) ..)
      (gateBody_plain (gate_known kind) ..) (olds := [middle]) (by simpa using first)
      (rows.imp id And.left) (.inr rfl)
      (emitted := .row (.gate kind [a', b'] (freshName two.next))) rfl [] []
    have two_ := one_.again (body := encodeBody (freshName middle))
      (other := encodeBody (freshName two.next)) rfl rfl
      (.cons (.text (.fresh (renewed_here (old := middle) (next := two.next)))) .nil)
      (encodeBody_plain _) (encodeBody_plain _) (olds := [last]) (by simpa using second)
      (rows.imp id And.right) (.inr rfl)
      (emitted := .row (.encode (freshName two.next) [freshName (two.next + 1)])) rfl
      [(("typed_bool:" ++ kind.opcode, [a', b'], none), freshName (two.next + 1))] two.pointCoordinates
    rw [freeGate_run]
    exact ⟨_, fun _ member => List.mem_append_right _ (List.mem_append_right _ member), two_,
      .fresh renewed_here⟩
  · intro one two pairs traced matched holds
    have gates : Twin layout Anywhere (Two a a' b b') (do
        let result ← fresh
        emit (.gate kind [a, b] result)
        Pure.pure result) (do
        let result ← fresh
        emit (.gate kind [a', b'] result)
        Pure.pure result) := by twin
    obtain ⟨more, subset, first, grown, held, link⟩ := gates one two pairs trivial traced matched
      holds
    refine ⟨(one.next + 1, two.next + 1) :: more, List.Subset.trans subset
      (List.subset_cons_self _ _),
      held.both (first := .row (.encode (freshName one.next) [freshName (one.next + 1)]))
        (second := .row (.encode (freshName two.next) [freshName (two.next + 1)])) first
        (grows_push _ (Nat.le_succ _) fun _ member => List.mem_cons_of_mem _ member)
        ⟨rfl, rfl, rfl, rfl⟩ (.row (.cons (.text (link.mono (List.subset_cons_self _ _)))
          (.cons (.list (.cons (.fresh (List.mem_cons_self ..)) .nil)) .nil)))
        (fun key out member => ?_) _ _, .fresh (List.mem_cons_self ..)⟩
    rcases List.mem_cons.mp member with same | old
    · cases same
      exact .inr (.inr fun simple => absurd simple (by simp [gate_compound]))
    · exact .inl old

@[twin_rule] theorem twin_boolGate (kind : Gate) :
    Twin layout Anywhere (Two a a' b b') (lowerBoolGate kind a b)
      (ReuseFree.lowerBoolGate kind a' b') := by
  have shape : lowerBoolGate kind a b = (do
      let left ← lowerNativeToBool a
      let right ← lowerNativeToBool b
      boolGateTail kind left right) := rfl
  have other : ReuseFree.lowerBoolGate kind a' b' = (do
      let left ← ReuseFree.lowerNativeToBool a'
      let right ← ReuseFree.lowerNativeToBool b'
      ReuseFree.boolGateTail kind left right) := rfl
  rw [shape, other]
  twin

theorem renewed_two (first second next : Nat) :
    renewed [first, second] next = [(first, next), (second, next + 1)] := rfl

/-- The row that opens a point. -/
def openBody (point : String) : Body := ⟨"into_coordinates", [("point", toJson point)], true⟩

theorem openBody_plain (point : String) : (openBody point).Plain :=
  ⟨by simp [openBody], by simp [openBody]⟩

/-- The opened point cache is not part of the relation. -/
theorem Matched.opened (matched : Matched layout pairs one two)
    (points others : List (String × (String × String))) :
    Matched layout pairs {one with pointCoordinates := points}
      {two with pointCoordinates := others} :=
  ⟨matched.left, matched.right, matched.single, matched.names, matched.aliases,
    matched.byteAliases, matched.sized, matched.behaves⟩

theorem freeOpen_run (point : String) (before : LowerState) :
    (ReuseFree.lowerPointCoordinates point).run before =
      ((freshName before.next, freshName (before.next + 1)), {before with
        next := before.next + 2
        rows := before.rows.push
          (.row (.intoCoordinates point (freshName before.next, freshName (before.next + 1))))
        pointCoordinates := [(point, (freshName before.next, freshName (before.next + 1)))]}) :=
  rfl

@[twin_rule] theorem twin_coordinates : Twin layout Anywhere (One a a')
    (lowerPointCoordinates a) (ReuseFree.lowerPointCoordinates a') := by
  intro one two pairs _ traced matched holds
  have held := holds pairs one (List.Subset.refl _) (.refl _)
  obtain ⟨after, grows⟩ := advance (keeps_coordinates (clean := True) a) traced matched
    (.inr trivial) fun text member => ⟨a', List.mem_singleton.mp member ▸ held⟩
  suffices paired : ∃ more, pairs ⊆ more ∧
      Matched layout more ((lowerPointCoordinates a).run one).2
        ((ReuseFree.lowerPointCoordinates a').run two).2 ∧
      alike more ((lowerPointCoordinates a).run one).1
        ((ReuseFree.lowerPointCoordinates a').run two).1 from
    have ⟨more, subset, held, link⟩ := paired
    ⟨more, subset, after, grows, held, link⟩
  clear after grows
  cases hit : one.pointCoordinates.lookup a with
  | some outputs =>
    have run : (lowerPointCoordinates a).run one = (outputs, one) := by
      simp [lowerPointCoordinates, hit]
      rfl
    have member := ScalarValidationMeaning.lookup_member hit
    obtain ⟨x, y⟩ := outputs
    have names := traced.coordinateNames a x y member
    have row := traced.coordinates a x y member
    obtain ⟨⟨first, left, rfl⟩, second, right, rfl⟩ := names
    have done := matched.again (body := openBody a) (other := openBody a') rfl rfl
      (.cons (.text held) .nil) (openBody_plain _) (openBody_plain _) (olds := [first, second])
      (by simp [left, right]) (.inr row) (.inl rfl)
      (emitted := .row (.intoCoordinates a' (freshName two.next, freshName (two.next + 1)))) rfl
      two.expressions
      [(a', (freshName two.next, freshName (two.next + 1)))]
    rw [run, freeOpen_run]
    exact ⟨_, List.subset_append_right _ _, done, .fresh (by simp [renewed_two]),
      .fresh (by simp [renewed_two])⟩
  | none =>
    have opens : Twin layout Anywhere (One a a') (do
        let x ← fresh
        let y ← fresh
        emit (.intoCoordinates a (x, y))
        Pure.pure (x, y)) (do
        let x ← fresh
        let y ← fresh
        emit (.intoCoordinates a' (x, y))
        Pure.pure (x, y)) := by twin
    obtain ⟨more, subset, _, _, held, link⟩ := opens one two pairs trivial traced matched holds
    have run : (lowerPointCoordinates a).run one =
        ((freshName one.next, freshName (one.next + 1)), {one with
          next := one.next + 2
          rows := one.rows.push
            (.row (.intoCoordinates a (freshName one.next, freshName (one.next + 1))))
          pointCoordinates := (a, (freshName one.next, freshName (one.next + 1))) ::
            one.pointCoordinates}) := by
      simp only [lowerPointCoordinates, StateT.run_bind, StateT.run_get, pure_bind, hit]
      rfl
    rw [run, freeOpen_run]
    exact ⟨more, subset, held.opened _ _, link⟩

theorem point_compound (operands : List String) (number : Option Nat) :
    compound ("from_coordinates_jubjub", operands, number) = true := by
  simp [compound,
    show family "from_coordinates_jubjub" = "from_coordinates_jubjub" from by decide]

/-- The row that rebuilds a point. -/
def closeBody (x y : String) : Body := ⟨"from_coordinates", [("inputs", toJson [x, y])], false⟩

theorem closeBody_plain (x y : String) : (closeBody x y).Plain :=
  ⟨by simp [closeBody], by simp [closeBody]⟩

private theorem point_parts (traced : Traced layout one) {x y out : String}
    (allocated : Allocated one.next out)
    (justified : Rejected one ∨
      Justified layout one ("from_coordinates_jubjub", [x, y], none) out) :
    ∃ first < one.next, ∃ second < one.next, ∃ last < one.next, out = freshName last ∧
      (Rejected one ∨ ((closeBody x y).row [freshName last] ∈ one.instructions.toList ∧
        (openBody (freshName last)).row [freshName first, freshName second] ∈
          one.instructions.toList ∧
        instruction "constrain_eq" [("a", toJson x), ("b", toJson (freshName first))] ∈
          one.instructions.toList ∧
        instruction "constrain_eq" [("a", toJson y), ("b", toJson (freshName second))] ∈
          one.instructions.toList)) := by
  obtain ⟨last, below, rfl⟩ := allocated
  rcases justified with rejected | justified
  · exact ⟨last, below, last, below, last, below, rfl, .inl rejected⟩
  have point : family "from_coordinates_jubjub" = "from_coordinates_jubjub" := by decide
  generalize shape : (("from_coordinates_jubjub", [x, y], none) : Zkir.ExpressionKey) = key
    at justified
  cases justified with
  | row simple => subst shape; exact absurd simple (by simp [point_compound])
  | nativeToBool =>
    have names := congrArg (fun key : Zkir.ExpressionKey => family key.1) shape
    exact absurd (point.symm.trans names) (by
      show ¬"from_coordinates_jubjub" = family "native_to_bool"
      decide)
  | boolGate =>
    rename_i opcode _ _ _ _ _ _ _
    have names := congrArg (fun key : Zkir.ExpressionKey => family key.1) shape
    have gate := (tagged opcode "typed_bool" (by decide)).1
    exact absurd ((point.symm.trans names).trans gate) (by decide)
  | jubjubPoint xNamed yNamed rebuilt opened xCheck yCheck =>
    cases shape
    obtain ⟨first, left, rfl⟩ := named_index traced xNamed opened (by
      simp [mentions, outputs, instruction, field_mkObj, texts_list])
    obtain ⟨second, right, rfl⟩ := named_index traced yNamed opened (by
      simp [mentions, outputs, instruction, field_mkObj, texts_list])
    rw [jubjubPoint_row] at rebuilt
    exact ⟨first, left, second, right, last, below, rfl, .inr ⟨rebuilt, opened, xCheck, yCheck⟩⟩

theorem freePoint_run (x y : String) (before : LowerState) :
    (ReuseFree.lowerPointFromCoordinates x y).run before = (freshName before.next, {before with
      next := before.next + 3
      rows := (((before.rows.push (.row (.fromCoordinates (x, y) (freshName before.next)))).push
        (.row (.intoCoordinates (freshName before.next)
          (freshName (before.next + 1), freshName (before.next + 2))))).push
            (.row (.equal x (freshName (before.next + 1))))).push
              (.row (.equal y (freshName (before.next + 2))))
      expressions := [(("from_coordinates_jubjub", [x, y], none), freshName before.next)]
      pointCoordinates := [(freshName before.next,
        (freshName (before.next + 1), freshName (before.next + 2)))]}) := rfl

theorem check_plain (x y : String) :
    Plainly (instruction "constrain_eq" [("a", toJson x), ("b", toJson y)]) [] := by plain_row

@[twin_rule] theorem twin_pointFromCoordinates : Twin layout Anywhere (Two a a' b b')
    (lowerPointFromCoordinates a b) (ReuseFree.lowerPointFromCoordinates a' b') := by
  refine Twin.reused (key := ("from_coordinates_jubjub", [a, b], none)) (inputs := [a, b])
    (keeps_pointFromCoordinates a b) (fun _ _ held text member => ?_)
    (by lookup_shape lowerPointFromCoordinates ("from_coordinates_jubjub", [a, b], none)) ?_ ?_
  · rcases List.mem_cons.mp member with rfl | member
    · exact ⟨a', held.1⟩
    · rw [List.mem_singleton.mp member]
      exact ⟨b', held.2⟩
  · intro one two pairs out traced matched held allocated justified
    obtain ⟨first, left, second, right, last, below, rfl, rows⟩ :=
      point_parts traced allocated justified
    have one_ := matched.again (body := closeBody a b) (other := closeBody a' b') rfl rfl
      (.cons (.list (.cons held.1 (.cons held.2 .nil))) .nil) (closeBody_plain ..)
      (closeBody_plain ..) (olds := [last]) (by simpa using below)
      (rows.imp id And.left) (.inr rfl)
      (emitted := .row (.fromCoordinates (a', b') (freshName two.next))) rfl
      [(("from_coordinates_jubjub", [a', b'], none), freshName two.next)]
      [(freshName two.next, (freshName (two.next + 1), freshName (two.next + 2)))]
    have two_ := one_.again (body := openBody (freshName last))
      (other := openBody (freshName two.next)) rfl rfl
      (.cons (.text (.fresh (renewed_here (old := last) (next := two.next)))) .nil)
      (openBody_plain _) (openBody_plain _) (olds := [first, second]) (by simp [left, right])
      (rows.imp id (·.2.1)) (.inl rfl)
      (emitted := .row (.intoCoordinates (freshName two.next)
        (freshName (two.next + 1), freshName (two.next + 2)))) rfl
      [(("from_coordinates_jubjub", [a', b'], none), freshName two.next)]
      [(freshName two.next, (freshName (two.next + 1), freshName (two.next + 2)))]
    have wider := List.subset_append_right (renewed [first, second] (two.next + 1))
      (renewed [last] two.next ++ pairs)
    have inner := List.subset_append_right (renewed [last] two.next) pairs
    have three_ := two_.checked (op := "constrain_eq")
      (.cons (.text ((held.1.mono inner).mono wider)) (.cons (.text (.fresh
        (first := first) (second := two.next + 1) (by simp [renewed_two]))) .nil))
      (rows.imp id (·.2.2.1)) (check_plain ..) (check_plain ..)
      (emitted := .row (.equal a' (freshName (two.next + 1)))) rfl
    have four_ := three_.checked (op := "constrain_eq")
      (.cons (.text ((held.2.mono inner).mono wider)) (.cons (.text (.fresh
        (first := second) (second := two.next + 2) (by simp [renewed_two]))) .nil))
      (rows.imp id (·.2.2.2)) (check_plain ..) (check_plain ..)
      (emitted := .row (.equal b' (freshName (two.next + 2)))) rfl
    rw [freePoint_run]
    exact ⟨_, List.Subset.trans inner wider, four_, .fresh (wider renewed_here)⟩
  · intro one two pairs traced matched holds
    have builds : Twin layout Anywhere (Two a a' b b') (do
        let point ← lowerPointFromCoordinatesFresh a b
        pointChecks a b point
        Pure.pure point) (do
        let point ← lowerPointFromCoordinatesFresh a' b'
        ReuseFree.pointChecks a' b' point
        Pure.pure point) := by
      unfold lowerPointFromCoordinatesFresh pointChecks ReuseFree.pointChecks
      twin
    obtain ⟨more, subset, _, _, held, link⟩ := builds one two pairs trivial traced matched holds
    exact ⟨more, subset, held.recorded (key := ("from_coordinates_jubjub", [a, b], none))
      (point_compound _ _) _ _, link⟩

end Noctium.Verification.ReuseTwin
