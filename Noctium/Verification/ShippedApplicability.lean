import Noctium.Backend.NativeProducer
import Noctium.Verification.GenericStateEncoding
import Noctium.Verification.ScalarCircuit

/-! Whether the shipped entrypoint theorems apply to a program at all. Their
state premise needs every declaration to be a scalar cell or map, including
declarations that no effect touches, and their input premise needs every
circuit input to be scalar. The executable checks decide these conditions, and
`applicable_state` and `applicable_inputs` give an instance of each premise.
`assigned_canonical` gives the inputs that any assignment within the source
ranges carries. -/

namespace Noctium.Verification.ShippedApplicability

open NativeRelation NativeState ScalarNormalization GenericStateEncoding

private theorem uniqueNames_iff (names : List String) :
    uniqueNames names = true ↔ names.Nodup := by
  constructor
  · intro unique
    exact GenericStateKeys.nodup_of_eraseDups_length_eq names (beq_iff_eq.mp unique)
  · intro distinct
    simp [uniqueNames, eraseDups_eq_self_of_nodup names distinct]

/-- Every circuit input has a scalar type and its own name. -/
def inputsApplicable (circuit : Circuit) : Bool :=
  uniqueNames (circuit.inputs.map (·.name)) &&
    circuit.inputs.all fun input => (scalarType? input.ty).isSome

/-- The ledger root is one array and holds only distinct scalar cells and maps. A contract
with more than `Backend.Impact.rootSegmentLength` (15) fields has nested segments, which the
state model of these theorems does not have. -/
def stateApplicable (state : List StateDecl) : Bool :=
  decide (state.length ≤ Backend.Impact.rootSegmentLength) && uniqueNames (state.map (·.name)) &&
    state.all declarationSupported

/-- Why `stateApplicable` refuses a contract state. -/
def stateRefusal (state : List StateDecl) : Option String :=
  if Backend.Impact.rootSegmentLength < state.length then
    some s!"the contract has {state.length} ledger fields; these theorems cover at most \
      {Backend.Impact.rootSegmentLength}, because a larger root is nested"
  else if uniqueNames (state.map (·.name)) then
    (state.find? fun declaration => !declarationSupported declaration).map fun declaration =>
      s!"ledger field '{declaration.name}' is not a scalar Cell or Map"
  else some "two ledger fields have the same name"

theorem stateRefusal_none {state : List StateDecl} :
    stateRefusal state = none ↔ stateApplicable state = true := by
  unfold stateRefusal stateApplicable
  by_cases small : state.length ≤ Backend.Impact.rootSegmentLength
  · by_cases unique : uniqueNames (state.map (·.name)) = true <;>
      simp [Nat.not_lt.mpr small, small, unique]
  · simp [Nat.lt_of_not_le small, small]

/-- The source value that a field element carries. Only scalar types occur below. -/
def carriedValue : Ty → Nat → Value
  | .bool, value => .bool (value != 0)
  | .uint maximum, value => .uint maximum value
  | _, value => .native value

private theorem carried_canonical {ty : Ty} (scalar : (scalarType? ty).isSome = true) {value : Nat}
    (range : value ≤ Backend.Native.sourceMaximum ty) :
    ∃ found : ty.Denote, carriedValue ty value = Value.pack ty found ∧ Canonical ty found ∧
      number ty found = value := by
  have positive : 0 < Field.modulus := by decide
  cases ty <;> simp only [scalarType?, Option.isSome_none, Bool.false_eq_true] at scalar
  case native => exact ⟨value, rfl, ⟨by simp only [Backend.Native.sourceMaximum] at range; omega,
    trivial⟩, rfl⟩
  case bool =>
    simp only [Backend.Native.sourceMaximum] at range
    obtain rfl | rfl : value = 0 ∨ value = 1 := by omega
    · exact ⟨false, rfl, ⟨by decide, trivial⟩, rfl⟩
    · exact ⟨true, rfl, ⟨by decide, trivial⟩, rfl⟩
  case uint maximum =>
    split at scalar <;> try contradiction
    rename_i small
    have wide : ScalarPolicy.maxUint < Field.modulus := by decide
    exact ⟨value, rfl, ⟨Nat.lt_of_le_of_lt (Nat.le_trans range small) wide, small, range⟩, rfl⟩

private theorem zero_canonical {ty : Ty} (scalar : (scalarType? ty).isSome = true) :
    ∃ value : ty.Denote, carriedValue ty 0 = Value.pack ty value ∧ Canonical ty value :=
  let ⟨value, same, canonical, _⟩ := carried_canonical scalar (Nat.zero_le _)
  ⟨value, same, canonical⟩

private theorem lookup_mapped {α β : Type} (name : α → String) (value : α → β) {items : List α}
    (distinct : (items.map name).Nodup) {item : α} (inside : item ∈ items) :
    (items.map fun entry => (name entry, value entry)).lookup (name item) = some (value item) := by
  induction items with
  | nil => cases inside
  | cons head rest ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rw [List.map_cons, List.lookup_cons]
    rcases List.mem_cons.mp inside with rfl | later
    · simp
    · have other : (name item == name head) = false :=
        beq_eq_false_iff_ne.mpr fun same =>
          distinct.1 (same ▸ List.mem_map_of_mem later)
      rw [other]
      exact ih distinct.2 later

private theorem number_same {ty : Ty} (support : ScalarType ty) (value : ty.Denote) :
    ScalarNormalization.number support value = GenericStateEncoding.number ty value := by
  cases support <;> rfl

/-- The source inputs that an assignment carries. -/
def assignedInputs (circuit : Circuit) (assignment : Assignment) : EvalEnv :=
  circuit.inputs.map fun input =>
    (input.name, carriedValue input.ty (assignment ("%input_" ++ input.name)).val)

/-- An assignment within the source ranges carries canonical inputs. -/
theorem assigned_canonical {circuit : Circuit} (accepted : inputsApplicable circuit = true)
    {assignment : Assignment} (ranges : ∀ input ∈ circuit.inputs,
      (assignment ("%input_" ++ input.name)).val ≤ Backend.Native.sourceMaximum input.ty) :
    CanonicalInputs circuit (assignedInputs circuit assignment) assignment := by
  simp only [inputsApplicable, Bool.and_eq_true, List.all_eq_true] at accepted
  obtain ⟨unique, scalars⟩ := accepted
  have distinct := (uniqueNames_iff _).mp unique
  have found (input : Input) (inside : input ∈ circuit.inputs) :=
    lookup_mapped (·.name) (fun input : Input =>
      carriedValue input.ty (assignment ("%input_" ++ input.name)).val) distinct inside
  refine ⟨?_, ?_, fun input inside => ?_, fun input inside value stored canonical => ?_⟩
  · simpa [assignedInputs, List.map_map, Function.comp_def] using unique
  · intro name raw inside
    obtain ⟨input, there, same⟩ := List.mem_map.mp inside
    exact ⟨input, there, congrArg Prod.fst same⟩
  · obtain ⟨value, same, canonical, _⟩ :=
      carried_canonical (scalars input inside) (ranges input inside)
    exact ⟨value, (found input inside).trans (congrArg some same), canonical⟩
  · obtain ⟨witness, same, good, carried⟩ :=
      carried_canonical (scalars input inside) (ranges input inside)
    have packed := Option.some.inj (((found input inside).trans (congrArg some same)).symm.trans
      stored)
    have equal : witness = value := by
      have back := congrArg (Value.as input.ty) packed
      rw [number_pack_as _ _ good, number_pack_as _ _ canonical] at back
      exact Option.some.inj back
    subst equal
    rw [number_same, carried]
    exact (Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))).symm

theorem applicable_inputs {circuit : Circuit} (accepted : inputsApplicable circuit = true) :
    ∃ values assignment, CanonicalInputs circuit values assignment :=
  ⟨_, fun _ => zero, assigned_canonical accepted fun _ _ => Nat.zero_le _⟩

private def isCell (declaration : StateDecl) : Bool := declaration.kind matches .cell _
private def isMap (declaration : StateDecl) : Bool := declaration.kind matches .map ..

private def cellZero (declaration : StateDecl) : Value := match declaration.kind with
  | .cell ty => carriedValue ty 0
  | _ => .native 0

/-- A ledger with zero cells and empty maps. -/
private def emptyLedger (state : List StateDecl) : LedgerState where
  cells := (state.filter isCell).map fun declaration => (declaration.name, cellZero declaration)
  maps := (state.filter isMap).map fun declaration => (declaration.name, [])

theorem applicable_state {state : List StateDecl} (accepted : stateApplicable state = true) :
    ∃ source slots, AdmittedState state source slots := by
  simp only [stateApplicable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at accepted
  obtain ⟨⟨bound, unique⟩, supported⟩ := accepted
  have distinct := (uniqueNames_iff _).mp unique
  have named (keep : StateDecl → Bool) :
      ((state.filter keep).map (·.name)).Nodup := (List.filter_sublist.map _).nodup distinct
  have cellNames : (emptyLedger state).cells.map Prod.fst =
      (state.filter isCell).map (·.name) := by simp [emptyLedger]
  have mapNames : (emptyLedger state).maps.map Prod.fst =
      (state.filter isMap).map (·.name) := by simp [emptyLedger]
  have each (declaration : StateDecl) (inside : declaration ∈ state) :
      ∃ slot, encodeDeclaration (emptyLedger state) declaration = some slot := by
    have good := supported declaration inside
    have cellAt (cell : isCell declaration = true) :
        (emptyLedger state).cells.lookup declaration.name = some (cellZero declaration) :=
      lookup_mapped (·.name) cellZero (named isCell) (List.mem_filter.mpr ⟨inside, cell⟩)
    have mapAt («at» : isMap declaration = true) :
        (emptyLedger state).maps.lookup declaration.name = some [] :=
      lookup_mapped (·.name) (fun _ => []) (named isMap) (List.mem_filter.mpr ⟨inside, «at»⟩)
    obtain ⟨name, kind, «sealed», span⟩ := declaration
    cases kind with
    | cell ty =>
      simp only [declarationSupported] at good
      obtain ⟨value, same, canonical⟩ := zero_canonical good
      refine ⟨.cell (GenericStateEncoding.storedCell ty value), ?_⟩
      simp [encodeDeclaration, cellAt rfl, cellZero, same, encodeValue_pack ty value canonical]
    | map keyTy valueTy => exact ⟨.map [], by simp [encodeDeclaration, mapAt rfl]⟩
    | _ => cases good
  have encoded : ∃ slots, encodeState state (emptyLedger state) = some slots := by
    unfold encodeState
    generalize emptyLedger state = ledger at each
    clear bound unique supported distinct named cellNames mapNames
    induction state with
    | nil => exact ⟨[], rfl⟩
    | cons head rest ih =>
      obtain ⟨⟨slot, first⟩, others⟩ := List.forall_mem_cons.mp each
      obtain ⟨slots, later⟩ := ih others
      exact ⟨slot :: slots, by simp [List.mapM_cons, first, later]⟩
  obtain ⟨slots, encoded⟩ := encoded
  have cellUnique := (uniqueNames_iff _).mpr (cellNames ▸ named isCell)
  have mapUnique := (uniqueNames_iff _).mpr (mapNames ▸ named isMap)
  have cells : (emptyLedger state).cells.length = cellCount state := by
    rw [emptyLedger, List.length_map, cellCount]
    congr 2
    funext declaration
    cases kind : declaration.kind <;> simp [isCell, kind]
  have maps : (emptyLedger state).maps.length = mapCount state := by
    rw [emptyLedger, List.length_map, mapCount]
    congr 2
    funext declaration
    cases kind : declaration.kind <;> simp [isMap, kind]
  refine ⟨emptyLedger state, slots, unique, cellUnique, mapUnique, cells, maps, rfl, bound, ?_⟩
  have shape : initialShapeValid state (emptyLedger state) = true := by
    simp only [initialShapeValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨bound, cells⟩, maps⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, unique⟩,
      cellUnique⟩, mapUnique⟩, supported⟩
  rw [encodeInitialState, ite_eq_left shape, encoded]

/-- Every hash is the hash of some source context. -/
theorem applicable_hash (hash : Hash) : ∃ ctx, HashAgreement ctx hash := by
  have back (value : Scalar) : NativeRelation.scalar value.val = value :=
    Fin.ext (Nat.mod_eq_of_lt value.isLt)
  let poseidon (domain left right : Nat) : Except String Nat :=
    .ok (hash [NativeRelation.scalar domain, NativeRelation.scalar left,
      NativeRelation.scalar right]).val
  refine ⟨{ modulus := Field.modulus, poseidon2 := poseidon }, rfl, fun domain left right => ?_⟩
  simp only [poseidon, back]

end Noctium.Verification.ShippedApplicability
