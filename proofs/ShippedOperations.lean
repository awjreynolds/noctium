import Noctium.Verification.ShippedGuardedCertificate
import examples.BoundedScalars
import examples.PrivateStateCounter
import examples.ScalarCellTranscript
import examples.openzeppelin.PublicSupply
import tests.Issue43GuardedPartialWrites
import tests.scalars.GuardedScalarMapAdmission

/-! The shipped-artifact theorem on six ledger operations. The default
passes shorten the first two relations and leave the next two unchanged.
`transcriptApply` also returns a value it read back from the ledger. The last
two run effects under guards: `guardedRoundTrip` writes, reads and returns a
map value, and `partialUpdate` skips expressions that would fail. Each
theorem takes the bytes of the emitted file and the result of the executable
check. The replay supplies both. The kernel evaluates the source runs in the
`decides` theorems. It cannot evaluate the circuit of `advance`, which the
witness compiler computes, so that operation has only the general statement. -/

namespace Noctium.ShippedOperations

open Backend Verification NativeRelation ScalarNormalization
open ScalarCellZkirByteBinding (decodeScalarCallBytes)
open ShippedCertificate
  (Accepted check checkCircuit checked_bytes_accepted_iff checked_circuit_accepted_iff
    returnedValues)
open GenericStateEncoding (AdmittedState)

/-- One registered entrypoint with the state it runs against. -/
structure Operation where
  state : List StateDecl
  source : Entrypoint

private def first (contract : Contract) : Entrypoint :=
  contract.entrypoints.headD {name := "", circuit := {name := ""}}

def boundedApply : Operation := ⟨BoundedScalars.state, first BoundedScalars⟩

def counterAdvance : Operation :=
  ⟨NoctiumExamples.PrivateStateCounter.state, first NoctiumExamples.PrivateStateCounter⟩

def supplyAdd : Operation :=
  ⟨OpenZeppelinPort.PublicSupply.state, first OpenZeppelinPort.PublicSupply⟩

def transcriptApply : Operation := ⟨ScalarCellTranscript.state, first ScalarCellTranscript⟩

def guardedRoundTrip : Operation :=
  ⟨GuardedScalarMapAdmission.state, first GuardedScalarMapAdmission⟩

def partialUpdate : Operation :=
  ⟨Issue43GuardedPartialWrites.state, first Issue43GuardedPartialWrites⟩

theorem operation_names :
    [boundedApply, counterAdvance, supplyAdd, transcriptApply, guardedRoundTrip,
      partialUpdate].map (·.source.name) =
      ["apply", "advance", "addSupply", "apply", "guardedRoundTrip", "update"] := by
  with_unfolding_all rfl

/-- Any hash oracle, with the source context that agrees with it. -/
def context (hash : Hash) : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun domain left right =>
    .ok (hash [scalar domain, scalar left, scalar right]).val}

theorem context_agrees (hash : Hash) : HashAgreement (context hash) hash := by
  have same (value : Scalar) : scalar value.val = value :=
    Fin.ext (Nat.mod_eq_of_lt value.isLt)
  exact ⟨rfl, fun domain left right => by simp [context, same]⟩

/-- One scalar source input. -/
inductive Argument where
  | native (value : Nat)
  | bool (value : _root_.Bool)
  | uint (maximum value : Nat)

namespace Argument

def type : Argument → Ty
  | .native _ => .native
  | .bool _ => .bool
  | .uint maximum _ => .uint maximum

def value : Argument → Value
  | .native value => .native value
  | .bool value => .bool value
  | .uint maximum value => .uint maximum value

def field : Argument → Nat
  | .native value => value
  | .bool value => if value then 1 else 0
  | .uint _ value => value

def admitted : Argument → _root_.Bool
  | .native value => decide (value < Field.modulus)
  | .bool _ => _root_.Bool.true
  | .uint maximum value => decide (maximum ≤ ScalarPolicy.maxUint ∧ value ≤ maximum)

end Argument

/-- Source inputs and the native names that carry them. -/
abbrev Inputs := List (String × Argument)

def values (inputs : Inputs) : EvalEnv := inputs.map fun item => (item.1, item.2.value)

def assignment (inputs : Inputs) : Assignment := fun name =>
  scalar (((inputs.find? fun item => "%input_" ++ item.1 == name).map (·.2.field)).getD 0)

/-- The bytes decode to a call whose accepted executions are exactly the
source executions, for every hash, canonical input and admitted state. The
final state and the returned values are both part of the correspondence. -/
def Exact (operation : Operation) (bytes : ArtifactBytes.Bytes) : Prop :=
  ∃ call plan,
    Impact.lower operation.state (Passes.pruneEntrypoint operation.source) = .ok plan ∧
    decodeScalarCallBytes bytes = .ok call ∧
    ∀ (ctx : EvalContext) (hash : Hash), HashAgreement ctx hash →
      ∀ (values : EvalEnv) (inputs : Assignment) (initial : LedgerState)
        (slots next : List NativeState.Slot) (returned : List Scalar),
        CanonicalInputs operation.source.circuit values inputs →
        AdmittedState operation.state initial slots →
        (Accepted operation.source call plan ctx hash values slots next returned ↔
          ∃ result after, operation.source.run ctx values initial = .ok (result, after) ∧
            GenericStateEncoding.encodeState operation.state after = some next ∧
            returned = returnedValues operation.source result)

theorem bounded_apply_exact {bytes : ArtifactBytes.Bytes}
    (accepted : check boundedApply.state boundedApply.source bytes = _root_.Bool.true) :
    Exact boundedApply bytes :=
  checked_bytes_accepted_iff accepted

theorem counter_advance_exact {bytes : ArtifactBytes.Bytes}
    (accepted : check counterAdvance.state counterAdvance.source bytes = _root_.Bool.true) :
    Exact counterAdvance bytes :=
  checked_bytes_accepted_iff accepted

theorem supply_add_exact {bytes : ArtifactBytes.Bytes}
    (accepted : check supplyAdd.state supplyAdd.source bytes = _root_.Bool.true) :
    Exact supplyAdd bytes :=
  checked_bytes_accepted_iff accepted

theorem transcript_apply_exact {bytes : ArtifactBytes.Bytes}
    (accepted : check transcriptApply.state transcriptApply.source bytes = _root_.Bool.true) :
    Exact transcriptApply bytes :=
  checked_bytes_accepted_iff accepted

/-- `Exact` for an operation whose effects run under guards. Acceptance is
stated over the guarded rows and the public transcript the bytes consume. -/
def GuardedExact (operation : Operation) (bytes : ArtifactBytes.Bytes) : Prop :=
  ∃ rows plan,
    Impact.lower operation.state (Passes.pruneEntrypoint operation.source) = .ok plan ∧
    (GuardedZkirArtifact.decodeBytes bytes).map GuardedZkirArtifact.View.rows = .ok rows ∧
    ∀ (ctx : EvalContext) (hash : Hash), HashAgreement ctx hash →
      ∀ (values : EvalEnv) (inputs : Assignment) (initial : LedgerState)
        (slots next : List NativeState.Slot) (returned : List Scalar),
        CanonicalInputs operation.source.circuit values inputs →
        AdmittedState operation.state initial slots →
        (ShippedGuardedCertificate.Accepted operation.source bytes rows plan ctx hash values slots
            next returned ↔
          ∃ result after, operation.source.run ctx values initial = .ok (result, after) ∧
            GenericStateEncoding.encodeState operation.state after = some next ∧
            returned = returnedValues operation.source result)

theorem guarded_round_trip_exact {bytes : ArtifactBytes.Bytes}
    (accepted : ShippedGuardedCertificate.check guardedRoundTrip.state guardedRoundTrip.source
      bytes = _root_.Bool.true) :
    GuardedExact guardedRoundTrip bytes :=
  ShippedGuardedCertificate.checked_bytes_accepted_iff accepted

theorem partial_update_exact {bytes : ArtifactBytes.Bytes}
    (accepted : ShippedGuardedCertificate.check partialUpdate.state partialUpdate.source
      bytes = _root_.Bool.true) :
    GuardedExact partialUpdate bytes :=
  ShippedGuardedCertificate.checked_bytes_accepted_iff accepted

/-- The bytes accept `inputs` from `slots` to `next` with the values in
`returned`, and with no other successor or returned values. They accept
nothing for `rejected`. -/
def Decides (operation : Operation) (bytes : ArtifactBytes.Bytes)
    (inputs rejected : Inputs) (slots next : List NativeState.Slot)
    (returned : List Scalar) : Prop :=
  ∃ call plan,
    Impact.lower operation.state (Passes.pruneEntrypoint operation.source) = .ok plan ∧
    decodeScalarCallBytes bytes = .ok call ∧
    ∀ hash,
      Accepted operation.source call plan (context hash) hash (values inputs) slots next
        returned ∧
      (∀ successor other, Accepted operation.source call plan (context hash) hash (values inputs)
        slots successor other → successor = next ∧ other = returned) ∧
      ∀ successor other, ¬ Accepted operation.source call plan (context hash) hash
        (values rejected) slots successor other

private def runTo (operation : Operation) (hash : Hash) (inputs : Inputs)
    (initial : LedgerState) : Option (List NativeState.Slot × List Scalar) :=
  (operation.source.run (context hash) (values inputs) initial).toOption.bind fun result =>
    (GenericStateEncoding.encodeState operation.state result.2).map
      (·, returnedValues operation.source result.1)

private theorem runTo_eq {operation : Operation} {hash : Hash} {inputs : Inputs}
    {initial : LedgerState} {next : List NativeState.Slot} {returned : List Scalar} :
    runTo operation hash inputs initial = some (next, returned) ↔
      ∃ result after,
        operation.source.run (context hash) (values inputs) initial = .ok (result, after) ∧
        GenericStateEncoding.encodeState operation.state after = some next ∧
        returned = returnedValues operation.source result := by
  unfold runTo
  cases operation.source.run (context hash) (values inputs) initial with
  | error message => simp [Except.toOption]
  | ok ran =>
    simp only [Except.toOption, Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨slots, encoded, rfl, rfl⟩
      exact ⟨_, _, rfl, encoded, rfl⟩
    · rintro ⟨_, _, same, encoded, rfl⟩
      cases same
      exact ⟨next, encoded, rfl, rfl⟩

private theorem decides {operation : Operation} {bytes : ArtifactBytes.Bytes}
    {inputs rejected : Inputs} {initial : LedgerState} {slots next : List NativeState.Slot}
    {returned : List Scalar}
    (accepted : check operation.state operation.source bytes = _root_.Bool.true)
    (canonical : CanonicalInputs operation.source.circuit (values inputs) (assignment inputs))
    (canonicalRejected :
      CanonicalInputs operation.source.circuit (values rejected) (assignment rejected))
    (admitted : AdmittedState operation.state initial slots)
    (runs : ∀ hash, runTo operation hash inputs initial = some (next, returned))
    (fails : ∀ hash, runTo operation hash rejected initial = none) :
    Decides operation bytes inputs rejected slots next returned := by
  obtain ⟨call, plan, planned, parsed, exact⟩ := checked_bytes_accepted_iff accepted
  have source hash successor other :=
    (exact _ _ (context_agrees hash) _ _ _ _ successor other canonical admitted).trans
      runTo_eq.symm
  refine ⟨call, plan, planned, parsed, fun hash => ⟨(source hash _ _).mpr (runs hash),
    fun successor other execution => ?_, fun successor other execution => ?_⟩⟩
  · simpa [runs hash, eq_comm] using (source hash successor other).mp execution
  · have ran := runTo_eq.mpr
      ((exact _ _ (context_agrees hash) _ _ _ _ _ _ canonicalRejected admitted).mp execution)
    simp [fails hash] at ran

private theorem canonicalInputs {circuit : Circuit} {inputs : Inputs}
    (declared : circuit.inputs.map (fun input => (input.name, input.ty)) =
      inputs.map fun item => (item.1, item.2.type))
    (unique : uniqueNames (inputs.map (·.1)) = _root_.Bool.true)
    (admitted : ∀ item ∈ inputs, item.2.admitted = _root_.Bool.true)
    (found : ∀ item ∈ inputs, (values inputs).lookup item.1 = some item.2.value ∧
      assignment inputs ("%input_" ++ item.1) = scalar item.2.field) :
    CanonicalInputs circuit (values inputs) (assignment inputs) := by
  have typed : ∀ input ∈ circuit.inputs, ∃ item ∈ inputs,
      item.1 = input.name ∧ input.ty = item.2.type := by
    intro input inside
    have present : (input.name, input.ty) ∈
        circuit.inputs.map fun input => (input.name, input.ty) :=
      List.mem_map.mpr ⟨input, inside, rfl⟩
    rw [declared] at present
    obtain ⟨item, listed, same⟩ := List.mem_map.mp present
    exact ⟨item, listed, congrArg Prod.fst same, (congrArg Prod.snd same).symm⟩
  refine ⟨by simpa [values, Function.comp_def] using unique, ?_, ?_, ?_⟩
  · intro name raw inside
    obtain ⟨item, listed, same⟩ := List.mem_map.mp inside
    have present : (item.1, item.2.type) ∈ inputs.map fun item => (item.1, item.2.type) :=
      List.mem_map.mpr ⟨item, listed, rfl⟩
    rw [← declared] at present
    obtain ⟨input, source, shape⟩ := List.mem_map.mp present
    exact ⟨input, source, (congrArg Prod.fst shape).trans (congrArg Prod.fst same)⟩
  · intro input inside
    obtain ⟨⟨name, argument⟩, listed, same, type⟩ := typed input inside
    obtain ⟨label, ty, visibility, span⟩ := input
    cases type
    cases same
    have lookup := (found _ listed).1
    have bound := admitted _ listed
    cases argument with
    | native value =>
      exact ⟨value, lookup, of_decide_eq_true (p := value < Field.modulus) bound, trivial⟩
    | bool value =>
      have canonical : Canonical .bool value := by
        cases value <;> exact ⟨by decide, trivial⟩
      exact ⟨value, lookup, canonical⟩
    | uint maximum value =>
      obtain ⟨supported, bounded⟩ := of_decide_eq_true bound
      exact ⟨value, lookup,
        Nat.lt_of_le_of_lt (Nat.le_trans bounded supported) (by decide), supported, bounded⟩
  · intro input inside value lookup canonical
    obtain ⟨⟨name, argument⟩, listed, same, type⟩ := typed input inside
    obtain ⟨label, ty, visibility, span⟩ := input
    cases type
    cases same
    obtain ⟨present, carried⟩ := found _ listed
    have same := present.symm.trans lookup
    cases argument <;> cases same <;> exact carried

set_option maxRecDepth 4096

private def boundedInputs (expected left right : Nat) : Inputs :=
  [("expected", .uint 510 expected), ("left", .uint 255 left), ("right", .uint 255 right)]

private def supplyInputs (amount : Nat) : Inputs := [("amount", .uint (2 ^ 128 - 1) amount)]

private def storedCell (value : Nat) : List NativeState.Slot :=
  [.cell (NativeState.field (scalar value))]

/-- The standalone relation file of the circuit that `BoundedScalars.apply` uses. -/
theorem bounded_circuit_exact {bytes : ArtifactBytes.Bytes}
    (accepted : checkCircuit boundedRelation bytes = _root_.Bool.true) :
    ∃ relation, (ArtifactBytes.parse bytes).bind NativeRelationJson.decode = .ok relation ∧
      ∀ (ctx : EvalContext) (hash : Hash), HashAgreement ctx hash →
        ∀ (values : EvalEnv) (inputs : Assignment) (returns : List Scalar),
          CanonicalInputs boundedRelation values inputs →
          ((∃ carried streams groups, CanonicalInputs boundedRelation values carried ∧
              Satisfies hash relation streams carried groups returns) ↔
            ∃ result, boundedRelation.run ctx values = .ok result ∧
              returns = result.map (fun binding => scalar (valueNumber binding.2))) :=
  checked_circuit_accepted_iff accepted

/-- `BoundedScalars.apply` stores 255 + 255 and rejects a claimed sum of 509. -/
theorem bounded_apply_decides {bytes : ArtifactBytes.Bytes}
    (accepted : check boundedApply.state boundedApply.source bytes = _root_.Bool.true) :
    Decides boundedApply bytes (boundedInputs 510 255 255) (boundedInputs 509 255 255)
      (storedCell 0) (storedCell 510) [] := by
  refine decides (initial := {cells := [("total", .uint 510 0)]}) accepted
    (canonicalInputs ?_ ?_ ?_ ?_) (canonicalInputs ?_ ?_ ?_ ?_) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    (fun _ => ?_) (fun _ => ?_)
  all_goals first | decide | with_unfolding_all rfl

/-- `PublicSupply.addSupply` adds 5 to 1 and rejects an overflowing amount.
The default passes leave this relation unchanged. -/
theorem supply_add_decides {bytes : ArtifactBytes.Bytes}
    (accepted : check supplyAdd.state supplyAdd.source bytes = _root_.Bool.true) :
    Decides supplyAdd bytes (supplyInputs 5) (supplyInputs (2 ^ 128 - 1))
      (storedCell 1) (storedCell 6) [] := by
  refine decides (initial := {cells := [("totalSupply", .uint (2 ^ 128 - 1) 1)]}) accepted
    (canonicalInputs ?_ ?_ ?_ ?_) (canonicalInputs ?_ ?_ ?_ ?_) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    (fun _ => ?_) (fun _ => ?_)
  all_goals first | decide | with_unfolding_all rfl

/-- `ScalarCellTranscript.apply` adds 5 to 65500, reads the total back and
returns it. It rejects an amount that overflows the stored total. -/
theorem transcript_apply_decides {bytes : ArtifactBytes.Bytes}
    (accepted : check transcriptApply.state transcriptApply.source bytes = _root_.Bool.true) :
    Decides transcriptApply bytes [("delta", .uint 255 5)] [("delta", .uint 255 255)]
      (storedCell 65500) (storedCell 65505) [scalar 65505] := by
  refine decides (initial := {cells := [("total", .uint 65535 65500)]}) accepted
    (canonicalInputs ?_ ?_ ?_ ?_) (canonicalInputs ?_ ?_ ?_ ?_) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    (fun _ => ?_) (fun _ => ?_)
  all_goals first | decide | with_unfolding_all rfl

/-- What guarded bytes accept from `slots`, listed by input. An entry with a
successor and returned values is accepted with those and no others. An entry
without them is refused. -/
def GuardedDecides (operation : Operation) (bytes : ArtifactBytes.Bytes)
    (slots : List NativeState.Slot)
    (calls : List (Inputs × Option (List NativeState.Slot × List Scalar))) : Prop :=
  ∃ rows plan,
    Impact.lower operation.state (Passes.pruneEntrypoint operation.source) = .ok plan ∧
    (GuardedZkirArtifact.decodeBytes bytes).map GuardedZkirArtifact.View.rows = .ok rows ∧
    ∀ hash, ∀ call ∈ calls, ∀ successor returned,
      ShippedGuardedCertificate.Accepted operation.source bytes rows plan (context hash) hash
        (values call.1) slots successor returned ↔ call.2 = some (successor, returned)

private theorem guardedDecides {operation : Operation} {bytes : ArtifactBytes.Bytes}
    {initial : LedgerState} {slots : List NativeState.Slot}
    {calls : List (Inputs × Option (List NativeState.Slot × List Scalar))}
    (accepted : ShippedGuardedCertificate.check operation.state operation.source bytes =
      _root_.Bool.true)
    (admitted : AdmittedState operation.state initial slots)
    (canonical : ∀ call ∈ calls,
      CanonicalInputs operation.source.circuit (values call.1) (assignment call.1))
    (runs : ∀ hash, ∀ call ∈ calls, runTo operation hash call.1 initial = call.2) :
    GuardedDecides operation bytes slots calls := by
  obtain ⟨rows, plan, planned, parsed, exact⟩ :=
    ShippedGuardedCertificate.checked_bytes_accepted_iff accepted
  refine ⟨rows, plan, planned, parsed, fun hash call inside successor returned => ?_⟩
  rw [← runs hash call inside]
  exact (exact _ _ (context_agrees hash) _ _ _ _ successor returned (canonical call inside)
    admitted).trans runTo_eq.symm

private def roundTripInputs (enabled : _root_.Bool) : Inputs :=
  [("account", .native 7), ("amount", .uint 255 5), ("enabled", .bool enabled)]

/-- With its guard true, `guardedRoundTrip` stores 5 for account 7, reads it
back and returns it. With its guard false it changes nothing and returns the
default of the skipped read. -/
theorem guarded_round_trip_decides {bytes : ArtifactBytes.Bytes}
    (accepted : ShippedGuardedCertificate.check guardedRoundTrip.state guardedRoundTrip.source
      bytes = _root_.Bool.true) :
    GuardedDecides guardedRoundTrip bytes [.map []] [
      (roundTripInputs _root_.Bool.true, some ([.map [(scalar 7, scalar 5)]], [scalar 5])),
      (roundTripInputs _root_.Bool.false, some ([.map []], [scalar 0]))] := by
  refine guardedDecides (initial := {maps := [("balances", [])]}) accepted
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_
  case refine_9 =>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨canonicalInputs ?_ ?_ ?_ ?_, canonicalInputs ?_ ?_ ?_ ?_⟩
    all_goals first | decide | with_unfolding_all rfl
  case refine_10 =>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact fun hash => ⟨by with_unfolding_all rfl, by with_unfolding_all rfl⟩
  all_goals first | decide | with_unfolding_all rfl

private def partialInputs (enabled checkEnabled : _root_.Bool) (left right : Nat) : Inputs :=
  [("enabled", .bool enabled), ("checkEnabled", .bool checkEnabled), ("left", .uint 255 left),
    ("right", .uint 255 right), ("wide", .native 3), ("approved", .bool enabled)]

private def partialCells (contents : List Nat) : List NativeState.Slot :=
  contents.map fun value => .cell (NativeState.field (scalar value))

/-- `partialUpdate` subtracts 2 from 1 under a guard. The call is accepted and
changes nothing when the guard is false, and refused when it is true. With 3
in place of 1 the writes happen. The last call skips the writes and is refused
by the guarded requirement alone. -/
theorem partial_update_decides {bytes : ArtifactBytes.Bytes}
    (accepted : ShippedGuardedCertificate.check partialUpdate.state partialUpdate.source
      bytes = _root_.Bool.true) :
    GuardedDecides partialUpdate bytes (partialCells [0, 0, 0, 0, 0]) [
      (partialInputs _root_.Bool.false _root_.Bool.false 1 2,
        some (partialCells [0, 0, 0, 0, 0], [])),
      (partialInputs _root_.Bool.true _root_.Bool.true 1 2, none),
      (partialInputs _root_.Bool.true _root_.Bool.true 3 2,
        some (partialCells [1, 3, 7, 1, 3], [])),
      (partialInputs _root_.Bool.false _root_.Bool.true 1 2, none)] := by
  refine guardedDecides (initial := {cells := [("underflowed", .uint 255 0),
      ("narrowed", .uint 7 0), ("asserted", .uint 7 0), ("shadowed", .uint 255 0),
      ("valid", .native 0)]}) accepted
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_
  case refine_9 =>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨canonicalInputs ?_ ?_ ?_ ?_, canonicalInputs ?_ ?_ ?_ ?_,
      canonicalInputs ?_ ?_ ?_ ?_, canonicalInputs ?_ ?_ ?_ ?_⟩
    all_goals first | decide | with_unfolding_all rfl
  case refine_10 =>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact fun hash => ⟨by with_unfolding_all rfl, by with_unfolding_all rfl,
      by with_unfolding_all rfl, by with_unfolding_all rfl⟩
  all_goals first | decide | with_unfolding_all rfl

end Noctium.ShippedOperations
