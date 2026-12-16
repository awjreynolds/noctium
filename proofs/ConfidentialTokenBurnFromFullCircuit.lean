import proofs.ConfidentialTokenBurnFromEscrowResults
import proofs.ConfidentialTokenBurnFromImpactRun
import proofs.ConfidentialTokenBurnFromRelation

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.FullCircuit

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness inputNames isImpact impactFields impactSkip)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step sharedRows)

def lift : Instruction → Step
  | .impact (.reference g) args => .shared (.guardedImpact g args)
  | i => .shared (.scalar i)

def pick (steps : List Step) (indices : List Nat) : List Step :=
  indices.filterMap fun i => steps[i]?

def combined : Program :=
  ⟨[Arguments.fragment,
    Registration.fragment,
    EscrowRead.fragment,
    EpochOwner.fragment,
    EpochInit.fragment,
    SpendEpoch.fragment,
    NativeEscrow.projection,
    NativeSupply.fragment].flatMap Program.instructions, 2, Bool.true⟩

def impacts (p : Program) := (p.instructions.map lift).filterMap fun step => match step with
  | .shared row => if isImpact row then some row else none
  | _ => none

def outputs (steps : List Step) : List (List Operand) :=
  steps.filterMap fun step => match step with
    | .shared (.scalar (.output args)) => some args
    | _ => none

abbrev Layout (steps : List Step) : Prop :=
  outputs steps = [Relation.caller.map Operand.reference] ∧
  inputNames (sharedRows steps) .public = Streams.publicNames ∧
  inputNames (sharedRows steps) .private = Streams.privateNames ∧
  (sharedRows steps).filter isImpact = impacts combined ∧
  pick steps ([14,15,20,21,26,27,32,33,38,39] ++ List.range' 557 26) =
    Arguments.fragment.instructions.map lift ∧
  pick steps (List.range' 488 10 ++ List.range' 521 14 ++ List.range' 583 21) =
    Registration.fragment.instructions.map lift ∧
  pick steps (List.range' 498 15 ++ List.range' 535 4 ++ List.range' 604 15) =
    EscrowRead.fragment.instructions.map lift ∧
  pick steps (List.range' 513 2 ++ List.range' 619 15) =
    EpochOwner.fragment.instructions.map lift ∧
  pick steps (List.range' 515 2 ++ List.range' 634 16) =
    EpochInit.fragment.instructions.map lift ∧
  pick steps ([40,41,517,518,555,556] ++ List.range' 650 6) =
    SpendEpoch.fragment.instructions.map lift ∧
  pick steps (List.range' 656 4) =
    NativeEscrow.projection.instructions.map lift ∧
  pick steps ([8,9,376,519,520] ++ List.range' 660 8) =
    NativeSupply.fragment.instructions.map lift ∧
  pick steps ([367,377,378] ++ List.range' 482 6) = NativeEscrow.producers.map Step.shared

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  match Relation.decodeBytes bytes with
  | .ok steps => decide (Layout steps)
  | .error _ => Bool.false

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.zkir"
  let bytes := (← IO.FS.readBinFile file).data.toList
  unless check bytes do throw <| IO.userError "wrong burnFrom layout"
  let json ← IO.ofExcept (ArtifactBytes.parseWithLimit (96 * 1024) bytes)
  let root ← IO.ofExcept json.getObj?
  let rows ← IO.ofExcept (NativeRelationJson.arrayField json "instructions")
  for (i, key, v) in [(377, "b", "%input_value"), (667, "guard", "0x00")] do
    let some row := rows[i]? | throw <| IO.userError "missing projection target"
    let obj ← IO.ofExcept row.getObj?
    let changed := rows.set! i (.obj (obj.insert key (.str v)))
    let decoded ← IO.ofExcept (Relation.decode (.obj (root.insert "instructions" (.arr changed))))
    if decide (Layout decoded) then throw <| IO.userError s!"accepted projection drift at {i}"

theorem check_sound {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true) :
    ∃ steps, Relation.decodeBytes bytes = .ok steps ∧ Layout steps := by
  unfold check at checked
  split at checked
  · exact ⟨_, by assumption, of_decide_eq_true checked⟩
  · contradiction

variable {steps : List Step} {ctx : EvalContext} {hash : Hash} {w : Witness}
    {streams : InputStreams}

structure Satisfies (ctx : EvalContext) (hash : Hash) (steps : List Step)
    (w : Witness) (streams : InputStreams) : Prop where
  modulus : ctx.modulus = Field.modulus
  constraints : ∀ row ∈ steps, Relation.Holds ctx hash w row
  publicInputs : streams.publicValues = (inputNames (sharedRows steps) .public).map w.native
  privateInputs : streams.privateValues = (inputNames (sharedRows steps) .private).map w.native

private theorem selected {indices : List Nat} {row : Step} (mem : row ∈ pick steps indices) :
    row ∈ steps := by
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp mem
  exact List.mem_of_getElem? hi

theorem projected_checks {p : Program} {indices : List Nat}
    (sat : Satisfies ctx hash steps w streams)
    (layout : pick steps indices = p.instructions.map lift) :
    Streams.Checks hash p w.native (p.groups w.native) := by
  refine ⟨fun row mem => ?_, rfl⟩
  have h := sat.constraints (lift row) (selected (indices := indices)
    (by rw [layout]; exact List.mem_map_of_mem mem))
  cases row <;> try exact h
  case impact g args => cases g <;> exact h

structure Projections (ctx : EvalContext) (hash : Hash) (w : Witness)
    (streams : InputStreams) : Prop where
  bound : Streams.Bound streams w.native
  arguments : Streams.Checks hash Arguments.fragment w.native (Arguments.fragment.groups w.native)
  registration : Streams.Checks hash Registration.fragment w.native (Registration.fragment.groups w.native)
  escrowRead : Streams.Checks hash EscrowRead.fragment w.native (EscrowRead.fragment.groups w.native)
  owner : Streams.Checks hash EpochOwner.fragment w.native (EpochOwner.fragment.groups w.native)
  epochInit : Streams.Checks hash EpochInit.fragment w.native (EpochInit.fragment.groups w.native)
  epoch : Streams.Checks hash SpendEpoch.fragment w.native (SpendEpoch.fragment.groups w.native)
  escrow : Streams.Checks hash NativeEscrow.projection w.native (NativeEscrow.projection.groups w.native)
  supply : Streams.Checks hash NativeSupply.fragment w.native (NativeSupply.fragment.groups w.native)
  producers : ∀ row ∈ NativeEscrow.producers, ConfidentialTokenMintNativeMeaning.Holds ctx hash w row

theorem derive (layout : Layout steps) (sat : Satisfies ctx hash steps w streams) :
    Projections ctx hash w streams := by
  obtain ⟨_, pub, priv, _, a, b, c, d, e, f, g, h, prod⟩ := layout
  refine ⟨⟨by rw [sat.publicInputs, pub], by rw [sat.privateInputs, priv]⟩,
    projected_checks sat a, projected_checks sat b, projected_checks sat c, projected_checks sat d, projected_checks sat e, projected_checks sat f,
    projected_checks sat g, projected_checks sat h, ?_⟩
  intro row mem
  have sub := List.mem_map_of_mem (f := Step.shared) mem
  rw [← prod] at sub
  exact sat.constraints (.shared row) (selected sub)

theorem filter_observations (rows : List ConfidentialTokenMintRelation.Row) (a : Assignment) :
    rows.filterMap (impactFields a) = (rows.filter isImpact).filterMap (impactFields a) ∧
    rows.filterMap (impactSkip a) = (rows.filter isImpact).filterMap (impactSkip a) := by
  induction rows with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rs ih =>
    cases r
    case' scalar i => cases i
    all_goals simp only [List.filter_cons, List.filterMap_cons, isImpact, impactFields,
      impactSkip, ih.1, ih.2, ite_true, ite_false, Bool.false_eq_true, and_self, eq_self]

theorem program_observations (p : Program) (a : Assignment) :
    (impacts p).filterMap (impactFields a) = p.groups a ∧
    (impacts p).filterMap (impactSkip a) = p.skips a := by
  obtain ⟨rows, arity, comm⟩ := p
  unfold impacts Program.groups Program.skips
  dsimp only
  induction rows with
  | nil => exact ⟨rfl, rfl⟩
  | cons i rest ih =>
    cases i
    case' impact guard args => cases guard
    all_goals simp only [isImpact, Operand.read] at ih
    all_goals simp only [List.map_cons, List.filterMap_cons, lift, isImpact, impactFields,
      impactSkip, Operand.read, ih.1, ih.2, ite_true, ite_false, Bool.false_eq_true, and_self, eq_self]
    all_goals first | exact ⟨rfl, rfl⟩ | rfl

theorem caller_return (layout : Layout steps) (a : Assignment) :
    (outputs steps).flatMap (fun args => args.map (·.read a)) = Relation.caller.map a := by
  rw [layout.1]
  rfl

theorem observations (layout : Layout steps) (a : Assignment) :
    (sharedRows steps).filterMap (impactFields a) = combined.groups a ∧
    (sharedRows steps).filterMap (impactSkip a) = combined.skips a := by
  obtain ⟨fields, skips⟩ := filter_observations (sharedRows steps) a
  rw [fields, skips, layout.2.2.2.1]
  exact program_observations combined a

end OpenZeppelinPort.ConfidentialTokenBurnFrom.FullCircuit
