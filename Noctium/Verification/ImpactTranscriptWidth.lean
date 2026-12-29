import Noctium.Verification.ImpactWireSoundness

namespace Noctium.Verification.ImpactTranscriptWidth

open Backend ImpactWireDecoder ImpactWireSoundness

/-- Scalar map lookups use the declared key alignment in Rust's plan. This
lookup records the width of that declaration for each state slot. -/
def ScalarKeyWidths (keyWidth : Nat → Option Nat) : Impact.Op → Prop
  | .mapIndex slot _ => keyWidth slot = some 3
  | _ => True

private def scalarAlignmentWidth : String → Option Nat
  | "field" | "bit" => some 1
  | alignment => (byteAlignmentWidth alignment).map fun _ => 1

private theorem scalarAlignmentWidth_projects {value : Impact.Aligned} {alignment : String}
    {raw : Lean.Json} (aligned : ProjectsAligned value alignment raw) :
    scalarAlignmentWidth alignment = some 1 ∧ value.fields.length = 3 := by
  cases aligned with
  | sized width value fits =>
      refine ⟨?_, rfl⟩
      unfold scalarAlignmentWidth
      split
      · rfl
      · rfl
      · rw [byteAlignmentWidth_render fits]; rfl
  | _ => exact ⟨rfl, rfl⟩

/-- The skipped field count of one decoded scalar operation in the logical plan. A successful
key lookup supplies the width declared for that slot's map key. Rust counts the same for a
contract with at most 15 fields. In a larger root each index has more keys, which this
definition leaves out. -/
def operationWidth (keyWidth : Nat → Option Nat) : Operation → Option Nat
  | .dup | .member => some 1
  | .index slot _ none =>
      if slot < 2 ^ 32 then some 4 else none
  | .index slot Bool.false (some _) =>
      if slot < 2 ^ 32 then (keyWidth slot).map (fun width => 4 + width) else none
  | .index _ Bool.true (some _) => none
  | .push _ alignment _ =>
      (scalarAlignmentWidth alignment).map (fun width => 4 + width)
  | .popeq alignment _ =>
      (scalarAlignmentWidth alignment).map (fun width => 3 + width)
  | .insert depth => if depth < 16 then some 1 else none

private theorem slotKey_width (slot : Nat) : (Impact.slotKey slot).fields.length = 3 := rfl

theorem insert_levels_bound {plan : Impact.Plan} (checked : plan.checkOperands = .ok ())
    {levels : Nat} (inside : Impact.Op.insert levels ∈ plan.operations) : levels < 16 := by
  apply Decidable.byContradiction
  intro large
  exact Impact.Plan.groups_nonempty checked []
    (List.mem_flatMap.mpr ⟨_, inside, by simp [Impact.Op.fieldGroups, Impact.operandGroup, large]⟩) rfl

/-- The modeled skip width equals the single emitted Impact field group for
every operation recovered by `ImpactWireSoundness`, when keyed lookups use the
declared scalar key width and an insert has fewer than 16 levels. Every plan
that passes `checkOperands` meets the bound on inserts. -/
theorem operationWidth_projects {keyWidth : Nat → Option Nat}
    {op : Impact.Op} {wire : Operation}
    (projects : ImpactWireSoundness.Projects op wire)
    (keyWidths : ScalarKeyWidths keyWidth op)
    (insertLevels : ∀ levels, op = .insert levels → levels < 16) :
    (operationWidth keyWidth wire).map List.singleton =
      some (op.fieldGroups.map List.length) := by
  cases projects with
  | dup => simp [operationWidth, Impact.Op.fieldGroups, List.singleton]
  | index slot path fits =>
      simp [operationWidth, fits, Impact.Op.fieldGroups,
        Impact.Aligned.fields, List.singleton]
  | mapIndex slot fits aligned nonNull =>
      have width : keyWidth slot = some 3 := keyWidths
      simp [operationWidth, fits, width, Impact.Op.fieldGroups,
        slotKey_width, (scalarAlignmentWidth_projects aligned).2, List.singleton]
  | push storage aligned =>
      simp [operationWidth, scalarAlignmentWidth_projects aligned, Impact.Op.fieldGroups, List.singleton]
  | popeq aligned =>
      simp [operationWidth, scalarAlignmentWidth_projects aligned, Impact.Op.fieldGroups, List.singleton]
  | «member» => simp [operationWidth, Impact.Op.fieldGroups,
      List.singleton]
  | «insert» depth _ =>
      simp [operationWidth, insertLevels depth rfl, Impact.Op.fieldGroups, Impact.operandGroup,
        List.singleton]

/-- Every projected scalar operation skips a positive number of fields, with
seven as the largest width in this fragment. An insert must have fewer than 16
levels, as in every plan that passes `checkOperands`. -/
theorem operationWidth_projects_bounds {keyWidth : Nat → Option Nat}
    {op : Impact.Op} {wire : Operation}
    (projects : ImpactWireSoundness.Projects op wire)
    (keyWidths : ScalarKeyWidths keyWidth op)
    (insertLevels : ∀ levels, op = .insert levels → levels < 16) :
    ∃ width, operationWidth keyWidth wire = some width ∧ 0 < width ∧ width ≤ 7 := by
  have exact := operationWidth_projects projects keyWidths insertLevels
  cases result : operationWidth keyWidth wire with
  | none => simp [result] at exact
  | some width =>
      have widths := congrArg (Option.map List.sum) exact
      have widthEq : width = (op.fieldGroups.map List.length).sum := by
        simpa [result, List.singleton] using widths
      refine ⟨width, rfl, ?_⟩
      cases projects with
      | mapIndex _ _ aligned _ | push _ aligned | popeq aligned =>
          have length := (scalarAlignmentWidth_projects aligned).2
          simp [Impact.Op.fieldGroups, slotKey_width] at widthEq
          omega
      | «insert» depth _ =>
          simp [Impact.Op.fieldGroups, Impact.operandGroup, insertLevels depth rfl] at widthEq
          omega
      | _ =>
          simp [Impact.Op.fieldGroups, Impact.Aligned.fields] at widthEq
          omega

end Noctium.Verification.ImpactTranscriptWidth
