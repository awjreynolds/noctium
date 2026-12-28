import Noctium.Helpers.SourceChecks

namespace Noctium.Helpers

open Noctium.Helpers.Internal

def witnessSignature (program : Program) (name : String) (span : SourceSpan := {}) :
    Except Diagnostic WitnessSignature :=
  match program.witnesses.find? (·.name == name) with
  | some signature => pure signature
  | none => fail span s!"unknown typed witness '{name}'"

/-- Change declaration bodies while preserving program metadata and declaration
identity. This bridge lets source transformations reuse the checked resolver. -/
private def mapDeclarationBody (transform : List Statement → List Statement)
    (declaration : Declaration) : Declaration :=
  {declaration with body := transform declaration.body}

def mapDeclarationBodies (transform : List Statement → List Statement)
    (program : Program) : Program :=
  {program with declarations := program.declarations.map (mapDeclarationBody transform)}

private theorem mapDeclarationBodies_scopes (transform : List Statement → List Statement)
    (program : Program) : (mapDeclarationBodies transform program).scopes = program.scopes := rfl

private theorem mapDeclarationBodies_declarations (transform : List Statement → List Statement)
    (program : Program) :
    (mapDeclarationBodies transform program).declarations =
      program.declarations.map (mapDeclarationBody transform) := rfl

/-- Finding a declaration by its stable id commutes with mapping its body.
This keeps entrypoint lookup aligned with the checked helper resolver after a
source transformation. -/
theorem mapDeclarationBodies_findDeclarationById
    (transform : List Statement → List Statement) (program : Program) (id : DeclarationId) :
    ((mapDeclarationBodies transform program).declarations.find?
        (fun declaration => declaration.id == id)) =
      (program.declarations.find? (fun declaration => declaration.id == id)).map
        (fun declaration => {declaration with body := transform declaration.body}) := by
  rw [mapDeclarationBodies_declarations]
  induction program.declarations with
  | nil => simp
  | cons declaration rest ih =>
      by_cases h : declaration.id == id
      · simp [h, mapDeclarationBody]
      · simp [h, mapDeclarationBody, ih]

def Internal.compatible (arguments : List ResultType) (declaration : Declaration) : Bool :=
  arguments.length == declaration.parameters.length &&
    (arguments.zip declaration.parameters).all fun (actual, parameter) =>
      subtype actual (declaration.parameterType parameter)

private def helperCandidate (convertSequences : Bool) (scope : Nat) (name : String)
    (arguments : List (Option ResultType)) (declaration : Declaration) : Bool :=
  declaration.id.scope == scope && declaration.name == name &&
    arguments.length == declaration.parameters.length &&
    (arguments.zip declaration.parameters).all fun (actual, parameter) =>
      match actual with
      | none => true
      | some actual =>
        let target := declaration.parameterType parameter
        match actual, target with
        | .composite source, .composite target =>
          (convertSequences || source.isSubtype target) && sequenceSubtype source target
        | _, _ => subtype actual target

private def selectCandidates (span : SourceSpan) (name : String) :
    List Declaration → Except Diagnostic (Option Declaration)
  | [declaration] => pure (some declaration)
  | _ :: _ :: _ => fail span s!"ambiguous helper overload '{name}'"
  | [] => pure none

private def overloadTypeName : ResultType → String
  | .unit => "Unit"
  | .scalar .native => "Field"
  | .scalar .bool => "Bool"
  | .scalar (.uint maximum) => s!"UIntRange<{maximum + 1}>"
  | .scalar (.bytes length) => s!"Bytes{length}"
  | .scalar type => reprStr type
  | .composite type => reprStr type

private def overloadSignature (name : String) (declaration : Declaration) : String :=
  s!"{name}({String.intercalate ", "
    (declaration.parameters.map fun parameter =>
      overloadTypeName (declaration.parameterType parameter))})"

private def overloadFailure (program : Program) (searchedScopes : List Nat) (name : String)
    (arguments : List (Option ResultType)) : String := Id.run do
  let supplied := String.intercalate ", " (arguments.map fun type =>
    type.map overloadTypeName |>.getD "?")
  let candidates := program.declarations.filter fun declaration =>
    searchedScopes.contains declaration.id.scope && declaration.name == name
  if candidates.length ≤ 1 then
    return s!"no compatible helper overload '{name}'"
  let declared := String.intercalate ", " (candidates.map (overloadSignature name))
  return s!"no compatible helper overload '{name}' for ({supplied}); declared candidates: {declared}"

private theorem overloadFailure_mapDeclarationBodies
    (transform : List Statement → List Statement) (program : Program)
    (searchedScopes : List Nat) (name : String) (arguments : List (Option ResultType)) :
    overloadFailure (mapDeclarationBodies transform program) searchedScopes name arguments =
      overloadFailure program searchedScopes name arguments := by
  simp [overloadFailure, mapDeclarationBodies_declarations, List.filter_map,
    List.map_map, Function.comp_def, mapDeclarationBody, overloadSignature, Declaration.parameterType]
  rfl

/-- Search one lexical group at a time. An ambiguous inner group never falls back. -/
def Internal.resolveUncheckedPartial (program : Program) (scope : Nat) (name : String)
    (arguments : List (Option ResultType))
    (span : SourceSpan := {}) (convertSequences : Bool := false) :
    Except Diagnostic Declaration := go (program.scopes.length + 1) scope []
where
  go : Nat → Nat → List Nat → Except Diagnostic Declaration
    | 0, _, _ => fail span "helper lexical scope cycle"
    | fuel + 1, scope, searchedScopes => do
      let some group := program.scopes.find? (·.id == scope)
        | fail span "unknown helper lexical scope"
      if group.values.contains name then fail span s!"helper '{name}' is hidden by a value binding"
      else
        let candidates := program.declarations.filter (helperCandidate convertSequences scope name arguments)
        match selectCandidates span name candidates with
        | .error diagnostic => .error diagnostic
        | .ok (some declaration) => .ok declaration
        | .ok none => match group.parent with
          | some parent => go fuel parent (scope :: searchedScopes)
          | none => fail span (overloadFailure program (scope :: searchedScopes) name arguments)

def Internal.resolveUnchecked (program : Program) (scope : Nat) (name : String)
    (arguments : List ResultType) (span : SourceSpan := {}) : Except Diagnostic Declaration :=
  resolveUncheckedPartial program scope name (arguments.map some) span

def resolveWithLimits (limits : Limits) (program : Program) (scope : Nat) (name : String)
    (arguments : List ResultType) (span : SourceSpan := {}) : Except Diagnostic Declaration := do
  discard (sourcePreflight limits program)
  spanMetadata span
  textMetadata name
  if arguments.length > limits.maxParameters then resource span "call arguments"
  resolveUnchecked program scope name arguments span

/-- Resolve a helper when some argument types are not known yet. An omitted
type matches any parameter. Readable invocations also allow sequence conversions
and rebuild the staged arguments before ordinary inference checks the call. -/
def resolveWithPartialTypes (limits : Limits) (program : Program) (scope : Nat) (name : String)
    (arguments : List (Option ResultType)) (span : SourceSpan := {}) (convertSequences : Bool := false) :
    Except Diagnostic Declaration := do
  discard (sourcePreflight limits program)
  spanMetadata span
  textMetadata name
  if arguments.length > limits.maxParameters then resource span "call arguments"
  resolveUncheckedPartial program scope name arguments span convertSequences

def resolve (program : Program) (scope : Nat) (name : String) (arguments : List ResultType)
    (span : SourceSpan := {}) : Except Diagnostic Declaration :=
  resolveWithLimits {} program scope name arguments span

private theorem helperCandidate_mapDeclarationBody (transform : List Statement → List Statement)
    (scope : Nat) (name : String) (arguments : List (Option ResultType)) (declaration : Declaration) :
    helperCandidate false scope name arguments (mapDeclarationBody transform declaration) =
      helperCandidate false scope name arguments declaration := by
  cases declaration
  rfl

private theorem filterHelperCandidates_mapDeclarationBody
    (transform : List Statement → List Statement) (scope : Nat) (name : String)
    (arguments : List (Option ResultType)) (declarations : List Declaration) :
    (declarations.map (mapDeclarationBody transform)).filter
        (helperCandidate false scope name arguments) =
      (declarations.filter (helperCandidate false scope name arguments)).map
        (mapDeclarationBody transform) := by
  induction declarations with
  | nil => rfl
  | cons declaration rest ih =>
      simp only [List.map_cons, List.filter_cons, helperCandidate_mapDeclarationBody, ih]
      split <;> rfl

private theorem selectCandidates_mapDeclarationBody
    (transform : List Statement → List Statement) (span : SourceSpan) (name : String)
    (declarations : List Declaration) :
    selectCandidates span name (declarations.map (mapDeclarationBody transform)) =
      (selectCandidates span name declarations).map (Option.map (mapDeclarationBody transform)) := by
  cases declarations with
  | nil => rfl
  | cons first rest => cases rest with
    | nil => rfl
    | cons second tail => rfl

private theorem resolveUncheckedPartial_go_mapDeclarationBodies
    (transform : List Statement → List Statement) (program : Program)
    (name : String) (arguments : List (Option ResultType)) (span : SourceSpan) :
    ∀ fuel scope searchedScopes,
      resolveUncheckedPartial.go (mapDeclarationBodies transform program) name arguments span false
          fuel scope searchedScopes =
        (resolveUncheckedPartial.go program name arguments span false fuel scope searchedScopes).map
          (mapDeclarationBody transform) := by
  intro fuel
  induction fuel with
  | zero => intro scope searchedScopes; simp [resolveUncheckedPartial.go, fail, Except.map]
  | succ fuel ih =>
      intro scope searchedScopes
      unfold resolveUncheckedPartial.go
      rw [mapDeclarationBodies_scopes]
      cases hgroup : program.scopes.find? (fun x => x.id == scope) with
      | none => simp [fail, Except.map]
      | some group =>
          cases hhidden : group.values.contains name with
          | true =>
              have hmem : name ∈ group.values := List.contains_iff_mem.mp hhidden
              simp [hmem, fail, Except.map]
          | false =>
              have hmem : name ∉ group.values := by
                intro h
                have htrue := List.contains_iff_mem.mpr h
                rw [hhidden] at htrue
                cases htrue
              have hcandidates := filterHelperCandidates_mapDeclarationBody
                transform scope name arguments program.declarations
              simp [hmem]
              rw [mapDeclarationBodies_declarations]
              rw [hcandidates]
              rw [selectCandidates_mapDeclarationBody]
              let candidates := program.declarations.filter (helperCandidate false scope name arguments)
              cases hselection : selectCandidates span name candidates with
              | error error => simp [Except.map]
              | ok selected =>
                  cases selected with
                  | some declaration => simp [mapDeclarationBody, Except.map]
                  | none =>
                      cases hparent : group.parent with
                      | none => simp [fail, Except.map,
                          overloadFailure_mapDeclarationBodies]
                      | some parent => simp [ih, Except.map]

private theorem resolveUnchecked_mapDeclarationBodies
    (transform : List Statement → List Statement) (program : Program)
    (scope : Nat) (name : String) (arguments : List ResultType) (span : SourceSpan) :
    resolveUnchecked (mapDeclarationBodies transform program) scope name arguments span =
      (resolveUnchecked program scope name arguments span).map (mapDeclarationBody transform) := by
  unfold resolveUnchecked resolveUncheckedPartial
  rw [mapDeclarationBodies_scopes]
  exact resolveUncheckedPartial_go_mapDeclarationBodies transform program name
    (arguments.map some) span _ _ []

theorem Internal.sourcePreflight_result_of_admitted (limits : Limits) (program : Program)
    (admitted : syntacticPreflight limits program = .ok ()) :
    ∃ sizes, sourcePreflight limits program = .ok sizes := by
  unfold syntacticPreflight at admitted
  cases result : sourcePreflight limits program with
  | error diagnostic =>
      simp only [result, Except.map] at admitted
      cases admitted
  | ok sizes => exact ⟨sizes, rfl⟩

theorem resolveWithLimits_mapDeclarationBodies
    (limits : Limits) (transform : List Statement → List Statement)
    (program : Program) (scope : Nat) (name : String)
    (arguments : List ResultType) (span : SourceSpan := {})
    (sourceAdmitted : syntacticPreflight limits program = .ok ())
    (mappedAdmitted : syntacticPreflight limits (mapDeclarationBodies transform program) = .ok ()) :
    resolveWithLimits limits (mapDeclarationBodies transform program) scope name arguments span =
      (resolveWithLimits limits program scope name arguments span).map fun declaration =>
        {declaration with body := transform declaration.body} := by
  rcases sourcePreflight_result_of_admitted limits program sourceAdmitted with
    ⟨sourceSizes, sourceResult⟩
  rcases sourcePreflight_result_of_admitted limits (mapDeclarationBodies transform program) mappedAdmitted with
    ⟨mappedSizes, mappedResult⟩
  have hresolve := resolveUnchecked_mapDeclarationBodies transform program scope name arguments span
  change resolveWithLimits limits (mapDeclarationBodies transform program) scope name arguments span =
    (resolveWithLimits limits program scope name arguments span).map (mapDeclarationBody transform)
  unfold resolveWithLimits
  rw [sourceResult, mappedResult]
  cases hspan : spanMetadata span with
  | error diagnostic =>
      simp [Except.map, Except.bind,
        Bind.bind, Functor.discard, Functor.mapConst]
  | ok spanValue =>
      cases hname : textMetadata name with
      | error diagnostic =>
          simp [Except.map, Except.bind,
            Bind.bind, Functor.discard, Functor.mapConst]
      | ok nameValue =>
          by_cases harguments : limits.maxParameters < arguments.length
          · cases hresource : resource span "call arguments" with
            | error diagnostic =>
                simp [harguments, Except.map, Except.bind,
                  Bind.bind, Functor.discard, Functor.mapConst]
            | ok _ =>
                simp [harguments, hresolve, mapDeclarationBody, Except.map, Except.bind,
                  Bind.bind, Functor.discard,
                  Functor.mapConst]
          · simp [harguments, hresolve, mapDeclarationBody,
              Except.map, Except.bind, Bind.bind,
              Functor.discard, Functor.mapConst]

def Internal.lookup (program : Program) (id : DeclarationId) (span : SourceSpan) : Except Diagnostic Declaration :=
  match program.declarations.find? (·.id == id) with
  | some declaration => pure declaration
  | none => fail span "unknown helper declaration identity"

end Noctium.Helpers
