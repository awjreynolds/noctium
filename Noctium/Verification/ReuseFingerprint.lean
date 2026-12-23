import Noctium.Verification.ReuseAccess

/-! A composite type fingerprint spells out the type and every declaration it
reaches, so two types with one fingerprint have one layout. -/
namespace Noctium.Verification.ReuseFingerprint

open Noctium.Types

open_composite encodeNat encodeText encodeScalar encodeType encodeField encodeStruct encodeVariant
  encodeEnum stringLt collectClosure reachableEnvironment declarationReferences declarationIds
  findStruct findEnum referencesOfFields layoutType checkLayout validateDeclarations
  CompositeEnv.canonicalEncoding

/-! ### Reading an encoding back -/

/-- `encode` is a prefix code up to `view`: whatever follows, the encoding shows
where it stops and what it encoded. -/
def Code (encode : α → String) (view : α → β) : Prop :=
  ∀ (first second : α) (rest others : List Char),
    (encode first).toList ++ rest = (encode second).toList ++ others →
      view first = view second ∧ rest = others

private theorem split_at {stop : Char} : ∀ {first second rest others : List Char},
    stop ∉ first → stop ∉ second → first ++ stop :: rest = second ++ stop :: others →
      first = second ∧ rest = others
  | [], [], _, _, _, _, same => ⟨rfl, by simpa using same⟩
  | [], head :: _, _, _, _, clear, same => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at same
    exact absurd (by simp [same.1]) clear
  | head :: _, [], _, _, clear, _, same => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at same
    exact absurd (by simp [same.1]) clear
  | head :: first, other :: second, _, _, left, right, same => by
    simp only [List.cons_append, List.cons.injEq] at same
    obtain ⟨equal, tail⟩ := split_at (fun member => left (List.mem_cons_of_mem _ member))
      (fun member => right (List.mem_cons_of_mem _ member)) same.2
    exact ⟨by rw [same.1, equal], tail⟩

private theorem digits_clear (number : Nat) {stop : Char} (plain : stop.isDigit = false) :
    stop ∉ (toString number).toList := by
  intro member
  have digit : stop.isDigit = true := by
    rw [Nat.toString_eq_repr, Nat.toList_repr] at member
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) member
  rw [plain] at digit
  cases digit

private theorem digits_injective {first second : Nat}
    (same : (toString first).toList = (toString second).toList) : first = second := by
  have equal : first.repr = second.repr := by
    simpa [Nat.toString_eq_repr] using String.toList_inj.mp same
  have read := congrArg String.toNat? equal
  simpa [Nat.toNat?_repr] using read

theorem nat_code : Code encodeNat id := by
  intro first second rest others same
  have shape : ∀ number, (encodeNat number).toList = (toString number).toList ++ [';'] := by
    intro number
    simp [encodeNat, String.toList_append]
    rfl
  rw [shape, shape, List.append_assoc, List.append_assoc] at same
  obtain ⟨digits, tail⟩ := split_at (digits_clear _ (by decide)) (digits_clear _ (by decide)) same
  exact ⟨digits_injective digits, tail⟩

private theorem text_shape (text : String) : (encodeText text).toList =
    (toString text.length).toList ++ ':' :: text.toList := by
  simp [encodeText, String.toList_append]
  rfl

theorem text_code : Code encodeText id := by
  intro first second rest others same
  rw [text_shape, text_shape, List.append_assoc, List.append_assoc] at same
  obtain ⟨digits, tail⟩ := split_at (digits_clear _ (by decide)) (digits_clear _ (by decide)) same
  have length : first.toList.length = second.toList.length := by
    rw [String.length_toList, String.length_toList]
    exact digits_injective digits
  obtain ⟨text, tail⟩ := List.append_inj tail length
  exact ⟨String.toList_inj.mp text, tail⟩

/-- Encodings of two lists with equal length line up item by item. -/
theorem list_code {encode : α → String} {view : α → β} :
    ∀ {first second : List α} {rest others : List Char}, first.length = second.length →
      (∀ item ∈ first, ∀ other rest others,
        (encode item).toList ++ rest = (encode other).toList ++ others →
          view item = view other ∧ rest = others) →
      (first.map encode).flatMap String.toList ++ rest =
        (second.map encode).flatMap String.toList ++ others →
      first.map view = second.map view ∧ rest = others
  | [], [], _, _, _, _, same => ⟨rfl, by simpa using same⟩
  | item :: first, other :: second, _, _, length, code, same => by
    simp only [List.map_cons, List.flatMap_cons, List.append_assoc] at same
    obtain ⟨head, tail⟩ := code item (by simp) _ _ _ same
    obtain ⟨equal, last⟩ := list_code (by simpa using length)
      (fun item member => code item (List.mem_cons_of_mem _ member)) tail
    exact ⟨by rw [List.map_cons, List.map_cons, head, equal], last⟩

private theorem sourceName_injective : ∀ first second : Foreign.Kind,
    first.sourceName = second.sourceName → first = second := by
  intro first second
  rcases first with curve | curve | curve <;> rcases second with other | other | other <;>
    cases curve <;> cases other <;> decide

theorem scalar_code : Code encodeScalar id := by
  intro first second rest others same
  cases first <;> cases second <;>
    simp [encodeScalar, String.toList_append] at same ⊢
  case uint.uint | bytes.bytes => exact nat_code _ _ _ _ same
  case foreign.foreign first second =>
    obtain ⟨name, tail⟩ := text_code first.sourceName second.sourceName rest others
      (by simpa [text_shape] using same)
    exact ⟨sourceName_injective _ _ name, tail⟩
  all_goals exact same

theorem type_code : Code encodeType id := by
  intro first
  induction first using CompositeType.rec (motive_2 := fun items => ∀ item ∈ items,
      ∀ second rest others, (encodeType item).toList ++ rest =
        (encodeType second).toList ++ others → id item = id second ∧ rest = others) with
  | unit =>
    intro second rest others same
    cases second <;> simp [encodeType, String.toList_append] at same ⊢
    exact same
  | scalar ty =>
    intro second rest others same
    cases second <;> simp [encodeType, String.toList_append] at same ⊢
    exact scalar_code _ _ _ _ same
  | tuple items ih =>
    intro second rest others same
    cases second <;> simp [encodeType, String.toList_append] at same ⊢
    rename_i others'
    obtain ⟨length, tail⟩ := nat_code _ _ _ _ same
    simp only [List.cons.injEq, true_and] at tail
    obtain ⟨equal, last⟩ := list_code length ih tail
    exact ⟨by simpa using equal, by simpa using last⟩
  | «structure» name =>
    intro second rest others same
    cases second <;> simp [encodeType, String.toList_append] at same ⊢
    exact text_code _ _ _ _ same
  | enumeration name =>
    intro second rest others same
    cases second <;> simp [encodeType, String.toList_append] at same ⊢
    exact text_code _ _ _ _ same
  | vector length element ih =>
    intro second rest others same
    cases second <;> simp [encodeType, String.toList_append] at same ⊢
    obtain ⟨equal, tail⟩ := nat_code _ _ _ _ same
    obtain ⟨item, last⟩ := ih _ _ _ tail
    exact ⟨⟨equal, item⟩, last⟩
  | bytes length =>
    intro second rest others same
    cases second <;> simp [encodeType, String.toList_append] at same ⊢
    exact nat_code _ _ _ _ same
  | nil => rename_i member _ _ _ _; cases member
  | cons head tail first ih =>
    rename_i member _ _ _ same
    rcases List.mem_cons.mp member with rfl | inside
    · exact first _ _ _ same
    · exact ih _ inside _ _ _ same

/-- A field without its source span. -/
def fieldView (field : Field) : String × CompositeType := (field.name, field.type)

/-- A structure without source spans. -/
def structView (declaration : StructDecl) : String × List (String × CompositeType) :=
  (declaration.id, declaration.fields.map fieldView)

/-- A variant without source spans. -/
def variantView (variant : VariantDecl) : String × List (String × CompositeType) :=
  (variant.name, variant.fields.map fieldView)

/-- An enumeration without source spans. -/
def enumView (declaration : EnumDecl) :
    String × List (String × List (String × CompositeType)) :=
  (declaration.id, declaration.variants.map variantView)

theorem field_code : Code encodeField fieldView := by
  intro first second rest others same
  simp [encodeField, String.toList_append] at same
  obtain ⟨name, tail⟩ := text_code _ _ _ _ same
  obtain ⟨type, last⟩ := type_code _ _ _ _ tail
  exact ⟨Prod.ext name type, last⟩

theorem struct_code : Code encodeStruct structView := by
  intro first second rest others same
  simp [encodeStruct, String.toList_append] at same
  obtain ⟨name, tail⟩ := text_code _ _ _ _ same
  obtain ⟨length, tail⟩ := nat_code _ _ _ _ tail
  obtain ⟨fields, last⟩ := list_code length (fun item _ => field_code item) tail
  exact ⟨Prod.ext name fields, last⟩

theorem variant_code : Code encodeVariant variantView := by
  intro first second rest others same
  simp [encodeVariant, String.toList_append] at same
  obtain ⟨name, tail⟩ := text_code _ _ _ _ same
  obtain ⟨length, tail⟩ := nat_code _ _ _ _ tail
  obtain ⟨fields, last⟩ := list_code length (fun item _ => field_code item) tail
  exact ⟨Prod.ext name fields, last⟩

theorem enum_code : Code encodeEnum enumView := by
  intro first second rest others same
  simp [encodeEnum, String.toList_append] at same
  obtain ⟨name, tail⟩ := text_code _ _ _ _ same
  obtain ⟨length, tail⟩ := nat_code _ _ _ _ tail
  obtain ⟨variants, last⟩ := list_code length (fun item _ => variant_code item) tail
  exact ⟨Prod.ext name variants, last⟩

/-- One fingerprint fixes the type and the reachable declarations up to order
and source spans. -/
theorem fingerprint_parts {left right : CompositeEnv} {first second : CompositeType}
    (same : first.fingerprint left = second.fingerprint right) :
    first = second ∧
      ((left.reachable first).structures.map structView).Perm
        ((right.reachable second).structures.map structView) ∧
      ((left.reachable first).enumerations.map enumView).Perm
        ((right.reachable second).enumerations.map enumView) := by
  have spelled := congrArg String.toList same
  simp only [CompositeType.fingerprint, CompositeEnv.canonicalEncoding, Id.run, pure,
    String.toList_append, List.append_assoc] at spelled
  have opened := List.append_cancel_left spelled
  obtain ⟨type, tail⟩ := type_code _ _ _ _ opened
  have opened := List.append_cancel_left tail
  obtain ⟨count, tail⟩ := nat_code _ _ _ _ opened
  simp only [String.toList_join] at tail
  obtain ⟨structures, tail⟩ := list_code count (fun item _ => struct_code item) tail
  obtain ⟨count, tail⟩ := nat_code _ _ _ _ tail
  have tail := congrArg (· ++ ([] : List Char)) tail
  obtain ⟨enumerations, _⟩ := list_code count (fun item _ => enum_code item) tail
  refine ⟨type, ?_, ?_⟩
  · exact (((List.mergeSort_perm _ _).map structView).symm.trans (.of_eq structures)).trans
      ((List.mergeSort_perm _ _).map structView)
  · exact (((List.mergeSort_perm _ _).map enumView).symm.trans (.of_eq enumerations)).trans
      ((List.mergeSort_perm _ _).map enumView)

/-! ### Reachable declarations are closed under references -/

section Closure

variable {environment : CompositeEnv}

/-- References still to be followed from declarations not yet seen. -/
private def remaining (environment : CompositeEnv) (seen : List DeclId) : Nat :=
  (((declarationIds environment).filter fun id => !seen.contains id).map
    fun id => (declarationReferences environment id).length).sum

private theorem undeclared {id : DeclId} (absent : id ∉ declarationIds environment) :
    declarationReferences environment id = [] := by
  simp only [declarationIds, List.mem_append, List.mem_map, not_or, not_exists, not_and] at absent
  have noStruct : findStruct environment id = none := by
    unfold findStruct
    exact List.find?_eq_none.mpr fun item member => by simpa using absent.1 item member
  have noEnum : findEnum environment id = none := by
    unfold findEnum
    exact List.find?_eq_none.mpr fun item member => by simpa using absent.2 item member
  simp [declarationReferences, noStruct, noEnum]

private theorem sum_visit (cost : DeclId → Nat) (id : DeclId) (seen : List DeclId)
    (unseen : id ∉ seen) : ∀ ids : List DeclId, id ∈ ids →
      ((ids.filter fun other => !(id :: seen).contains other).map cost).sum + cost id ≤
        ((ids.filter fun other => !seen.contains other).map cost).sum := by
  have less : ∀ ids : List DeclId,
      ((ids.filter fun other => !(id :: seen).contains other).map cost).sum ≤
        ((ids.filter fun other => !seen.contains other).map cost).sum := by
    intro ids
    induction ids with
    | nil => simp
    | cons head tail ih =>
      by_cases same : head = id
      · subst same
        simp [unseen] at ih ⊢
        omega
      · by_cases old : head ∈ seen <;> simp [same, old] at ih ⊢ <;> omega
  intro ids member
  induction ids with
  | nil => cases member
  | cons head tail ih =>
    by_cases same : head = id
    · subst same
      have rest := less tail
      simp [unseen] at rest ⊢
      omega
    · have rest := ih ((List.mem_cons.mp member).resolve_left (Ne.symm same))
      by_cases old : head ∈ seen <;> simp [same, old] at rest ⊢ <;> omega

/-- With enough fuel the collected set holds everything pending and every
reference of everything it holds. -/
private theorem collect_closed : ∀ (fuel : Nat) (pending seen : List DeclId),
    pending.length + remaining environment seen < fuel →
    (∀ id ∈ seen, ∀ reference ∈ declarationReferences environment id,
      reference ∈ seen ∨ reference ∈ pending) →
    let found := collectClosure environment fuel pending seen
    (∀ id, id ∈ seen ∨ id ∈ pending → id ∈ found) ∧
      ∀ id ∈ found, ∀ reference ∈ declarationReferences environment id, reference ∈ found
  | 0, _, _, enough, _ => by omega
  | fuel + 1, [], seen, _, closed => by
    simp only [collectClosure]
    exact ⟨by simp, fun id member reference inside =>
      (closed id member reference inside).resolve_right List.not_mem_nil⟩
  | fuel + 1, id :: rest, seen, enough, closed => by
    simp only [collectClosure]
    split
    · next old =>
      have here : id ∈ seen := by simpa using old
      obtain ⟨holds, final⟩ := collect_closed fuel rest seen
        (by simp only [List.length_cons] at enough; omega)
        fun other member reference inside => by
          rcases closed other member reference inside with known | waiting
          · exact .inl known
          · rcases List.mem_cons.mp waiting with rfl | later
            · exact .inl here
            · exact .inr later
      refine ⟨fun other member => holds other ?_, final⟩
      rcases member with known | waiting
      · exact .inl known
      · rcases List.mem_cons.mp waiting with rfl | later
        · exact .inl here
        · exact .inr later
    · next new =>
      have unseen : id ∉ seen := by simpa using new
      let fresh := (declarationReferences environment id).filter fun reference =>
        !seen.contains reference && !rest.contains reference
      have cost : remaining environment (id :: seen) +
          (declarationReferences environment id).length ≤ remaining environment seen := by
        by_cases declared : id ∈ declarationIds environment
        · exact sum_visit (fun id => (declarationReferences environment id).length) id seen unseen
            _ declared
        · rw [undeclared declared]
          have same : remaining environment (id :: seen) = remaining environment seen := by
            unfold remaining
            congr 2
            refine List.filter_congr fun other member => ?_
            have different : other ≠ id := fun equal => declared (equal ▸ member)
            simp [different]
          simp [same]
      have few : fresh.length ≤ (declarationReferences environment id).length :=
        List.length_filter_le _ _
      obtain ⟨holds, final⟩ := collect_closed fuel (rest ++ fresh) (id :: seen)
        (by simp only [List.length_cons, List.length_append] at enough ⊢; omega)
        fun other member reference inside => by
          by_cases known : reference ∈ id :: seen
          · exact .inl known
          · refine .inr (List.mem_append.mpr ?_)
            by_cases waiting : reference ∈ rest
            · exact .inl waiting
            · refine .inr ?_
              simp only [List.mem_cons, not_or] at known
              rcases List.mem_cons.mp member with rfl | old
              · exact List.mem_filter.mpr ⟨inside, by simp [known.2, waiting]⟩
              · rcases closed other old reference inside with there | later
                · exact absurd there known.2
                · rcases List.mem_cons.mp later with same | later
                  · exact absurd same known.1
                  · exact absurd later waiting
      refine ⟨fun other member => holds other ?_, final⟩
      rcases member with known | waiting
      · exact .inl (List.mem_cons_of_mem _ known)
      · rcases List.mem_cons.mp waiting with rfl | later
        · exact .inl (by simp)
        · exact .inr (List.mem_append_left _ later)

/-- Everything a type reaches. -/
theorem reachable_closed (environment : CompositeEnv) (type : CompositeType) :
    ∃ found : List DeclId, (∀ id ∈ type.referencedIds, id ∈ found) ∧
      (∀ id ∈ found, ∀ reference ∈ declarationReferences environment id, reference ∈ found) ∧
      (environment.reachable type).structures =
        environment.structures.filter (fun declaration => found.contains declaration.id) ∧
      (environment.reachable type).enumerations =
        environment.enumerations.filter (fun declaration => found.contains declaration.id) := by
  have total : ∀ (ids : List DeclId) (start : Nat),
      ids.foldl (fun count id => count + (declarationReferences environment id).length) start =
        start + (ids.map fun id => (declarationReferences environment id).length).sum := by
    intro ids
    induction ids with
    | nil => simp
    | cons head tail ih => intro start; simp [ih, Nat.add_assoc]
  let roots := type.referencedIds.eraseDups
  let edges := (declarationIds environment).foldl
    (fun count id => count + (declarationReferences environment id).length) roots.length
  obtain ⟨holds, closed⟩ := collect_closed (environment := environment)
    (edges + roots.length + 1) roots [] (by
      have start : remaining environment [] =
          ((declarationIds environment).map fun id =>
            (declarationReferences environment id).length).sum := by
        simp only [remaining]
        rw [List.filter_eq_self.mpr (by simp)]
      have counted := total (declarationIds environment) roots.length
      rw [start]
      show _ < (declarationIds environment).foldl _ _ + _ + 1
      rw [counted]
      omega) (by simp)
  exact ⟨_, fun id member => holds id (.inr (List.mem_eraseDups.mpr member)), closed, rfl, rfl⟩

end Closure

/-! ### One fingerprint has one layout -/

private theorem find_unique {key : α → String} : ∀ {items : List α}, (items.map key).Nodup →
    ∀ item ∈ items, items.find? (key · == key item) = some item
  | head :: tail, nodup, item, member => by
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp member with rfl | inside
    · simp
    · have different : key head ≠ key item := fun equal =>
        nodup.1 (equal ▸ List.mem_map_of_mem inside)
      rw [List.find?_cons, beq_false_of_ne different]
      exact find_unique nodup.2 item inside

/-- Lookups agree up to source spans on every name both sides reach. -/
private theorem find_agrees {key : α → String} {view : α → β}
    (named : ∀ first second, view first = view second → key first = key second)
    {left right : List α} (one : (left.map key).Nodup) (two : (right.map key).Nodup)
    {first second : List String}
    (same : ((left.filter fun item => first.contains (key item)).map view).Perm
      ((right.filter fun item => second.contains (key item)).map view))
    {name : String} (inFirst : name ∈ first) (inSecond : name ∈ second) :
    (left.find? (key · == name)).map view = (right.find? (key · == name)).map view := by
  have cross : ∀ {left right : List α} {first second : List String}, (right.map key).Nodup →
      (∀ shown, shown ∈ (left.filter fun item => first.contains (key item)).map view →
        shown ∈ (right.filter fun item => second.contains (key item)).map view) →
      name ∈ first → ∀ item, left.find? (key · == name) = some item →
        ∃ other, right.find? (key · == name) = some other ∧ view item = view other := by
    intro left right first second unique inside reached item found
    have here : key item = name := by simpa using List.find?_some found
    obtain ⟨other, member, equal⟩ := List.mem_map.mp (inside (view item)
      (List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_of_find?_eq_some found, by
        simpa [here] using reached⟩)))
    have there : key other = name := (named _ _ equal).trans here
    exact ⟨other, there ▸ find_unique unique other (List.mem_filter.mp member).1, equal.symm⟩
  cases found : left.find? (key · == name) with
  | some item =>
    obtain ⟨other, there, equal⟩ := cross two (fun _ => same.mem_iff.mp) inFirst item found
    rw [there]
    simp [equal]
  | none =>
    cases other : right.find? (key · == name) with
    | none => rfl
    | some item =>
      obtain ⟨_, there, _⟩ := cross one (fun _ => same.mem_iff.mpr) inSecond item other
      rw [found] at there
      cases there

theorem bind_ok {first : Except ε α} {next : α → Except ε β} {value : β} :
    (first >>= next) = .ok value ↔ ∃ item, first = .ok item ∧ next item = .ok value := by
  cases first <;> simp [bind, Except.bind]

private theorem map_ok {first : Except ε α} {next : α → β} {value : β} :
    next <$> first = .ok value ↔ ∃ item, first = .ok item ∧ next item = value := by
  cases first <;> simp [Functor.map, Except.map]

private theorem mapM_same {view : α → β} {left right : α → Except ε γ} :
    ∀ {first second : List α} {one two : List γ}, first.map view = second.map view →
      (∀ item ∈ first, ∀ other ∈ second, view item = view other → ∀ a b,
        left item = .ok a → right other = .ok b → a = b) →
      first.mapM left = .ok one → second.mapM right = .ok two → one = two
  | [], [], _, _, _, _, start, finish => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at start finish
    rw [← start, ← finish]
  | [], _ :: _, _, _, same, _, _, _ => by simp at same
  | _ :: _, [], _, _, same, _, _, _ => by simp at same
  | item :: first, other :: second, _, _, same, each, start, finish => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at same
    rw [List.mapM_cons] at start finish
    obtain ⟨a, head, start⟩ := bind_ok.mp start
    obtain ⟨as, tail, start⟩ := bind_ok.mp start
    obtain ⟨b, otherHead, finish⟩ := bind_ok.mp finish
    obtain ⟨bs, otherTail, finish⟩ := bind_ok.mp finish
    cases Except.ok.inj start
    cases Except.ok.inj finish
    rw [each item (by simp) other (by simp) same.1 a b head otherHead,
      mapM_same same.2 (fun item inside other member => each item (List.mem_cons_of_mem _ inside)
        other (List.mem_cons_of_mem _ member)) tail otherTail]

/-- Two environments agree on every declaration in `reached`, which holds every
name those declarations refer to. -/
structure Agrees (reached : DeclId → Prop) (left right : CompositeEnv) : Prop where
  structures : ∀ id, reached id →
    (findStruct left id).map structView = (findStruct right id).map structView
  enumerations : ∀ id, reached id →
    (findEnum left id).map enumView = (findEnum right id).map enumView
  fields : ∀ id declaration, reached id → findStruct left id = some declaration →
    ∀ field ∈ declaration.fields, ∀ reference ∈ field.type.referencedIds, reached reference
  payloads : ∀ id declaration, reached id → findEnum left id = some declaration →
    ∀ variant ∈ declaration.variants, ∀ field ∈ variant.fields,
      ∀ reference ∈ field.type.referencedIds, reached reference

theorem layout_same {limits : Limits} {left right : CompositeEnv} {reached : DeclId → Prop}
    (agrees : Agrees reached left right) : ∀ (fuel : Nat) (type : CompositeType)
      (stack others : List DeclId) (span place : SourceSpan) (first second : Layout),
      (∀ id ∈ type.referencedIds, reached id) →
      layoutType fuel limits left stack span type = .ok first →
      layoutType fuel limits right others place type = .ok second → first = second := by
  intro fuel
  induction fuel with
  | zero =>
    intro type stack others span place first second _ start
    simp [layoutType] at start
  | succ fuel ih =>
    have fields_same : ∀ {items others : List Field} {stack stack' : List DeclId}
        {one two : List (String × Layout)}, items.map fieldView = others.map fieldView →
        (∀ field ∈ items, ∀ id ∈ field.type.referencedIds, reached id) →
        items.mapM (fun field => do
          return (field.name, ← layoutType fuel limits left stack field.span field.type)) =
            .ok one →
        others.mapM (fun field => do
          return (field.name, ← layoutType fuel limits right stack' field.span field.type)) =
            .ok two → one = two := by
      intro items others stack stack' one two same known start finish
      refine mapM_same same (fun item member other _ equal a b run again => ?_) start finish
      obtain ⟨first, head, a_eq⟩ := bind_ok.mp run
      obtain ⟨second, tail, b_eq⟩ := bind_ok.mp again
      cases Except.ok.inj a_eq
      cases Except.ok.inj b_eq
      simp only [fieldView, Prod.mk.injEq] at equal
      rw [← equal.2] at tail
      rw [equal.1, ih _ _ _ _ _ _ _ (known item member) head tail]
    intro type stack others span place first second known start finish
    cases type with
    | unit =>
      simp only [layoutType] at start finish
      exact Except.ok.inj (start.symm.trans finish)
    | scalar ty =>
      simp only [layoutType] at start finish
      split at start
      · next curve =>
        rw [ite_eq_left curve] at finish
        exact Except.ok.inj (start.symm.trans finish)
      next curve =>
      rw [ite_eq_right curve] at finish
      split at start
      · next hidden =>
        rw [ite_eq_left hidden] at finish
        exact Except.ok.inj (start.symm.trans finish)
      next hidden =>
      rw [ite_eq_right hidden] at finish
      split at start
      · next valid =>
        rw [valid] at finish
        split at start
        · next leaf held =>
          rw [held] at finish
          exact Except.ok.inj (start.symm.trans finish)
        · cases start
      · cases start
    | tuple items =>
      simp only [layoutType] at start finish
      obtain ⟨one, head, rfl⟩ := map_ok.mp start
      obtain ⟨two, tail, rfl⟩ := map_ok.mp finish
      rw [mapM_same (view := id) rfl (fun item member other _ equal a b run again => by
        cases (show item = other from equal)
        exact ih _ _ _ _ _ _ _ (fun id inside => known id (by
          simp only [CompositeType.referencedIds]
          exact List.mem_flatMap.mpr ⟨item, member, inside⟩)) run again) head tail]
    | «structure» id =>
      simp only [layoutType] at start finish
      split at start
      · cases start
      split at finish
      · cases finish
      have here : reached id := known id (by simp [CompositeType.referencedIds])
      have same := agrees.structures id here
      cases found : findStruct left id with
      | none => simp [found] at start
      | some declaration =>
        cases there : findStruct right id with
        | none => simp [there] at finish
        | some other =>
          simp only [found, there] at start finish same
          obtain ⟨one, head, start⟩ := bind_ok.mp start
          obtain ⟨two, tail, finish⟩ := bind_ok.mp finish
          cases Except.ok.inj start
          cases Except.ok.inj finish
          have equal := congrArg Prod.snd (Option.some.inj same)
          rw [fields_same equal (agrees.fields id declaration here found) head tail]
    | enumeration id =>
      simp only [layoutType] at start finish
      split at start
      · cases start
      split at finish
      · cases finish
      have here : reached id := known id (by simp [CompositeType.referencedIds])
      have same := agrees.enumerations id here
      cases found : findEnum left id with
      | none => simp [found] at start
      | some declaration =>
        cases there : findEnum right id with
        | none => simp [there] at finish
        | some other =>
          simp only [found, there] at start finish same
          split at start
          · cases start
          split at finish
          · cases finish
          obtain ⟨one, head, start⟩ := bind_ok.mp start
          obtain ⟨two, tail, finish⟩ := bind_ok.mp finish
          have equal := congrArg Prod.snd (Option.some.inj same)
          have length : declaration.variants.length = other.variants.length := by
            simpa [enumView] using congrArg List.length equal
          have variants : one = two := by
            refine mapM_same equal (fun variant member place _ equal a b run again => ?_) head tail
            obtain ⟨fields, inner, a_eq⟩ := bind_ok.mp run
            obtain ⟨others, outer, b_eq⟩ := bind_ok.mp again
            cases Except.ok.inj a_eq
            cases Except.ok.inj b_eq
            simp only [variantView, Prod.mk.injEq] at equal
            rw [equal.1, fields_same equal.2
              (agrees.payloads id declaration here found variant member) inner outer]
          subst variants
          rw [length] at start
          split at start
          · next valid =>
            rw [valid] at finish
            exact Except.ok.inj (start.symm.trans finish)
          · cases start
    | vector length element =>
      simp only [layoutType] at start finish
      split at start
      · cases start
      next small =>
      rw [ite_eq_right small] at finish
      obtain ⟨one, head, start⟩ := bind_ok.mp start
      obtain ⟨two, tail, finish⟩ := bind_ok.mp finish
      cases Except.ok.inj start
      cases Except.ok.inj finish
      rw [ih _ _ _ _ _ _ _ (by simpa [CompositeType.referencedIds] using known) head tail]
    | bytes length =>
      simp only [layoutType] at start finish
      split at start
      · cases start
      next small =>
      rw [ite_eq_right small] at finish
      exact Except.ok.inj (start.symm.trans finish)

/-- A loop that records each name and refuses a repeated one. -/
private theorem loop_fresh {key : α → DeclId}
    {step : α → List DeclId → Except ε (ForInStep (List DeclId))}
    (each : ∀ item seen result, step item seen = .ok result →
      result = .yield (key item :: seen) ∧ key item ∉ seen) :
    ∀ (items : List α) (seen final : List DeclId), forIn items seen step = .ok final →
      final = (items.map key).reverse ++ seen ∧ (seen.Nodup → final.Nodup)
  | [], seen, final, run => by
    cases Except.ok.inj run
    simp
  | item :: rest, seen, final, run => by
    rw [List.forIn_cons] at run
    obtain ⟨result, head, run⟩ := bind_ok.mp run
    obtain ⟨rfl, new⟩ := each item seen result head
    obtain ⟨shape, nodup⟩ := loop_fresh each rest (key item :: seen) final run
    exact ⟨by simp [shape], fun clean => nodup (List.nodup_cons.mpr ⟨new, clean⟩)⟩

private theorem refused {condition : Prop} [Decidable condition] {error : ε}
    {next : PUnit → Except ε β} {value : β}
    (run : (if condition then (throw error : Except ε PUnit) >>= next else next ⟨⟩) = .ok value) :
    ¬ condition ∧ next ⟨⟩ = .ok value := by
  split at run
  · cases run
  · next clear => exact ⟨clear, run⟩

/-- A required check passed, so the rest ran. -/
theorem required {condition : Prop} [Decidable condition] {error : ε}
    {next : PUnit → Except ε β} {value : β}
    (run : (if condition then next ⟨⟩ else (throw error : Except ε PUnit) >>= next) = .ok value) :
    next ⟨⟩ = .ok value := by
  split at run
  · exact run
  · cases run

private theorem declarations_distinct {limits : Limits} {environment checked : CompositeEnv}
    (accepted : validateDeclarations limits environment = .ok checked) :
    checked = environment ∧ (declarationIds environment).Nodup := by
  unfold validateDeclarations at accepted
  have accepted := (refused accepted).2
  have accepted := (refused accepted).2
  obtain ⟨structures, first, accepted⟩ := bind_ok.mp accepted
  obtain ⟨enumerations, second, accepted⟩ := bind_ok.mp accepted
  obtain ⟨_, _, accepted⟩ := bind_ok.mp accepted
  refine ⟨(Except.ok.inj accepted).symm, ?_⟩
  obtain ⟨rfl, clean⟩ := loop_fresh (key := StructDecl.id) (fun item seen result run => by
    obtain ⟨new, run⟩ := refused (required run)
    obtain ⟨_, _, run⟩ := bind_ok.mp run
    exact ⟨(Except.ok.inj run).symm, by simpa using new⟩) _ _ _ first
  obtain ⟨rfl, final⟩ := loop_fresh (key := EnumDecl.id) (fun item seen result run => by
    obtain ⟨new, run⟩ := refused (required run)
    have run := (refused run).2
    refine ⟨?_, by simpa using new⟩
    dsimp only at run
    split at run
    · cases run
    · obtain ⟨_, _, run⟩ := bind_ok.mp run
      exact (Except.ok.inj run).symm) _ _ _ second
  have nodup := final (clean List.nodup_nil)
  unfold declarationIds
  rw [List.append_nil, ← List.reverse_append] at nodup
  exact (List.reverse_perm _).nodup_iff.mp nodup

private theorem checked_parts {environment : CompositeEnv} {type : CompositeType}
    {checked : CheckedLayout defaultLimits}
    (accepted : checkedExpansion defaultLimits environment type = .ok checked) :
    (declarationIds environment).Nodup ∧ ∃ fuel, fuel = defaultLimits.maxLayoutNodes +
      defaultLimits.maxDeclarations + 1 ∧
      layoutType fuel defaultLimits environment [] {} type = .ok checked.value := by
  unfold checkedExpansion at accepted
  obtain ⟨symbolic, layout, accepted⟩ := bind_ok.mp accepted
  have value : checked.value = symbolic.value := by
    split at accepted
    · split at accepted
      · cases Except.ok.inj accepted
        rfl
      · cases accepted
    · cases accepted
  unfold checkLayout at layout
  obtain ⟨validated, valid, layout⟩ := bind_ok.mp layout
  obtain ⟨measured, _, layout⟩ := bind_ok.mp layout
  obtain ⟨result, run, layout⟩ := bind_ok.mp layout
  have same : symbolic.value = result := by
    split at layout
    · split at layout
      · split at layout
        · cases Except.ok.inj layout
          rfl
        · cases layout
      · cases layout
    · cases layout
  unfold CompositeEnv.validate at valid
  obtain ⟨limits, _, valid⟩ := bind_ok.mp valid
  obtain ⟨declared, distinct, valid⟩ := bind_ok.mp valid
  obtain ⟨_, _, valid⟩ := bind_ok.mp valid
  cases Except.ok.inj valid
  obtain ⟨rfl, nodup⟩ := declarations_distinct distinct
  exact ⟨nodup, _, rfl, by rw [value, same]; exact run⟩

private theorem references_view {first second : List Field}
    (same : first.map fieldView = second.map fieldView) :
    referencesOfFields first = referencesOfFields second := by
  have shape : ∀ fields : List Field, referencesOfFields fields =
      (fields.map fieldView).flatMap fun field => field.2.referencedIds := by
    intro fields
    rw [List.flatMap_map]
    rfl
  rw [shape, shape, same]

private theorem payloads_view {first second : List VariantDecl}
    (same : first.map variantView = second.map variantView) :
    (first.flatMap (·.fields)).map fieldView = (second.flatMap (·.fields)).map fieldView := by
  have shape : ∀ variants : List VariantDecl, (variants.flatMap (·.fields)).map fieldView =
      (variants.map variantView).flatMap (·.2) := by
    intro variants
    rw [List.flatMap_map, List.map_flatMap]
    rfl
  rw [shape, shape, same]

private theorem struct_references {environment : CompositeEnv} {id : DeclId}
    {declaration : StructDecl} (found : findStruct environment id = some declaration) :
    declarationReferences environment id = referencesOfFields declaration.fields := by
  simp [declarationReferences, found]

private theorem enum_references {environment : CompositeEnv} {id : DeclId}
    {declaration : EnumDecl} (distinct : (declarationIds environment).Nodup)
    (found : findEnum environment id = some declaration) :
    declarationReferences environment id =
      referencesOfFields (declaration.variants.flatMap (·.fields)) := by
  have none : findStruct environment id = none := by
    cases other : findStruct environment id with
    | none => rfl
    | some item =>
      have named : item.id = id := by simpa using List.find?_some other
      have same : declaration.id = id := by simpa using List.find?_some found
      exact absurd (named.trans same.symm) ((List.nodup_append.mp distinct).2.2 _
        (List.mem_map_of_mem (List.mem_of_find?_eq_some other)) _
        (List.mem_map_of_mem (List.mem_of_find?_eq_some found)))
  simp [declarationReferences, none, found]

private theorem referenced_fields {fields : List Field} {field : Field} (member : field ∈ fields)
    {reference : DeclId} (inside : reference ∈ field.type.referencedIds) :
    reference ∈ referencesOfFields fields :=
  List.mem_flatMap.mpr ⟨field, member, inside⟩

/-- Two checked types with one fingerprint have one layout. -/
theorem fingerprint_layout {left right : CompositeEnv} {first second : CompositeType}
    {one two : CheckedLayout defaultLimits}
    (same : first.fingerprint left = second.fingerprint right)
    (start : checkedExpansion defaultLimits left first = .ok one)
    (finish : checkedExpansion defaultLimits right second = .ok two) : one.value = two.value := by
  obtain ⟨rfl, structures, enumerations⟩ := fingerprint_parts same
  obtain ⟨leftNames, _, rfl, leftRun⟩ := checked_parts start
  obtain ⟨rightNames, _, rfl, rightRun⟩ := checked_parts finish
  obtain ⟨here, root, closed, leftStructures, leftEnumerations⟩ := reachable_closed left first
  obtain ⟨there, otherRoot, otherClosed, rightStructures, rightEnumerations⟩ :=
    reachable_closed right first
  rw [leftStructures, rightStructures] at structures
  rw [leftEnumerations, rightEnumerations] at enumerations
  have leftDistinct := leftNames
  have rightDistinct := rightNames
  unfold declarationIds at leftNames rightNames
  have structs : ∀ id, id ∈ here ∧ id ∈ there →
      (findStruct left id).map structView = (findStruct right id).map structView := fun id both =>
    find_agrees (key := StructDecl.id) (fun _ _ equal => congrArg Prod.fst equal)
      (List.nodup_append.mp leftNames).1 (List.nodup_append.mp rightNames).1 structures
      both.1 both.2
  have enums : ∀ id, id ∈ here ∧ id ∈ there →
      (findEnum left id).map enumView = (findEnum right id).map enumView := fun id both =>
    find_agrees (key := EnumDecl.id) (fun _ _ equal => congrArg Prod.fst equal)
      (List.nodup_append.mp leftNames).2.1 (List.nodup_append.mp rightNames).2.1 enumerations
      both.1 both.2
  refine layout_same (reached := fun id => id ∈ here ∧ id ∈ there) ⟨structs, enums, ?_, ?_⟩ _ _ _ _
    _ _ _ _ (fun id member => ⟨root id member, otherRoot id member⟩) leftRun rightRun
  · intro id declaration both found field member reference inside
    have equal := structs id both
    rw [found] at equal
    cases other : findStruct right id with
    | none => simp [other] at equal
    | some item =>
      simp only [other, Option.map_some, Option.some.injEq] at equal
      have known := referenced_fields member inside
      refine ⟨closed id both.1 _ (by rwa [struct_references found]),
        otherClosed id both.2 _ ?_⟩
      rw [struct_references other, ← references_view (congrArg Prod.snd equal)]
      exact known
  · intro id declaration both found variant holds field member reference inside
    have equal := enums id both
    rw [found] at equal
    cases other : findEnum right id with
    | none => simp [other] at equal
    | some item =>
      simp only [other, Option.map_some, Option.some.injEq] at equal
      have known := referenced_fields (List.mem_flatMap.mpr ⟨variant, holds, member⟩) inside
      refine ⟨closed id both.1 _ (by rwa [enum_references leftDistinct found]),
        otherClosed id both.2 _ ?_⟩
      rw [enum_references rightDistinct other,
        ← references_view (payloads_view (congrArg Prod.snd equal))]
      exact known

end Noctium.Verification.ReuseFingerprint
