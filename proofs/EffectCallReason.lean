import proofs.EffectCallWords

/-! Why the comparison refuses a circuit, by line and statement of the contract source. -/
namespace Noctium.EffectCall.Reason

open Verification NativeRelation
open OpenZeppelinPort.ConfidentialTokenNative
open Zkir (Constraint)

/-- What the comparison does not know. -/
inductive Cause where
  | circuitFile | callArguments | callResult | form | valueType | state | statement | fieldCount
  | unusedTime | constantCondition | nested | repeated | inside | missing | sameName | input
  | instruction | returned | inactive | extra | disclosure | source | address | plan
  deriving Repr, DecidableEq

/-- Every cause, in the order of its declaration. -/
def Cause.all : List Cause :=
  [.circuitFile, .callArguments, .callResult, .form, .valueType, .state, .statement, .fieldCount,
    .unusedTime, .constantCondition, .nested, .repeated, .inside, .missing, .sameName, .input,
    .instruction, .returned, .inactive, .extra, .disclosure, .source, .address, .plan]

theorem Cause.mem_all (cause : Cause) : cause ∈ Cause.all := by cases cause <;> decide

/-- Returns the sentence of a cause about the thing it names. -/
def Cause.text (thing : String) : Cause → String
  | .circuitFile => s!"the comparison cannot read the circuit file: {thing}"
  | .callArguments => "the comparison does not know calls with arguments from another contract"
  | .callResult => "the comparison knows only scalars as results for a calling contract"
  | .form => s!"the comparison does not know {thing}"
  | .valueType => s!"the comparison does not know values of type {thing}"
  | .state => s!"the comparison does not know {thing}"
  | .statement => s!"the comparison does not know this statement{thing}"
  | .fieldCount => s!"the comparison knows at most {thing} state fields"
  | .unusedTime => "no later statement uses the result of this time comparison"
  | .constantCondition => s!"the condition {thing} is a constant"
  | .nested => s!"{thing} is nested more than {fuel} levels deep"
  | .repeated => s!"the circuit computes {thing}, and the comparison follows only the first copy"
  | .inside => s!"the circuit computes {thing} only under the condition, and the comparison \
      knows that only when the whole value is a number or Bool"
  | .missing => s!"the circuit file has no matching computation of {thing}"
  | .sameName => s!"two values have the name {thing}"
  | .input => s!"the circuit file reads other values than {thing}"
  | .instruction => s!"the circuit file sends {thing} to the ledger"
  | .returned => "the circuit file returns other values"
  | .inactive => s!"the circuit computes {thing} also while the condition is false, and the \
      comparison does not know that this cannot fail"
  | .extra => s!"the circuit file also has {thing}, which no statement of the contract explains"
  | .disclosure => s!"the disclosure check refuses it: {thing}"
  | .source => s!"the source check refuses it: {thing}"
  | .address => "the comparison takes the address of the contract as given"
  | .plan => "the ledger plan file is not the plan that the compiler writes for this contract"

structure Reason where
  span : SourceSpan
  statement : String
  cause : Cause
  thing : String := ""
  /-- The group of this reason in a table over many entries. -/
  kind : String
  deriving Repr

/-- Returns code in quotes, cut after 60 characters. -/
private def quote (code : String) : String :=
  if code.length ≤ 60 then s!"`{code}`" else s!"`{code.take 59}…`"

/-- Returns the line, the statement and the cause. -/
def Reason.text (r : Reason) : String :=
  s!"line {r.span.line}, {quote r.statement}: {r.cause.text r.thing}"

private def quoted (e : Sigma Expr) : String := quote (say e)

private def oneField : Ty → _root_.Bool
  | .native | .bool | .uint _ => Bool.true
  | _ => Bool.false

/-- Returns why no circuit row can hold an expression of this form. -/
def refusedForm {ty : Ty} : Expr ty → Option String
  | .native n => if n < Field.modulus then none else some "native of an oversized literal"
  | .bool _ | .ref _ | .disclose .. | .letE .. | .assertE .. => none
  | .uint maximum _ => limited "uint" maximum
  | .bytes32Literal _ | .persistentHash32 _ | .persistentHashNative _ => none
  | .bytesField (length := length) _ _ =>
    if length = 32 then none else some s!"bytesField of {typeName (.bytes length)}"
  | .cast (source := source) target _ =>
    if oneField source && oneField target && target != .bool && source != .bool then
      match target with
      | .uint maximum => limited "cast" maximum
      | _ => none
    else some s!"cast from {typeName source} to {typeName target}"
  | .jubjubScalarFromNative _ | .jubjubScalarToNative _ | .jubjubMulGenerator _
  | .jubjubMul .. | .jubjubAdd .. | .jubjubNeg _ | .jubjubFromCoordinates .. => none
  | .jubjubCoordinate .. => none
  | .persistentHashVector32 es =>
    if 1 ≤ es.length ∧ es.length ≤ 32 then none
    else some s!"persistentHashVector32 of {es.length} values"
  | .persistentHashNativeVector es =>
    if es.length = 2 then none else some s!"persistentHashNativeVector of {es.length} values"
  | .toBytes32 (source := source) _ =>
    if source = .native then none else some s!"toBytes32 of {typeName source}"
  | .poseidon2 .. | .add .. | .boolXor .. | .boolOr .. | .boolAnd .. | .ult .. => none
  | .uadd (m := m) (n := n) _ _ => limited "add" (m + n)
  | .usub (m := m) (n := n) _ _ =>
    if m + 1 = 2 ^ Nat.log2 (m + 1) ∧ m + 1 + n ≤ Field.modulus then none
    else some s!"subtraction from {typeName (.uint m)}"
  | .eq (ty := operand) _ _ =>
    if oneField operand || operand = .jubjubPoint then none else some s!"== of {typeName operand}"
  | .select _ _ _ => if oneField ty then none else some s!"select of {typeName ty}"
  | other => some (formName (constructorName (reprStr other)))
where
  limited (form : String) (maximum : Nat) : Option String :=
    if maximum ≤ ScalarPolicy.maxUint then none else some s!"{form} at {typeName (.uint maximum)}"

private def refusedForms (span : SourceSpan) (statement : String) (e : Sigma Expr)
    (levels : Nat := deepest) : List Reason :=
  match levels with
  | 0 => []
  | levels + 1 =>
    ((refusedForm e.2).toList.map fun form =>
      ⟨span, statement, .form, s!"{form}, as in {quoted e}", s!"expression {form}"⟩) ++
        (children e.2).flatMap (refusedForms span statement · levels)

/-- Returns the missing knowledge about an effect, or none for a statement that can pass. -/
def refusedEffect : Effect → Option String
  | .readCell .. | .readMap .. | .readPath .. | .readMember .. | .memberPath .. | .mapSize ..
  | .mapIsEmpty .. | .counterRead .. | .counterLessThan .. | .counterBound .. | .counterAdjust ..
  | .writeCell .. | .writeMap .. | .insertPath .. | .writePath .. | .setInsert ..
  | .emptyMapPath .. | .counterReset .. | .listLength .. | .listPushFront .. | .listPopFront ..
  | .listReset .. | .removePath .. | .readRecordMap .. | .memberRecordMap ..
  | .memberRecordSet .. | .writeRecordMap .. | .writeRecordMapComposite ..
  | .writeCompositePath .. | .setInsertRecord .. | .removeRecordMap .. | .removeRecordSet ..
  | .require _ | .requireAbsent .. | .readCompositePath .. | .readRecordMapComposite ..
  | .listHead .. | .blockTimeCompare .. | .readContractAddress _ => none
  | .emitEvent kind _ =>
    if kind.payloadSize = 0 ∨ kind.payloadSize = 32 then none
    else some s!" with {kind.payloadSize} payload bytes"
  | _ => some ""

private def boundTypes : Effect → List Ty
  | .readCell _ _ ty | .readMap _ _ _ ty _ | .readPath _ _ _ ty | .readRecordMap _ _ ty _ _ => [ty]
  | effect => ((bindsAll effect).getD []).map Prod.snd

private def refusedShape : Shape → List Ty
  | .null | .counter => []
  | .scalar ty => kept ty
  | .record _ tys | .list tys => tys.flatMap kept
  | .map (.scalar ty) value => kept ty ++ refusedShape value
  | .map (.record tys) value => tys.flatMap kept ++ refusedShape value
where
  kept (ty : Ty) : List Ty := if encodable ty then [] else [ty]

private def refusedState (d : StateDecl) : List Reason :=
  match declShape d with
  | some shape => (refusedShape shape).map fun ty =>
    ⟨d.span, d.name, .state, s!"state of type {typeName ty}", s!"state holds {typeName ty}"⟩
  | none =>
    let found := match d.kind with
      | .opaqueString => "an opaque string"
      | .merkleTree _ | .historicMerkleTree _ | .tree (.merkleTree ..) => "a Merkle tree"
      | .tree (.numberedSet _) => "a numbered set"
      | _ => "a record without a flat layout"
    [⟨d.span, d.name, .state, s!"{found} as state", s!"state is {found}"⟩]

/-- The largest circuit file that the comparison reads. -/
def circuitLimit : Nat := 256 * 1024

private def header (call : Entrypoint) : String := s!"entry {call.name}"

private def refusedHeader (call : Entrypoint) (bytes : ArtifactBytes.Bytes) : List Reason :=
  let put (cause : Cause) (thing kind : String) : Reason :=
    ⟨call.span, header call, cause, thing, kind⟩
  if bytes.length > circuitLimit then
    let size := s!"it is over {circuitLimit / 1024} KiB"
    [put .circuitFile size "circuit file is over the size limit"]
  else match do
      let json ← ArtifactBytes.parseWithLimit circuitLimit bytes
      return (← Backend.Native.arrayField json "inputs", ← Backend.Native.arrayField json "outputs")
    with
    | .error message => [put .circuitFile message "circuit file is not readable"]
    | .ok (inputs, outputs) =>
      (if inputs.isEmpty then [] else [put .callArguments "" "header declares call arguments"]) ++
        if outputs.all (· == .str "Scalar<BLS12-381>") then []
        else [put .callResult "" "header returns a value that is no scalar"]

private def refusedType (span : SourceSpan) (statement place : String) (ty : Ty) :
    List Reason :=
  let range := match ty with
    | .uint maximum => place != "return" && maximum + 1 ≠ 2 ^ Nat.log2 (maximum + 1)
    | _ => Bool.false
  if hosted ty && !range then []
  else
    let note := if range then ", which is no full bit range" else ""
    [⟨span, statement, .valueType, typeName ty ++ note,
    s!"{place} has type {typeName ty}"⟩]

/-- Returns the span of effect `i`. -/
def spanAt (call : Entrypoint) (i : Nat) : SourceSpan := call.effectSpans[i]?.getD call.span

/-- Returns the first index whose removal frees the later effects of unused time comparisons. -/
private def unusedTime (call : Entrypoint) : List Reason :=
  let late (i : Nat) := usesComparisons
    { call with effects := call.effects.drop i, effectGuards := (conditions call).drop i }
  (call.effects.zipIdx.filter fun (_, i) => !late i && late (i + 1)).map fun (effect, i) =>
    ⟨spanAt call i, statement effect, .unusedTime, "", "unused block time comparison"⟩

private def refusedStatement (call : Entrypoint) (item : Conditional) (i : Nat) : List Reason :=
  let (effect, condition) := item
  let (span, text) := (spanAt call i, statement effect)
  let operands := match effect with
    | .emitEvent kind _ => if kind.payloadSize = 0 then [] else parts effect
    | _ => parts effect
  ((refusedEffect effect).toList.map fun detail =>
    ⟨span, text, .statement, detail, s!"effect {effectName effect}{detail}"⟩) ++
    (boundTypes effect).flatMap (refusedType span text "read") ++
    ((condition.map (⟨.bool, ·⟩)).toList ++ operands).flatMap (refusedForms span text ·)

/-- Returns the parts of an entry that the comparison refuses in every circuit, one for each kind. -/
def forms (decls : List StateDecl) (call : Entrypoint) (bytes : ArtifactBytes.Bytes) :
    List Reason :=
  let most := Backend.Impact.rootSegmentLength
  let count : List Reason := if decls.length ≤ most then [] else
    [⟨(decls[most]?.map (·.span)).getD {}, (decls[most]?.map (·.name)).getD "", .fieldCount,
      toString most, "state has too many fields"⟩]
  let circuit := call.circuit
  let outputs (place : String) (outs : List Output) := outs.flatMap fun out =>
    (if place = "return" then refusedType out.span s!"return {out.name}" place out.ty else []) ++
      refusedForms out.span s!"{place} {out.name}" ⟨_, out.value⟩
  let found := refusedHeader call bytes ++ count ++ decls.flatMap refusedState ++
    (circuit.inputs.flatMap fun i => refusedType i.span i.name "input" i.ty) ++
    (circuit.constraints.flatMap fun e => refusedForms circuit.span s!"assert {say ⟨_, e⟩}" ⟨_, e⟩) ++
    outputs "output" circuit.outputs ++
    ((conditional call).zipIdx.flatMap fun (item, i) => refusedStatement call item i) ++
    outputs "return" call.returns ++ unusedTime call
  found.foldl (init := []) fun kept r =>
    if kept.any (·.kind == r.kind) then kept else kept ++ [r]

/-- Renames the operands and the outputs of a row. -/
private def renamed (f g : String → String) : Constraint → Constraint
  | .input visibility guard dst => .input visibility (guard.map f) (g dst)
  | .boolean a => .boolean (arg a)
  | .bits a width => .bits (arg a) width
  | .lessThan a b width dst => .lessThan (arg a) (arg b) width (g dst)
  | .add a b dst => .add (arg a) (arg b) (g dst)
  | .mul a b dst => .mul (arg a) (arg b) (g dst)
  | .neg a dst => .neg (arg a) (g dst)
  | .equal a b => .equal (arg a) (arg b)
  | .testEq a b dst => .testEq (arg a) (arg b) (g dst)
  | .select c a b dst => .select (arg c) (arg a) (arg b) (g dst)
  | .assert a => .assert (arg a)
  | .impact guard inputs => .impact (arg guard) (inputs.map arg)
  | .output values => .output (values.map arg)
  | .fromCoordinates x y dst => .fromCoordinates (arg x) (arg y) (g dst)
  | .intoCoordinates point x y => .intoCoordinates (f point) (g x) (g y)
  | .scalarFromNative a dst => .scalarFromNative (arg a) (g dst)
  | .mulGenerator k dst => .mulGenerator (f k) (g dst)
  | .pointMul p k dst => .pointMul (f p) (f k) (g dst)
  | .pointAdd a b dst => .pointAdd (f a) (f b) (g dst)
  | .pointNeg a dst => .pointNeg (f a) (g dst)
  | .pointTest a b dst => .pointTest (f a) (f b) (g dst)
  | .poseidon domain a b dst => .poseidon (arg domain) (arg a) (arg b) (g dst)
  | .transientHash inputs dst => .transientHash (inputs.map arg) (g dst)
  | .persistentHash alignment inputs dst => .persistentHash alignment (inputs.map arg) (g dst)
  | .bytesIntoNatives digest low high => .bytesIntoNatives (f digest) (g low) (g high)
  | .toBytes a dst => .toBytes (f a) (g dst)
  | .encode k dst => .encode (f k) (g dst)
where
  arg : Operand → Operand
    | .reference name => .reference (f name)
    | other => other

/-- Rows without repeated computations, and the first copy of each repeated wire. -/
structure Merged where
  rows : List Constraint := []
  first : List (String × String) := []

def Merged.name (m : Merged) (wire : String) : String := (m.first.lookup wire).getD wire

/-- Returns the rows with each repeated computation replaced by its first copy. -/
def merged (steps : List Constraint) : Merged :=
  let m := steps.foldl (init := ({} : Merged)) fun m step =>
    let step := renamed m.name id step
    let blank := renamed id fun _ => ""
    match m.rows.find? fun old => !(outNames step).isEmpty && blank old == blank step with
    | some old => { m with first := (outNames step).zip (outNames old) ++ m.first }
    | none => { m with rows := step :: m.rows }
  { m with rows := m.rows.reverse }

private def Merged.operand (m : Merged) : Operand → Operand
  | .reference name => .reference (m.name name)
  | other => other

private def Merged.rep (m : Merged) : Rep → Rep
  | .field a => .field (m.operand a)
  | .bytes hi lo => .bytes (m.operand hi) (m.operand lo)
  | .exponent k => .exponent (m.name k)
  | .point p => .point (m.name p)

private def Merged.symbols (m : Merged) (Γ : Symbols) : Symbols :=
  Γ.map fun (name, ty, rep) => (name, ty, m.rep rep)

private def wiresOf : Rep → List String
  | .field a => names [a]
  | .bytes hi lo => names [hi, lo]
  | .exponent k => [k]
  | .point p => [p]
where
  names (args : List Operand) : List String := args.filterMap fun
    | .reference name => some name
    | .immediate _ => none

/-- One statement with the values that it can name. -/
structure Site where
  span : SourceSpan
  item : Conditional
  symbols : Symbols

def Site.text (s : Site) : String := statement s.item.1

/-- Returns the condition and the guarded operands, as the comparison looks for them. -/
def Site.operands (s : Site) : List (Sigma Expr) := match s.item with
  | (effect, none) => parts effect
  | (effect, some condition) => ⟨_, condition⟩ :: parts (gateAll condition effect)

/-- Returns the statements up to the first that has no match, and whether all of them match. -/
def sites (steps : List Constraint) (decls : List StateDecl) (call : Entrypoint) :
    Nat → Symbols → List (Conditional × Nat) → List Site × _root_.Bool
  | _, _, [] => ([], Bool.true)
  | count, Γ, (item, i) :: rest =>
    let site : Site := ⟨spanAt call i, item, Γ⟩
    match compileNext steps decls Γ count item with
    | none => ([site], Bool.false)
    | some slice =>
      let (more, all) := sites steps decls call (count + reads item.1) (slice.binds ++ Γ) rest
      (site :: more, all)

/-- Returns the innermost part without matching rows, and the names in its scope. -/
private def gap (steps : List Constraint) (Γ : Symbols) (e : Sigma Expr)
    (levels : Nat := deepest) : Option (Symbols × Sigma Expr) :=
  if (locate steps fuel Γ e.2).isSome then none
  else match levels, e with
    | 0, _ => some (Γ, e)
    | levels + 1, ⟨_, .letE (source := source) name value body⟩ =>
      gap steps Γ ⟨_, value⟩ levels <|>
        (do
          let found ← locate steps fuel Γ value
          gap steps ((name, (source, found.rep)) :: Γ) ⟨_, body⟩ levels) <|>
        some (Γ, e)
    | levels + 1, _ => (children e.2).findSome? (gap steps Γ · levels) <|> some (Γ, e)

private def mentions (text : String) (e : Sigma Expr) (levels : Nat := deepest) : _root_.Bool :=
  match levels with
  | 0 => Bool.false
  | levels + 1 => say e == text || (children e.2).any (mentions text · levels)

/-- Returns why an expression has no matching rows. -/
private def refusedRows (steps : List Constraint) (before : List Site) (span : SourceSpan)
    (statement : String) (Γ : Symbols) (e : Sigma Expr) : Reason :=
  let put (cause : Cause) (thing kind : String) : Reason := ⟨span, statement, cause, thing, kind⟩
  if (locate steps deepest Γ e.2).isSome then put .nested (quoted e) "deeply nested expression"
  else
    let m := merged steps
    if (locate m.rows deepest (m.symbols Γ) e.2).isNone then
      put .missing (quoted e) "no matching computation"
    else
      let twice := (children e.2).find? fun part =>
        ((locate steps fuel Γ part.2).map fun f => wiresOf f.rep).any fun wires =>
          m.first.any fun (_, old) => wires.contains (m.name old)
      let again := twice.map fun part =>
        let same (s : Site) := (parts s.item.1).any (mentions (say part) ·)
        let earlier := before.find? (fun s => s.item.2.isSome && same s) <|> before.find? same
        s!"{quoted part} for {quoted e} again" ++ match earlier with
          | some s => s!" after line {s.span.line}"
          | none => ""
      put .repeated (again.getD s!"a part of {quoted e} twice") "repeated computation"

private def refusedSite (steps : List Constraint) (before : List Site) (s : Site) : Reason :=
  let put (cause : Cause) (thing kind : String) : Reason := ⟨s.span, s.text, cause, thing, kind⟩
  let only (Γ : Symbols) (e : Sigma Expr) : _root_.Bool :=
    s.item.2.any fun condition => (locate steps fuel Γ (gate condition e.2)).isSome
  match s.operands.findSome? (gap steps s.symbols ·) with
  | some (Γ, e) =>
    if only Γ e then
      let whole := (parts s.item.1).find? (mentions (say e) ·)
      put .inside (s!"{quoted e} in {quoted (whole.getD e)}") "guarded part of an expression"
    else refusedRows steps before s.span s.text Γ e
  | none =>
    let constant := s.item.2.filter fun condition =>
      ((locate steps fuel s.symbols condition).map fun f => wiresOf f.rep) == some []
    let again := ((bindsAll s.item.1).getD []).find? fun (name, _) =>
      (s.symbols.lookup name).isSome
    match constant, again with
    | some condition, _ =>
      put .constantCondition (quoted ⟨_, condition⟩) "constant condition"
    | none, some (name, _) => put .sameName s!"`{name}`" "repeated name"
    | none, none => put .missing "this statement" "no matching computation"

/-- Returns the first declaration, expression or statement without matching rows. -/
def refusedPart (steps : List Constraint) (decls : List StateDecl) (call : Entrypoint) :
    Option Reason := do
  let whole : Reason := ⟨call.span, header call, .missing, "this entry", "no matching computation"⟩
  let some i := compileInputs steps call.circuit.inputs
    | let input ← call.circuit.inputs.find? fun i => (compileInputs steps [i]).isNone
      return ⟨input.span, input.name, .missing, "the range check of this input",
        "no matching computation"⟩
  let expression (Γ : Symbols) (before : List Site) (span : SourceSpan) (statement : String)
      (e : Sigma Expr) : Reason :=
    match gap steps Γ e with
    | some (Γ, e) => refusedRows steps before span statement Γ e
    | none => ⟨span, statement, .missing, quoted e, "no matching computation"⟩
  let some _ := compileConstraints steps i.binds call.circuit.constraints
    | let e ← call.circuit.constraints.find? fun e => (compileConstraints steps i.binds [e]).isNone
      return expression i.binds [] call.circuit.span s!"assert {say ⟨_, e⟩}" ⟨_, e⟩
  let some o := compileOutputs steps i.binds call.circuit.outputs
    | let out ← call.circuit.outputs.find? fun out => (compileOutputs steps i.binds [out]).isNone
      return expression i.binds [] out.span s!"output {out.name}" ⟨_, out.value⟩
  let (found, all) := sites steps decls call (opening call) (o.binds ++ i.binds)
    (conditional call).zipIdx
  unless all do return (found.getLast?.map (refusedSite steps found.dropLast)).getD whole
  let (final, _) ← compileItems steps decls (opening call) (o.binds ++ i.binds) (conditional call)
  let out ← call.returns.find? fun out => (compileOutputs steps final [out]).isNone
  return expression final found out.span s!"return {out.name}" ⟨_, out.value⟩

/-- Returns a row of the circuit in words, with the contract value that it reads. -/
private def rowText (Γ : Symbols) (step : Constraint) : String :=
  let subject (a : Operand) := match a with
    | .immediate _ => ""
    | .reference wire =>
      let holds (known : String × Ty × Rep) := (wiresOf known.2.2).contains wire
      match Γ.find? holds with
      | some (name, _) => s!" of `{name}`"
      | none => ""
  match step with
  | .bits a width => s!"a range check{subject a} to {width} bits"
  | .boolean a => s!"a Bool check{subject a}"
  | .assert a => s!"an assertion{subject a}"
  | .equal a _ => s!"an equality check{subject a}"
  | other => s!"a check of the kind {constructorName (reprStr other)}"

/-- Returns the statement whose copy of an operand has this row, and the operand. -/
private def owner (steps : List Constraint) (found : List Site) (step : Constraint) :
    Option (Site × Sigma Expr) :=
  found.findSome? fun s => if s.item.2.isNone then none else
    (s.operands.drop 1).findSome? fun e =>
      if ((locate steps fuel s.symbols e.2).map (·.rows.contains step)).getD Bool.false then
        some (s, e)
      else none

/-- Returns the part of `accounts` that fails. -/
def refusedAccount (steps : List Constraint) (decls : List StateDecl) (call : Entrypoint)
    (p : Parts) : Option Reason := do
  let put (cause : Cause) (thing kind : String) : Reason :=
    ⟨call.span, header call, cause, thing, kind⟩
  let bound := (p.outputs.binds ++ p.inputs.binds).map Prod.fst
  let (found, _) := sites steps decls call (opening call) (p.outputs.binds ++ p.inputs.binds)
    (conditional call).zipIdx
  if let some name := bound.find? fun name => bound.count name > 1 then
    return put .sameName s!"`{name}`" "repeated name"
  let rows := steps.filterMap impactRow
  unless tied steps p.items rows do
    let wrong := ((p.items.zip rows).findIdx? fun (item, row) => !tied steps [item] [row]).getD
      (min p.items.length rows.length)
    let owners := (found.zip p.slices).flatMap fun (s, slice) => slice.items.map fun _ => s
    let kind := "other ledger instructions"
    if wrong < p.arguments.length then
      return put .instruction "another instruction for a public input" kind
    let again : Option Reason := do
      let (item, row) := (← p.items[wrong]?, ← rows[wrong]?)
      let s ← owners[wrong - p.arguments.length]?
      let condition ← s.item.2
      guard (item.1 ≠ row.1 && (merged steps).operand item.1 == (merged steps).operand row.1)
      let again := s!"{quoted ⟨_, condition⟩} again for each ledger instruction"
      return ⟨s.span, s.text, .repeated, again, "repeated computation"⟩
    if again.isSome then return ← again
    return match owners[wrong - p.arguments.length]? with
      | some s => if wrong < rows.length then
          ⟨s.span, s.text, .instruction, "another instruction", kind⟩
        else ⟨s.span, s.text, .instruction, "no instruction", kind⟩
      | none => put .instruction "more instructions than the statements" kind
  unless returnWires p.returns.binds = some (EffectCall.returnRow steps) do
    return put .returned "" "other returned values"
  unless ordered [] steps do
    return put .circuitFile "a row uses a value before it exists" "circuit file is not readable"
  if let some step := steps.find? fun step => !covered steps p.rows p.bits step then
    return match owner steps found step with
      | some (s, e) => ⟨s.span, s.text, .inactive, quoted e, "operand can fail while inactive"⟩
      | none => put .extra (rowText p.final step) "unexplained check"
  let taken := inputNames .«public» steps =
      tapeNames .«public» call.circuit.inputs ++ p.slices.flatMap Slice.names &&
    inputNames .«private» steps = tapeNames .«private» call.circuit.inputs
  unless taken do return put .input "the inputs and reads of this entry" "other circuit inputs"
  let supplied := suppliedNames call p.slices
  let name ← supplied.find? fun name => supplied.count name > 1 ||
    steps.any fun step => (outNames step).contains name
  return put .sameName s!"`{name.dropPrefix "%input_"}`" "repeated name"

/-- Returns the requirement on the source that fails. -/
def refusedSource (decls : List StateDecl) (call : Entrypoint) : Option Reason := do
  unless observable call do
    let (span, message) := match Disclosure.entrypoint call with
      | .error found => (found.span, found.message)
      | .ok _ => (call.span, "a statement has no matching condition")
    return ⟨span, header call, .disclosure, message, "conditions or disclosure"⟩
  unless validates call do
    let (span, message) := match call.circuit.validate (evaluationCapabilities {
        modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unavailable" }) with
      | .error found => (found.span, found.message)
      | .ok _ => (call.span, "")
    return ⟨span, header call, .source, message, "source validation"⟩
  let states := decls.map (·.name)
  if let some d := decls.find? fun d => states.count d.name > 1 then
    return ⟨d.span, d.name, .sameName, s!"`{d.name}`", "repeated name"⟩
  let (effect, i) ← call.effects.zipIdx.find? fun (effect, _) => match effect with
    | .blockTimeCompare .. => Bool.false
    | effect => contextual effect
  return ⟨spanAt call i, statement effect, .address, "", "address of the contract"⟩

/-- Returns where the comparison of a known entry stops. -/
def stop (decls : List StateDecl) (call : Entrypoint) (bytes : ArtifactBytes.Bytes) : Reason :=
  let put (cause : Cause) (thing kind : String) : Reason :=
    ⟨call.span, header call, cause, thing, kind⟩
  match circuitRows bytes with
  | .error message => put .circuitFile message "circuit file is not readable"
  | .ok steps =>
    let found := match compileParts steps decls call with
      | none => refusedPart steps decls call
      | some p => refusedAccount steps decls call p
    found.getD (put .missing "this entry" "no matching computation")

/-- Returns every known reason for a refusal, and none for an accepted entry. -/
def reasons (decls : List StateDecl) (call : Entrypoint) (bytes : ArtifactBytes.Bytes) :
    List Reason :=
  if checkAt decls call bytes then []
  else match forms decls call bytes with
    | [] => [(refusedSource decls call).getD (stop decls call bytes)]
    | found => found

theorem reasons_nil {decls : List StateDecl} {call : Entrypoint} {bytes : ArtifactBytes.Bytes} :
    reasons decls call bytes = [] ↔ checkAt decls call bytes = Bool.true := by
  unfold reasons
  split
  · simp [*]
  · split <;> simp_all

/-- Returns whether an effect compares the block time. -/
def readsTime : Effect → _root_.Bool
  | .blockTimeCompare .. => Bool.true
  | _ => Bool.false

/-- Returns the plan file without the name of the standalone circuit file of this entry. -/
def withoutFile (call : Entrypoint) (plan : ArtifactBytes.Bytes) : ArtifactBytes.Bytes :=
  match ArtifactBytes.parseWithLimit (1024 * 1024) plan with
  | .ok (.obj file) => match file.get? "circuit" with
    | some (.obj circuit) =>
      if circuit.get? "file" == some (.str (call.circuit.name ++ ".zkir")) then
        let circuit := Lean.Json.obj (circuit.erase "file")
        (Lean.Json.obj (file.insert "circuit" circuit)).compress.toUTF8.data.toList
      else plan
    | _ => plan
  | _ => plan

/-- Returns whether the ledger plan file is the plan that the compiler writes for this entry. -/
def planned (contract : Lean.Name) (ctor : Option Constructor) (decls : List StateDecl)
    (call : Entrypoint) (plan : ArtifactBytes.Bytes) : _root_.Bool :=
  match ArtifactBytes.parseWithLimit (1024 * 1024) (withoutFile call plan) with
  | .ok file => (writtenPlans contract ctor decls call).any (file == ·)
  | .error _ => Bool.false

/-- Returns every known reason against the circuit or the ledger plan, and none for a match. -/
def compare (contract : Lean.Name) (ctor : Option Constructor) (decls : List StateDecl)
    (call : Entrypoint) (circuit plan : ArtifactBytes.Bytes) : List Reason :=
  match reasons decls call circuit with
  | [] => if planned contract ctor decls call plan then []
    else [⟨call.span, header call, .plan, "", "other ledger plan"⟩]
  | found => found

/-- A comparison without a reason rests on both checks. -/
theorem compare_nil {contract : Lean.Name} {ctor : Option Constructor} {decls : List StateDecl}
    {call : Entrypoint} {circuit plan : ArtifactBytes.Bytes} :
    compare contract ctor decls call circuit plan = [] ↔
      checkAt decls call circuit = Bool.true ∧
        planned contract ctor decls call plan = Bool.true := by
  unfold compare
  rw [← reasons_nil]
  cases reasons decls call circuit <;> simp

end Noctium.EffectCall.Reason
