import Noctium.Control
import Noctium.Verification.GenericStateConverseCompleteness
import Noctium.Verification.GenericStateLedgerWitness
import Noctium.Verification.GuardedScalarTotalization
import Noctium.Verification.RangeDedupAcceptedEntrypoint
import Noctium.Verification.RangeDedupKernel
import Noctium.Verification.ScalarCircuitWitness
import Noctium.Witness

/-!
Derive the composition inventory from the compiler. `probes%` reads the constructors of the typed
IR, ledger schemas, effects and helper syntax, applies each to a grid of argument values and runs
the production lowering. `scripts/check-compositions.py` compares the output with
`docs/compatibility/zkir-compositions.json`.
-/

-- Opening the namespace itself would activate the source DSL's keywords.
open Noctium (Ty Expr Effect SourceSpan Diagnostic Circuit Entrypoint Contract StateDecl StateKind
  LedgerValueType PathKey LedgerFieldExpr Capabilities EvalContext NominalUIntType)
open Lean (Json toJson Name)

namespace CompositionInventory

/-- One value for a constructor argument, the type label it contributes and the
circuit inputs or state it refers to. -/
structure Arg (α : Type) where
  value : α
  labels : List String := []
  inputs : List (String × Ty) := []
  types : List Ty := []
  /-- Ledger path keys, outermost first. -/
  path : List Ty := []
  usesState : Bool := false

/-- `binder` is the constructor's own argument name. `salt` separates repeated effects.
`operand` is the type given to the untyped operands of helper terms. -/
structure Slot where
  constructor : String
  binder : String
  salt : String := ""
  operand : Ty := .native
  /-- Use the shielded coin record instead of the plain record. -/
  coin : Bool := false

/-- Record keys stay plain records when the value is a shielded coin. -/
def Slot.usesCoin (slot : Slot) : Bool :=
  slot.coin && !["keyType", "keyEnvironment", "keyValues", "fields"].contains slot.binder &&
    (slot.constructor, slot.binder) != ("readRecordMapComposite", "values")

class Probe (α : Type) where
  args : Slot → Except String (List (Arg α))

structure Built (α : Type) where
  op : String
  value : α
  labels : List String
  inputs : List (String × Ty)
  types : List Ty
  path : List Ty
  usesState : Bool

def product (values : Except String (List (Arg α)))
    (next : Arg α → Except String (List β)) : Except String (List β) := do
  return (← (← values).mapM next).flatten

section
open Lean Elab Term

/-- `probes% T wrap` reads the constructors of `T` from the environment and applies each to
every `Probe` value of its arguments. A new constructor is probed without an edit here, and an
argument type without a `Probe` instance fails elaboration. -/
elab "probes% " type:ident wrap:term:max : term => do
  let info ← getConstInfoInduct (← resolveGlobalConstNoOverload type)
  let base := mkIdent `base
  let mut groups : Array Term := #[]
  for ctor in info.ctors do
    let ctorInfo ← getConstInfoCtor ctor
    let binders ← Meta.forallTelescope ctorInfo.type fun fields _ =>
      fields.mapM fun field => return (← field.fvarId!.getUserName).eraseMacroScopes.toString
    let short := Syntax.mkStrLit ctor.getString!
    let vars := (Array.range binders.size).map fun index => mkIdent (.mkSimple s!"arg{index}")
    let project (field : Name) : TermElabM (Array Term) :=
      vars.mapM fun var => `($(mkIdent (var.getId ++ field)))
    let mut body ← `(Except.ok [{
      op := $short
      value := $wrap (@$(mkCIdent ctor) $(← project `value)*)
      labels := List.flatten [$(← project `labels),*]
      inputs := List.flatten [$(← project `inputs),*]
      types := List.flatten [$(← project `types),*]
      path := List.flatten [$(← project `path),*]
      usesState := List.any [$(← project `usesState),*] id }])
    for index in (List.range binders.size).reverse do
      let binder := Syntax.mkStrLit binders[index]!
      body ← `(product (Probe.args {$base with constructor := $short, binder := $binder})
        fun $(vars[index]!) => $body)
    groups := groups.push body
  elabTerm (← `(fun ($base : Slot) => (List.flatten <$> [$groups,*].mapM id :
    Except String (List (Built _))))) none
end

/-! ### Curated argument values

Types, curves, operations, schemas and event kinds are enumerated. Lengths, bounds and
literal numbers are representative values chosen by hand. -/

def curves : List Noctium.Foreign.Curve := [.secp256k1, .secp256r1, .curve25519]
def curveLabel (curve : Noctium.Foreign.Curve) : String :=
  (Noctium.Foreign.Kind.base curve).sourceName
def kinds : List Noctium.Foreign.Kind :=
  curves.flatMap fun curve => [.base curve, .scalar curve, .point curve]
def fields : List Noctium.Foreign.FieldKind :=
  curves.flatMap fun curve => [.base curve, .scalar curve]
def uint8 : Nat := 255
def uint32 : Nat := 2 ^ 32 - 1
def uint64 : Nat := 2 ^ 64 - 1
def uint128 : Nat := 2 ^ 128 - 1

/-- One representative of every `Ty` constructor, and every foreign curve and role. -/
def tyGrid : List Ty :=
  [.native, .bool, .uint uint64, .uint uint128, .bytes 32, .opaqueBytes, .opaqueString,
    .jubjubScalar, .jubjubPoint] ++ kinds.map .foreign

def tyLabel : Ty → String
  | .uint maximum =>
    let bits := Nat.log2 (maximum + 1)
    if 2 ^ bits == maximum + 1 then s!"UInt{bits}" else s!"UInt<={maximum}"
  | .bytes length => s!"Bytes{length}"
  | ty => Noctium.NativeExpression.typeName ty

def record : Noctium.Types.CompositeType := .structure "Inventory.Record"
def coin : Noctium.Types.CompositeType := .structure "Inventory.Coin"
def recordEnvironment : Noctium.Types.CompositeEnv := {
  structures := [{id := "Inventory.Record", fields := [
    ⟨"a", .scalar .native, {}⟩, ⟨"b", .scalar (.uint uint8), {}⟩]}]
  enumerations := [
    {id := "Inventory.Choice", variants := [
      {name := "variant", fields := [⟨"x", .scalar .native, {}⟩]}]}]}
def coinEnvironment : Noctium.Types.CompositeEnv := {structures := [
  {id := "Inventory.Coin", fields := [
    ⟨"nonce", .scalar (.bytes 32), {}⟩, ⟨"color", .scalar (.bytes 32), {}⟩,
    ⟨"value", .scalar (.uint uint128), {}⟩, ⟨"mtIndex", .scalar (.uint uint64), {}⟩]}]}
def choice : Noctium.Types.CompositeType := .enumeration "Inventory.Choice"
def recordTypes : List (String × Ty) := [("a", .native), ("b", .uint uint8)]
def coinTypes : List (String × Ty) :=
  [("nonce", .bytes 32), ("color", .bytes 32), ("value", .uint uint128), ("mtIndex", .uint uint64)]

def operandName (binder : String) (ty : Ty) : String := s!"{binder}_{tyLabel ty}"
def operand (binder : String) (ty : Ty) : Arg (Expr ty) :=
  {value := .ref (operandName binder ty), inputs := [(operandName binder ty, ty)]}

def enumerated (slot : Slot) (values : List α) (label : α → String) :
    Except String (List (Arg α)) :=
  .ok (values.map fun value => {value := value, labels := [s!"{slot.binder}={label value}"]})

def constant (value : α) : Except String (List (Arg α)) := .ok [{value := value}]

instance : Probe Ty where args slot := .ok (tyGrid.map fun ty =>
  {value := ty, labels := [s!"{slot.binder}={tyLabel ty}"], types := [ty]})
instance : Probe Noctium.Foreign.Curve where args slot := enumerated slot curves curveLabel
instance : Probe Noctium.Foreign.Kind where args slot := enumerated slot kinds (·.sourceName)
instance : Probe Noctium.Foreign.FieldKind where
  args slot := enumerated slot fields (·.kind.sourceName)
instance : Probe Noctium.Foreign.Point where args _ := constant .identity
instance : Probe Bool where args slot := enumerated slot [false, true] toString
instance : Probe (Fin 3) where args _ := constant 0
instance : Probe SourceSpan where args _ := constant {}
instance : Probe Noctium.Types.CompositeEnv where
  args slot := constant (if slot.usesCoin then coinEnvironment else recordEnvironment)
instance : Probe Noctium.Types.CompositeType where
  args slot := .ok [if slot.usesCoin then {value := coin, labels := ["coin"]}
    else {value := record, labels := ["record"]}]
instance : Probe (Expr ty) where args slot := .ok [operand slot.binder ty]
instance : Probe (List (Expr ty)) where
  args slot := .ok [{
    value := [(operand (slot.binder ++ "0") ty).value, (operand (slot.binder ++ "1") ty).value]
    inputs := (operand (slot.binder ++ "0") ty).inputs ++ (operand (slot.binder ++ "1") ty).inputs}]

/-- A shielded coin record is written by its zero reset. Every other record field is an operand. -/
def ledgerFields (slot : Slot) : Arg (List LedgerFieldExpr) :=
  if slot.usesCoin then {value := [
    .mk (.bytes 32) (.bytes32Literal (List.replicate 32 0)),
    .mk (.bytes 32) (.bytes32Literal (List.replicate 32 0)),
    .mk (.uint uint128) (.uint uint128 0), .mk (.uint uint64) (.uint uint64 0)], labels := ["coin"]}
  else {
    value := recordTypes.map fun (name, ty) =>
      .mk ty (operand (slot.binder ++ "_" ++ name) ty).value
    inputs := recordTypes.flatMap fun (name, ty) => (operand (slot.binder ++ "_" ++ name) ty).inputs
    labels := ["record"]}

/-- Paths select a root value, one entry under every key type, or a doubly nested entry. -/
def paths (slot : Slot) : List (Arg (List PathKey)) :=
  let nested := [operand (slot.binder ++ "0") (.bytes 32), operand (slot.binder ++ "1") (.bytes 32)]
  {value := [], labels := ["path=[]"]} ::
  {value := nested.map (.mk _ ·.value), inputs := nested.flatMap (·.inputs)
   labels := ["path=[Bytes32, Bytes32]"], path := [.bytes 32, .bytes 32]} ::
  tyGrid.map fun ty =>
    let key := operand slot.binder ty
    {value := [.mk ty key.value], inputs := key.inputs, labels := [s!"path=[{tyLabel ty}]"]
     path := [ty]}

def recordExpressions (binder : String) : Arg (List (Sigma Expr)) := {
  value := recordTypes.map fun (name, ty) => ⟨ty, (operand (binder ++ "_" ++ name) ty).value⟩
  inputs := recordTypes.flatMap fun (name, ty) => (operand (binder ++ "_" ++ name) ty).inputs}
instance : Probe (List (Sigma Expr)) where args slot := .ok [recordExpressions slot.binder]

def natValues (slot : Slot) : Except String (List Nat) :=
  match slot.constructor, slot.binder with
  | _, "depth" => .ok [4]
  | "serialize", "length" | "deserialize", "length" => .ok [32, 33, 64]
  | "fromBytesChecked", "length" => .ok [0, 1, 31, 32]
  | _, "length" | _, "leftLength" | _, "rightLength" => .ok [0, 32, 33]
  | _, "maximum" | _, "m" | _, "n" => .ok [uint8, uint128]
  | _, "start" | _, "index" | _, "chunkIndex" | _, "domain" => .ok [0]
  | _, "stop" => .ok [16]
  | _, "value" | _, "number" => .ok [1]
  | _, "arity" => .ok [0, 2]
  | constructor, binder => .error s!"no representative number for {constructor}.{binder}"

instance : Probe Nat where
  args slot := do
    let values ← natValues slot
    if values.length == 1 then return values.map fun value => {value := value}
    let label (value : Nat) :=
      if ["maximum", "m", "n"].contains slot.binder then tyLabel (.uint value) else toString value
    enumerated slot values label

instance : Probe (List Nat) where
  args slot := constant (if slot.constructor == "bytes32Literal" then List.replicate 32 0 else [1])

instance : Probe String where
  args slot := match slot.constructor, slot.binder with
    | _, "state" | _, "root" => .ok [{value := "s", usesState := true}]
    | _, "pages" => .ok [{value := "pages"}]
    | _, "destination" => constant ("d" ++ slot.salt)
    | "witness", "name" | "witnessCall", "name" => constant "provider"
    | "call", "name" => constant "callee"
    | "field", "name" => constant "a"
    | "enumField", "name" => constant "x"
    | "enumField", "variant" => constant "variant"
    | _, "name" => constant "x"
    | "forRange", "index" => constant "index"
    | _, "site" => constant "site"
    | _, "label" | _, "capability" => constant "private"
    | _, "key" => constant "inventory/key"
    | _, "target" => constant "Inventory.Nominal"
    | constructor, binder => .error s!"no representative name for {constructor}.{binder}"

instance : Probe (List LedgerFieldExpr) where args slot := .ok [ledgerFields slot]
instance : Probe (List PathKey) where args slot := .ok (paths slot)
instance : Probe (List (String × Ty)) where
  args slot := constant ((if slot.coin then coinTypes else recordTypes).map fun (name, ty) =>
    (s!"d{slot.salt}_{name}", ty))
instance : Probe Noctium.CallerBindings where args slot := constant {
  present := s!"present{slot.salt}", isContract := s!"isContract{slot.salt}"
  contractAddress := s!"contractAddress{slot.salt}", userAddress := s!"userAddress{slot.salt}"}

/-- Turn the probes of a finite constructor argument into labelled arguments. -/
def nested (probes : Slot → Except String (List (Built α))) (slot : Slot) :
    Except String (List (Arg α)) := do
  return (← probes slot).map fun built => {
    value := built.value, inputs := built.inputs, types := built.types, path := built.path
    labels := [String.intercalate " " (built.op :: built.labels)]}

instance : Probe Noctium.EventKind where args := nested (probes% Noctium.EventKind id)
instance : Probe Noctium.ShieldedClaimKind where
  args := nested (probes% Noctium.ShieldedClaimKind id)
instance : Probe Noctium.ShieldedAction where args := nested (probes% Noctium.ShieldedAction id)
instance : Probe Noctium.BalanceQuery where args := nested (probes% Noctium.BalanceQuery id)
instance : Probe Noctium.Foreign.UnaryOp where
  args slot := do
    let built : List (Built Noctium.Foreign.UnaryOp) ← (probes% Noctium.Foreign.UnaryOp id) slot
    return built.map fun built =>
    {value := built.value, labels := [built.op ++ ":" ++ built.value.inputKind.sourceName]}
instance : Probe Noctium.Foreign.BinaryOp where
  args slot := do
    let built : List (Built Noctium.Foreign.BinaryOp) ← (probes% Noctium.Foreign.BinaryOp id) slot
    return built.map fun built =>
    {value := built.value, labels := [built.op ++ ":" ++ built.value.leftKind.sourceName]}

/-! ### Typed IR expressions -/

def someExpr {ty : Ty} (value : Expr ty) : Sigma Expr := ⟨ty, value⟩

def expressions : Except String (List (Built (Sigma Expr))) := do
  let built : List (Built (Sigma Expr)) ←
    (probes% Expr someExpr) {constructor := "", binder := ""}
  return built.map fun built =>
    match built.value with
    | ⟨ty, .ref name⟩ => {built with inputs := [(name, ty)]}
    | ⟨_, .bytesLiteral length _⟩ =>
      {built with value := ⟨_, .bytesLiteral length (List.replicate length 1)⟩}
    | _ => built


/-! ### Outcomes and proof scope -/

open Noctium.Verification in
open Noctium.Verification.ScalarNormalization in
/-- Construct the effect premise used by the whole-call state theorems. -/
def certifyEffect (state : List StateDecl) :
    (effect : Effect) → Option (PLift (ScalarGuardedPlanAdmission.ScalarEffect state effect))
  | .readCell name destination ty => do
    let ⟨declared⟩ ← declaration name ty
    pure ⟨.cell _ (.readCell name destination ty (← cellType ty) declared) trivial⟩
  | .writeCell name ty value => do
    let ⟨declared⟩ ← declaration name ty
    let ⟨admitted⟩ ← ScalarExpressionAdmission.certify value
    pure ⟨.cell _ (.writeCell name ty value (← cellType ty) declared) admitted⟩
  | .readMap name destination keyTy valueTy key => do
    let ⟨admitted⟩ ← ScalarExpressionAdmission.certify key
    pure ⟨.readMap name destination keyTy valueTy key (← cellType keyTy) (← cellType valueTy)
      admitted⟩
  | .writeMap name keyTy valueTy key value => do
    let ⟨keyAdmitted⟩ ← ScalarExpressionAdmission.certify key
    let ⟨valueAdmitted⟩ ← ScalarExpressionAdmission.certify value
    pure ⟨.writeMap name keyTy valueTy key value (← cellType keyTy) (← cellType valueTy)
      keyAdmitted valueAdmitted⟩
  | .require condition => do
    let ⟨admitted⟩ ← ScalarExpressionAdmission.certify condition
    pure ⟨.require condition admitted⟩
  | .requireAbsent name keyTy key => do
    let ⟨admitted⟩ ← ScalarExpressionAdmission.certify key
    pure ⟨.requireAbsent name keyTy key (← cellType keyTy) admitted⟩
  | _ => none
where
  cellType : (ty : Ty) → Option (GenericStateCellAdmission.ScalarCellType ty)
    | .native => some .native
    | .bool => some .bool
    | .uint maximum =>
      if valid : maximum ≤ Noctium.ScalarPolicy.maxUint then some (.uint maximum valid) else none
    | _ => none
  declaration (name : String) (ty : Ty) :
      Option (PLift (Noctium.Backend.Impact.UnalignedCellDeclaration state name ty)) :=
    match found : state.find? (·.name == name) with
    | none => none
    | some value =>
      if kind : value.kind = .cell ty then
        if unaligned : value.cellAlignment? = none then some ⟨⟨value, found, kind, unaligned⟩⟩
        else none
      else none

section
open Lean Elab Term

/-- A theorem cited by the inventory. Its premises are read from its statement. -/
structure Cited where
  name : String
  premises : List String

/-- Resolve a theorem, reject missing `sorry`-backed or non-theorem names, and list its
propositional premises as they are stated. -/
elab "cite% " name:ident : term => do
  let declaration ← realizeGlobalConstNoOverloadWithInfo name
  let .thmInfo info ← getConstInfo declaration
    | throwErrorAt name "{declaration} is not a theorem"
  if (← collectAxioms declaration).contains ``sorryAx then
    throwErrorAt name "{declaration} depends on sorry"
  let premises ← Meta.forallTelescope info.type fun binders _ =>
    binders.filterMapM fun binder => do
      let type ← Meta.inferType binder
      unless ← Meta.isProp type do return none
      let text := toString (← Meta.ppExpr type)
      return some (s!"{(← binder.fvarId!.getUserName).eraseMacroScopes} : " ++
        String.intercalate " " ((text.splitToList Char.isWhitespace).filter (!·.isEmpty)))
  let premises := premises.map fun premise => (Syntax.mkStrLit premise : Term)
  let name := Syntax.mkStrLit declaration.toString
  elabTerm (← `(({name := $name, premises := [$premises,*]} : Cited))) none
end

structure Claim where
  id : String
  direction : String
  scope : String
  cited : List Cited
  /-- A premise that no checked decision procedure discharges for the probe's artifact. -/
  openPremises : List String := []

def claims : List Claim := [
  {id := "circuit-reverse", direction := "reverse", scope := "unrewritten circuit artifact"
   cited := [cite% Noctium.Verification.ScalarTranslationSoundness.lowerCircuit_sound]},
  {id := "circuit-forward", direction := "forward", scope := "unrewritten circuit artifact"
   cited := [cite% Noctium.Verification.ScalarWitnessConstruction.lowerCircuit_complete]},
  {id := "entrypoint-reverse", direction := "reverse", scope := "unrewritten entrypoint artifact"
   cited := [cite%
     Noctium.Verification.GenericStateAcceptedSoundness.accepted_entrypoint_run_sound]},
  {id := "entrypoint-forward", direction := "forward", scope := "unrewritten entrypoint artifact"
   cited := [cite%
     Noctium.Verification.GenericStateConverseCompleteness.accepted_entrypoint_run_complete]},
  {id := "guarded-reverse", direction := "reverse"
   scope := "unrewritten guarded entrypoint artifact"
   cited := [cite% Noctium.Verification.GuardedCallArtifacts.lower_checked_guarded_call_artifacts]},
  {id := "guarded-forward-conditional", direction := "forward"
   scope := "unrewritten guarded entrypoint artifact"
   cited := [cite% Noctium.Verification.GenericStateLedgerWitness.lowered_body_source_witness]
   openPremises := ["producerProfile"]},
  {id := "prune", direction := "both", scope := "typed IR before lowering"
   cited := [cite% Noctium.Passes.pruneCircuit_validate, cite% Noctium.Passes.pruneCircuit_run,
     cite% Noctium.Passes.pruneEntrypoint_validate, cite% Noctium.Passes.pruneEntrypoint_run]},
  {id := "scalar-folding", direction := "reverse", scope := "scalar expression, before emission"
   cited := [cite% Noctium.Verification.ScalarNormalization.normalize_sound]},
  {id := "scalar-reuse", direction := "reverse", scope := "one reused scalar row"
   openPremises := ["invariant"]
   cited := [cite% Noctium.Verification.ScalarLowering.cached_add_meaning,
     cite% Noctium.Verification.ScalarLowering.cached_mul_meaning,
     cite% Noctium.Verification.ScalarCache.cached_testEq_meaning,
     cite% Noctium.Verification.ScalarCache.cached_neg_meaning,
     cite% Noctium.Verification.ScalarCache.cached_not_meaning,
     cite% Noctium.Verification.ScalarCache.cached_select_meaning,
     cite% Noctium.Verification.ScalarCache.cached_hash_meaning]},
  {id := "totalize-active", direction := "both", scope := "scalar expression under an active guard"
   cited := [cite% Noctium.Verification.GuardedScalarTotalization.eval_active_value]},
  {id := "range-dedup-array", direction := "both", scope := "one decoded instruction array"
   cited := [cite% Noctium.Verification.RangeDedupKernel.parsed_range_run_preserves_kernel]
   openPremises := ["sourceDecoded and runDecoded for the emitted array"]},
  {id := "assertion-dedup-array", direction := "both", scope := "one decoded instruction array"
   cited := [cite% Noctium.Verification.RangeDedup.removeDuplicateAssertions_preserves_decoded]
   openPremises := ["decoded for the emitted array"]},
  {id := "comparison-reuse", direction := "both"
   scope := "scalar entrypoint built with range and assertion rewrites"
   cited := [cite%
     Noctium.Verification.RangeDedupAcceptedEntrypoint.lowerEntrypoint_comparison_preserves_scalarCall_kernel]}]

section
open Noctium.Verification
open Noctium.Backend

def scalarOutput (output : Noctium.Output) : Bool :=
  output.ty matches .native | .bool | .uint _ &&
    (ScalarExpressionAdmission.certify output.value).isSome

def scalarCircuit (circuit : Circuit) : Bool :=
  circuit.outputs.all scalarOutput &&
    circuit.constraints.all fun value => (ScalarExpressionAdmission.certify value).isSome

def circuitClaims (circuit : Circuit) (json : Json) : List String :=
  if scalarCircuit circuit && (NativeRelationJson.decode json).isOk then
    ["circuit-reverse", "circuit-forward"]
  else []

def artifactBytes (json : Json) : List UInt8 := (json.pretty ++ "\n").toUTF8.data.toList

def unguardedClaims (state : List StateDecl) (entry : Entrypoint) (json : Json) :
    Except String (List String) := do
  let call ← NativeRelationJson.decodeScalarCall json
  let rows ← Native.arrayField json "instructions"
  unless ScalarValidationOpcodeProfile.checkedScalarOpcodeProfile
      rows.toList.zipIdx call.body.instructions do throw "opcode profile"
  let pruned := Noctium.Passes.pruneEntrypoint entry
  let expected ← (Native.expectedEntrypoint state pruned).mapError (·.message)
  unless (expected.rawInputs ++ expected.inputs).all (!·.ty.isForeign) &&
      expected.inputs.all (·.activityGuard == none) do throw "input schema"
  return "entrypoint-reverse" :: if entry.returns.isEmpty then ["entrypoint-forward"] else []

def guardedClaims (state : List StateDecl) (entry : Entrypoint) (json : Json) :
    Except String (List String) := do
  let bytes := artifactBytes json
  discard (GuardedZkirArtifact.check bytes json)
  let pruned := Noctium.Passes.pruneEntrypoint entry
  let plan ← (Impact.lower state pruned).mapError (·.message)
  let certified (value : Expr .bool) := (ScalarExpressionAdmission.certify value).isSome
  unless entry.effectGuards.all (Option.all certified) do throw "guard scope"
  let statement := Noctium.Compiler.nativePlanJson Noctium.TargetProfile.selected321 `Inventory
    state none pruned plan false
  let reverse := plan.guards.all certified &&
    ImpactPlanStatementAgreement.admitsScalarPlan (fun _ => some 3) plan &&
    ImpactPlanStatementAgreement.matchesBytes 1000000 (artifactBytes statement) statement
  return (if reverse then ["guarded-reverse"] else []) ++ ["guarded-forward-conditional"]

/-- Every premise that depends only on the program is decided here on the emitted artifact. -/
def entrypointClaims (state : List StateDecl) (entry : Entrypoint) (json : Json) : List String :=
  if scalarCircuit entry.circuit && entry.returns.all scalarOutput &&
      entry.effects.all fun effect => (certifyEffect state effect).isSome then
    let attempt := if entry.effectGuards.all Option.isNone then unguardedClaims else guardedClaims
    (attempt state entry json).toOption.getD []
  else []
end

inductive Outcome where
  | admitted (claims : List String) (defaultRewritesUnchanged : Bool)
  | refused (message : String)
  deriving BEq, Hashable

structure Row where
  surface : String
  op : String
  context : String
  target : String := "3.2.1"
  labels : List String
  outcome : Outcome

def Row.combination (row : Row) : String := String.intercalate ", " row.labels

def publicInputs (inputs : List (String × Ty)) : List Noctium.Input :=
  inputs.eraseDups.map fun (name, ty) => {name, ty, visibility := .«public»}

def decide' (result : Except Diagnostic Outcome) : Outcome :=
  match result with
  | .ok outcome => outcome
  | .error diagnostic => .refused diagnostic.message

def circuitOutcome (circuit : Circuit) : Outcome := decide' do
  let json ← Noctium.Backend.Zkir.lowerCircuit circuit
  let shipped ← Noctium.Backend.Zkir.lowerCircuit circuit .rangeAndAssertions
  return .admitted (circuitClaims circuit json) (shipped == json)

/-- The local continuation target has its own lowering functions and no whole-call theorem. -/
def continuationCircuit (circuit : Circuit) : Outcome := decide' do
  discard (Noctium.Backend.Zkir.lowerCircuitContinuation circuit)
  return .admitted [] true

def continuationEntrypoint (state : List StateDecl) (entry : Entrypoint) : Outcome := decide' do
  let contract : Contract := {name := "Inventory", state, entrypoints := [entry]}
  contract.validate Capabilities.sourceContinuation330
  Noctium.Disclosure.contract contract
  discard (Noctium.Backend.Zkir.lowerEntrypointContinuation state entry)
  return .admitted [] true

/-- Record the continuation target only where its verdict differs. -/
def withContinuation (selected : Row) (continuation : Unit → Outcome) : List Row :=
  match selected.outcome, continuation () with
  | .admitted .., .admitted .. => [selected]
  | .refused left, right@(.refused message) =>
    if left == message then [selected]
    else [selected, {selected with target := "3.3", outcome := right}]
  | _, right => [selected, {selected with target := "3.3", outcome := right}]

def entrypointOutcome (state : List StateDecl) (entry : Entrypoint) : Outcome := decide' do
  let contract : Contract := {name := "Inventory", state, entrypoints := [entry]}
  contract.validate Capabilities.source
  Noctium.Disclosure.contract contract
  let json ← Noctium.Backend.Zkir.lowerEntrypoint state entry
  let shipped ← Noctium.Backend.Zkir.lowerEntrypoint state entry .rangeAndAssertions
  return .admitted (entrypointClaims state entry json) (shipped == json)

def expressionRows (built : Built (Sigma Expr)) : List Row :=
  let ⟨ty, value⟩ := built.value
  let output : Noctium.Output := {name := "r", ty, value}
  let inputs := publicInputs built.inputs
  let circuit : Circuit := {name := "probe", inputs}
  let entry : Entrypoint := {name := "probe", circuit}
  let state : List StateDecl := [{name := "s", kind := .cell ty}]
  let row context outcome : Row :=
    {surface := "expression", op := built.op, context, labels := built.labels, outcome}
  let entrypoint context state entry := withContinuation
    (row context (entrypointOutcome state entry)) fun _ => continuationEntrypoint state entry
  let output := {circuit with outputs := [output]}
  withContinuation (row "circuit output" (circuitOutcome output))
      (fun _ => continuationCircuit output) ++
    entrypoint "entrypoint return" [] {entry with returns := output.outputs} ++
    entrypoint "stored" state {entry with effects := [.writeCell "s" ty value]} ++
    entrypoint "guarded store" state {entry with
      circuit := {circuit with inputs := inputs ++ publicInputs [("active", .bool)]}
      effects := [.writeCell "s" ty value], effectGuards := [some (.ref "active")]}

/-! ### Ledger effects -/

/-- Combinations of two types are probed along the axes and diagonal of the full product.
`separable` checks that Map admission has no other interaction. -/
def star (types : List Ty) : Bool :=
  let other := types.filter (· != .native)
  other.length ≤ 1 || other.length == types.length && other.eraseDups.length == 1

structure Schema where
  label : String
  kind : StateKind
  path : List Ty
  leaf : List Ty
  sealed : Bool := false
  coin : Bool := false

def Schema.state (schema : Schema) : List StateDecl :=
  [{name := "s", kind := schema.kind, sealed := schema.sealed}]

section
/-- The value below a Map constructor is a scalar here. `schemas` adds the other families. -/
local instance : Probe LedgerValueType where
  args _ := .ok (tyGrid.map fun ty =>
    {value := .scalar ty, labels := [s!"value={tyLabel ty}"], types := [ty]})
def ledgerValues : Slot → Except String (List (Built LedgerValueType)) :=
  probes% LedgerValueType id
end
instance : Probe LedgerValueType where args := nested ledgerValues

def wrap (path : List Ty) (value : LedgerValueType) : LedgerValueType := path.foldr .map value

/-- Root states, their sealed forms, and every value family below one or two Map parents. -/
def schemas (coin : Bool) : Except String (List Schema) := do
  let slot : Slot := {constructor := "", binder := "", coin}
  let label (op : String) (labels : List String) := String.intercalate " " (op :: labels)
  let root : List (Built StateKind) ← (probes% StateKind id) slot
  let leaves ← ledgerValues slot
  let keys (path : List Ty) := String.intercalate ", " (path.map tyLabel)
  let paths := [.bytes 32, .bytes 32] :: tyGrid.map ([·])
  let root := root.filter (star ·.types) |>.map fun built =>
    {label := label built.op built.labels, kind := built.value, path := [], leaf := built.types}
  let sealedRoot := root.filter (·.leaf.all (· == .native)) |>.map fun (schema : Schema) =>
    {schema with label := "sealed " ++ schema.label, sealed := true}
  let below := paths.flatMap fun path => leaves.filterMap fun built =>
    if star (path ++ built.types) ||
        built.types.all (· == .native) && path.all (· == .bytes 32) then
      some {
        label := s!"tree {label built.op built.labels} under [{keys path}]"
        kind := .tree (wrap path built.value), path, leaf := built.types}
    else none
  return (root ++ sealedRoot ++ below).map fun (schema : Schema) =>
    {schema with coin := coin && schema.label.contains "coin"}

/-- A schema on its own, in a contract whose entrypoint does nothing. -/
def schemaRow (schema : Schema) : Row := {
  surface := "state", op := "declaration", context := "contract", labels := [schema.label]
  outcome :=
    match entrypointOutcome schema.state {name := "probe", circuit := {name := "probe"}} with
    | .admitted _ unchanged => .admitted [] unchanged
    | refused => refused}

/-- Coin effects name the entry key apart from the parent path, so coin schemas also match one
key deeper. Mismatched state families are probed at root, or under one Bytes32 key,
with Native leaves. -/
def Schema.fits (schema : Schema) (path types : List Ty) : Bool :=
  schema.coin && (schema.path == path ++ types ||
    schema.path == path ++ [.bytes 32] && types.all (· == .bytes 32)) ||
  schema.path.isPrefixOf path &&
    let remaining := path.drop schema.path.length ++ types
    schema.leaf == remaining || schema.leaf == remaining ++ [.native] ||
      schema.leaf.all (· == .native) && types.all (· == .native) &&
        (path.isEmpty || path == [.bytes 32])

def effects (slot : Slot) : Except String (List (Built Effect)) := (probes% Effect id) slot

/-- The state a paged upload binding reserves, as `Entrypoint.validateEffectPrechecks` lists it. -/
def pagedState : List StateDecl := [
  {name := "s", kind := .cell .opaqueBytes}, {name := "pages", kind := .map .native (.bytes 31)},
  {name := "marker", kind := .cell .bool}]
def pagedStateV2 : List StateDecl := [
  ("s", .cell .opaqueBytes), ("pages", .map .native (.bytes 1023)), ("marker", .cell .bool),
  ("owner", .cell (.bytes 32)), ("ownerIsContract", .cell .bool), ("session", .cell (.bytes 32)),
  ("cursor", .cell (.uint uint64)), ("logicalLength", .cell (.uint uint64)),
  ("lane0", .cell .native), ("lane1", .cell .native), ("lane2", .cell .native),
  ("pendingRatePresent", .cell .bool), ("pendingRateField", .cell .native),
  ("rawCarry", .cell (.bytes 30)), ("carryLength", .cell (.uint uint8)),
  ("expectedRoot", .cell .native)].map fun (name, kind) => {name, kind}

def pagedBindingV2 : Noctium.PagedOpaqueV2Binding := {
  root := "s", pages := "pages", marker := "marker", owner := "owner"
  ownerIsContract := "ownerIsContract", session := "session", cursor := "cursor"
  logicalLength := "logicalLength", lane0 := "lane0", lane1 := "lane1", lane2 := "lane2"
  pendingRatePresent := "pendingRatePresent", pendingRateField := "pendingRateField"
  rawCarry := "rawCarry", carryLength := "carryLength", expectedRoot := "expectedRoot"}

/-- Supply the state, binding and operand names that a paged effect fixes. -/
def pagedProbe (effect : Effect) : Option (List StateDecl × Entrypoint) :=
  let entry : Entrypoint := {name := "probe", circuit := {name := "probe"}, effects := [effect]}
  let v1 := {entry with pagedBindings := [{root := "s", pages := "pages", marker := "marker"}]}
  match effect with
  | .readPublishedOpaque .. => some (pagedState, v1)
  | .publishPagedOpaque root pages _ _ => some (pagedState, {v1 with
      circuit := {v1.circuit with
        inputs := publicInputs [("rawPage", .bytes 31), ("rootField", .native)]}
      effects := [.publishPagedOpaque root pages (.ref "rawPage") (.ref "rootField")]})
  | .beginPagedOpaqueV2 .. | .stagePagedOpaqueV2 .. | .finalizePagedOpaqueV2 .. =>
    some (pagedStateV2, {entry with pagedBindingsV2 := [pagedBindingV2]})
  | _ => none

def effectRows (schemas : List Schema) (built again : Built Effect) : List Row :=
  let row context labels outcome : Row :=
    {surface := "effect", op := built.op, context, labels := built.labels ++ labels, outcome}
  match pagedProbe built.value with
  | some (state, entry) =>
    let probe context (entry : Entrypoint) := withContinuation
      (row context [] (entrypointOutcome state entry)) fun _ => continuationEntrypoint state entry
    let entry := {entry with circuit := {entry.circuit with
      inputs := publicInputs (("active", .bool) :: built.inputs) ++ entry.circuit.inputs}}
    probe "unguarded" entry ++ probe "guarded" {entry with effectGuards := [some (.ref "active")]}
  | none =>
    let stateless := !built.usesState
    let schemas := if stateless then schemas.take 1
      else schemas.filter (·.fits built.path built.types)
    schemas.flatMap fun schema =>
      let state := schema.state
      let inputs := publicInputs (("active", .bool) :: built.inputs)
      let entry : Entrypoint := {name := "probe", circuit := {name := "probe", inputs}}
      let row context := row context (if stateless then [] else ["state=" ++ schema.label])
      [row "unguarded" (entrypointOutcome state {entry with effects := [built.value]}),
        row "guarded" (entrypointOutcome state
          {entry with effects := [built.value], effectGuards := [some (.ref "active")]}),
        row "repeated" (entrypointOutcome state {entry with effects := [built.value, again.value]})]

/-- Run a pure row producer for each value on the shared thread pool. -/
def parallel (values : List α) (rows : α → List β) : List β :=
  let tasks := values.map fun value => Task.spawn fun _ => rows value
  tasks.flatMap (·.get)

def stateRows : Except String (List Row) := do
  let schemas ← [false, true].mapM schemas
  return parallel schemas.flatten fun schema => [schemaRow schema]

/-- Effects run only against schemas that are admitted on their own. The rest are `state` rows. -/
def allEffectRows : Except String (List Row) := do
  return (← [false, true].mapM fun coin => do
    let slot : Slot := {constructor := "", binder := "", coin}
    let pairs := (← effects slot).zip (← effects {slot with salt := "2"})
    let schemas := (← schemas coin).filter fun schema =>
      (schemaRow schema).outcome matches .admitted ..
    let kept := pairs.filter fun (built, _) => star (built.path ++ built.types)
    return parallel kept fun (built, again) => effectRows schemas built again).flatten

/-- `star` leaves out Map pairs of two different types. Check that writing such a pair is
admitted exactly when each type is admitted beside Native. -/
def separable : Bool :=
  let admits (key value : Ty) :=
    let name := operandName "operand"
    let entry : Entrypoint := {
      name := "probe"
      circuit := {name := "probe", inputs := publicInputs [(name key, key), (name value, value)]}
      effects := [.writeMap "s" key value (.ref (name key)) (.ref (name value))]}
    entrypointOutcome [{name := "s", kind := .map key value}] entry matches .admitted ..
  tyGrid.all fun key => tyGrid.all fun value =>
    admits key value == (admits key .native && admits .native value)

/-! ### Helper terms and statements

A helper compiles to the typed IR first. No theorem relates that step to the native relation, so
helper rows never carry a claim. -/

open Noctium.Helpers (Term Statement Program Declaration ResultType CurveOp BytesOp)

def termOperand (binder : String) (ty : Ty) : Arg Term :=
  {value := .ref (operandName binder ty), inputs := [(operandName binder ty, ty)]}

instance : Probe Term where
  args slot := .ok [{termOperand slot.binder slot.operand with
    labels := [s!"{slot.binder}={tyLabel slot.operand}"]}]
instance : Probe (Option Term) where args _ := constant none
instance : Probe (List Term) where args _ := constant []
instance : Probe (List Statement) where args _ := constant [.evaluate .unit]
instance : Probe (List Ty) where args _ := constant (recordTypes.map (·.2))
instance : Probe Noctium.NominalUIntType where
  args _ := constant {name := "Inventory.Nominal", maximum := uint64}
instance : Probe Noctium.ScalarPolicy.Binary where
  args := nested (probes% Noctium.ScalarPolicy.Binary id)
instance : Probe Noctium.Helpers.FabDigest where
  args := nested (probes% Noctium.Helpers.FabDigest id)
instance : Probe Noctium.Helpers.EffectKind where
  args := nested (probes% Noctium.Helpers.EffectKind id)
instance : Probe CurveOp where args := nested (probes% Noctium.Helpers.CurveOp id)
instance : Probe BytesOp where args := nested (probes% Noctium.Helpers.BytesOp id)
instance : Probe Noctium.Types.Projection where args := nested (probes% Noctium.Types.Projection id)
instance : Probe ResultType where args slot := .ok (tyGrid.map fun ty =>
  {value := .scalar ty, labels := [s!"{slot.binder}={tyLabel ty}"], types := [ty]})

def recordTerm : Arg Term := {
  value := .composite record (recordTypes.map fun (name, ty) => (termOperand name ty).value)
  inputs := recordTypes.flatMap fun (name, ty) => (termOperand name ty).inputs}

def pairTerm (type : Noctium.Types.CompositeType) (ty : Ty) : Arg Term :=
  let operands := [termOperand "x" ty, termOperand "y" ty]
  {value := .composite type (operands.map (·.value)), inputs := operands.flatMap (·.inputs)}
def vectorTerm : Arg Term := pairTerm (.vector 2 (.scalar .native)) .native

/-- An aggregate of the kind each projection reads. -/
def projected : Noctium.Types.Projection → Arg Term
  | .tupleIndex _ => pairTerm (.tuple [.scalar .native, .scalar .native]) .native
  | .field _ => recordTerm
  | .vectorIndex _ => vectorTerm
  | .byteIndex _ => pairTerm (.bytes 2) (.uint uint8)
  | .enumTag | .enumField .. => {
    value := .composite choice [.uint (2 ^ 32 - 1) 0, (termOperand "x" .native).value]
    inputs := (termOperand "x" .native).inputs}

def signed (signature : List Ty) (apply : List Term → Term) (built : Built Term) : Built Term :=
  let operands := signature.zipIdx.map fun (ty, index) => termOperand s!"argument{index}" ty
  {built with value := apply (operands.map (·.value)), inputs := operands.flatMap (·.inputs)}

/-- Give arguments of a fixed shape to the constructors whose operands are not independent. -/
def shapeTerm (operand : Ty) (built : Built Term) : Built Term :=
  let selected (value : Term) := {built with
    value, inputs := built.inputs.drop 1 ++ [("active", .bool)], labels := built.labels.drop 1}
  match built.value with
  | .ref _ =>
    let term := termOperand "value" operand
    {built with value := term.value, inputs := term.inputs, labels := [s!"ty={tyLabel operand}"]}
  | .select _ yes no => selected (.select (.ref "active") yes no)
  | .ite _ yes no => selected (.ite (.ref "active") yes no)
  | .curve (.hashToCurve arity) _ =>
    signed (List.replicate arity .native) (.curve (.hashToCurve arity)) built
  | .curve operation _ => signed operation.signature.1 (.curve operation) built
  | .bytes operation _ =>
    let operation := match operation with
      | .bytesLiteral length _ => .bytesLiteral length (List.replicate length 1)
      | operation => operation
    let signature := (List.range 4).findSome? fun count => (operation.signature count).toOption
    signed ((signature.map (·.1)).getD [.native]) (.bytes operation) built
  | .composite .. => {built with value := recordTerm.value, inputs := recordTerm.inputs}
  | .project _ projection =>
    let aggregate := projected projection
    {built with
      value := .project aggregate.value projection, inputs := aggregate.inputs
      labels := built.labels.drop 1}
  | .index _ index =>
    {built with
      value := .index vectorTerm.value index, inputs := vectorTerm.inputs ++ built.inputs
      labels := built.labels.drop 1}
  | .foreignConstant kind _ =>
    {built with value := .foreignConstant kind (List.replicate kind.encodedFieldCount 0)}
  | .call name _ => signed [.native] (.call name) built
  | .witnessCall site name _ => signed [.native] (.witnessCall site name) built
  | _ => built

def terms (operand : Ty) : Except String (List (Built Term)) := do
  let built ← (probes% Noctium.Helpers.Term id) {constructor := "", binder := "", operand}
  return built.map (shapeTerm operand)

/-- Give each operand the type its statement declares. Other operands keep the probed type. -/
def shapeStatement (built : Built Statement) : Built Statement :=
  let typed (operands : List (String × Ty)) (apply : List Term → Statement) :=
    let operands := operands.map fun (name, ty) => termOperand name ty
    {built with
      value := apply (operands.map (·.value)), inputs := operands.flatMap (·.inputs)
      labels := built.labels.filter fun label =>
        !["value", "key", "payload", "digest", "address", "entryPointHash", "commitment"].any
          fun operand => label.startsWith (operand ++ "=")}
  let one (operands : List Term) := operands.headD .unit
  match built.value with
  | .bind name (.scalar ty) _ => typed [("value", ty)] (.bind name (.scalar ty) <| one ·)
  | .stage capability key (.scalar ty) _ =>
    typed [("value", ty)] (.stage capability key (.scalar ty) <| one ·)
  | .writeCell state ty _ => typed [("value", ty)] (.writeCell state ty <| one ·)
  | .readMap state destination key value _ =>
    typed [("key", key)] (.readMap state destination key value <| one ·)
  | .readMember state destination key value _ =>
    typed [("key", key)] (.readMember state destination key value <| one ·)
  | .writeMap state key value _ _ =>
    typed [("key", key), ("value", value)] fun operands =>
      .writeMap state key value (operands.getD 0 .unit) (operands.getD 1 .unit)
  | .emitEvent kind _ => typed [("payload", .bytes kind.payloadSize)] (.emitEvent kind <| one ·)
  | .claimShielded kind _ => typed [("digest", .bytes 32)] (.claimShielded kind <| one ·)
  | .claimContractCall .. =>
    typed [("address", .bytes 32), ("entryPointHash", .bytes 32), ("commitment", .native)]
      fun operands => .claimContractCall (operands.getD 0 .unit) (operands.getD 1 .unit)
        (operands.getD 2 .unit)
  | _ => built

def statements (operand : Ty) : Except String (List (Built Statement)) := do
  let built ← (probes% Noctium.Helpers.Statement id) {constructor := "", binder := "", operand}
  return built.map shapeStatement

/-- Fixed-shape constructors repeat for every operand type. Keep one probe per label. -/
def distinct (built : List (Built α)) : List (Built α) :=
  (built.foldl (init := ((∅ : Std.HashSet (String × List String)), #[])) fun (seen, kept) value =>
    if seen.contains (value.op, value.labels) then (seen, kept)
    else (seen.insert (value.op, value.labels), kept.push value)).2.toList

def provider : Noctium.Helpers.WitnessSignature := {
  name := "provider", operation := "inventory.provider.v1", capability := "private"
  parameters := [{name := "value", type := .scalar .native}], result := .scalar .native}

def helperProgram (inputs : List (String × Ty)) (body : List Statement) (state : List StateDecl)
    (info : Noctium.Helpers.TermInfo) (witnesses : List Noctium.Helpers.WitnessSignature := []) :
    Program :=
  let inputs := (inputs ++ [("active", Ty.bool)]).eraseDups
  let fallback := match info.ty with | .scalar ty => [("fallback", ty)] | _ => []
  let aggregate := match info.ty with
    | .composite type => [("fallback", type)]
    | _ => []
  let main : Declaration := {
    id := ⟨0, 0⟩, name := "main", body, result := info.ty
    nominalUIntResult := info.nominalUInt, nominalFieldResult := info.nominalField
    parameters := (inputs ++ fallback).map (fun (name, ty) => {name, ty}) ++
      aggregate.map fun (name, _) => {name, ty := .native}
    compositeParameters := aggregate
    nominalUIntParameters := info.nominalUInt.toList.map (("fallback", ·))
    nominalFieldParameters := info.nominalField.toList.map (("fallback", ·))}
  let callee : Declaration := {
    id := ⟨0, 1⟩, name := "callee", parameters := [{name := "value", ty := .native}]
    result := .scalar .native, body := [.return (some (.ref "value"))]}
  {declarations := [main, callee], composites := recordEnvironment, ledger := state
   witnesses
   exports := [{name := "main", target := ⟨0, 0⟩, inputs := publicInputs (inputs ++ fallback)
                compositeInputs := aggregate.map fun (name, type) =>
                  {name, type, visibility := .«public»}}]}

def pureOutcome (program : Program) : Outcome := decide' do
  let circuit ← Noctium.Helpers.compile program "main"
  discard (Noctium.Backend.Zkir.lowerCircuit circuit .rangeAndAssertions)
  return .admitted [] true

def hostedOutcome (program : Program) : Outcome := decide' do
  discard (Noctium.Witness.compile program "main")
  return .admitted [] true

def ledgerOutcome (program : Program) : Outcome := decide' do
  let (entry, _) ← Noctium.Witness.compileStateEntrypointWithWitness program "main" program.ledger
  let contract : Contract := {name := "Inventory", state := program.ledger, entrypoints := [entry]}
  contract.validate Capabilities.source
  Noctium.Disclosure.contract contract
  discard (Noctium.Backend.Zkir.lowerEntrypoint program.ledger entry .rangeAndAssertions)
  return .admitted [] true

def portableOutcome (program : Program) : Outcome := decide' do
  discard (Noctium.Control.compile program "main")
  return .admitted [] true

def helperRows (surface op : String) (labels : List String) (program : List Statement → Program)
    (shapes : List (String × List Statement)) : List Row :=
  shapes.flatMap fun (shape, body) =>
    let program := program body
    let row target outcome : Row :=
      {surface, op, context := s!"{target}, {shape}", labels, outcome}
    [row "pure helper" (pureOutcome program), row "hosted helper" (hostedOutcome program),
      row "ledger helper" (ledgerOutcome program),
      row "portable helper" (portableOutcome program)]

def active : Term := .ref "active"

/-- Nominal labels are source metadata that `Helpers.infer` does not return. -/
def nominal (value : Term) (info : Noctium.Helpers.TermInfo) : Noctium.Helpers.TermInfo :=
  match value with
  | .castNominalUInt target _ => {info with nominalUInt := some target}
  | .castNominalField target _ => {info with nominalField := some target}
  | _ => info

def isPrivate : Term → Bool
  | .witness .. | .witnessCall .. | .effect .. => true
  | _ => false

def termRows (built : Built Term) : List Row :=
  let witnesses := if built.value matches .witnessCall .. then [provider] else []
  let environment := (("active", Ty.bool) :: built.inputs).eraseDups.map fun (name, ty) =>
    (name, ResultType.scalar ty)
  let blank := helperProgram built.inputs [.return none] [] {ty := .unit} witnesses
  match Noctium.Helpers.infer blank 0 environment {} built.value with
  | .error diagnostic =>
    [{surface := "helper term", op := built.op, context := "typing", labels := built.labels
      outcome := .refused diagnostic.message}]
  | .ok info =>
    let info := nominal built.value info
    let fallback : Statement := .return (some (if info.ty == .unit then .unit else .ref "fallback"))
    let rows labels (value : Term) :=
      let result : Statement := .return (some value)
      helperRows "helper term" built.op (built.labels ++ labels)
        (fun body => helperProgram built.inputs body [] info witnesses) [
          ("straight", [result]),
          ("branch", [.branch active [result] [fallback]]),
          ("loop", [.forRange "i" 0 2 [.evaluate value], fallback]),
          ("after conditional return", [.branch active [fallback] [], result])]
    if isPrivate built.value then
      rows ["undisclosed"] built.value ++ rows ["disclosed"] (.disclose {} built.value)
    else rows [] built.value

def statementRows (built : Built Statement) : List Row :=
  let state : List StateDecl := match built.value with
    | .readCell _ _ ty | .writeCell _ ty _ => [{name := "s", kind := .cell ty}]
    | .readMap _ _ key value _ | .readMember _ _ key value _ | .writeMap _ key value _ _ =>
      [{name := "s", kind := .map key value}]
    | _ => []
  let statement := built.value
  helperRows "helper statement" built.op built.labels
    (fun body => helperProgram built.inputs body state {ty := .unit}) [
      ("straight", [statement]),
      ("branch", [.branch active [statement] []]),
      ("loop", [.forRange "i" 0 2 [statement]]),
      ("after conditional return", [.branch active [.return none] [], statement])]

/-- Operands of one constructor share a type, since a mismatch is a typing error. -/
def allHelperRows : Except String (List Row) := do
  let terms ← tyGrid.mapM terms
  let statements ← tyGrid.mapM statements
  return parallel (distinct terms.flatten) termRows ++
    parallel ((distinct statements.flatten).filter (star ·.types)) statementRows

/-! ### Compiler passes -/

/-- A new rewrite mode fails this match. The other passes have no enumeration to read. -/
def rewriteClaims : Noctium.Backend.Zkir.Rewrites → List String
  | .disabled => []
  | .rangeAndAssertions => ["range-dedup-array", "assertion-dedup-array"]
  | .includingComparisons => ["comparison-reuse"]

def passRows : Except String (List Row) := do
  let rewrites : List (Built Noctium.Backend.Zkir.Rewrites) ←
    (probes% Noctium.Backend.Zkir.Rewrites id) {constructor := "", binder := ""}
  let row op labels claims : Row :=
    {surface := "pass", op, context := "compiler", labels, outcome := .admitted claims true}
  return rewrites.map (fun built => row "rewrites" [built.op] (rewriteClaims built.value)) ++ [
    row "prune" [] ["prune"], row "guard totalization" ["active guard"] ["totalize-active"],
    row "guard totalization" ["inactive guard"] [],
    row "literal folding" ["scalar expression"] ["scalar-folding"],
    row "common subexpression reuse" ["scalar and transient hash rows"] ["scalar-reuse"],
    row "common subexpression reuse" ["curve, byte, foreign-field and other hash rows"] [],
    row "byte packing" [] [], row "byte leaf and slice reuse" [] [],
    row "Jubjub coordinate reuse" [] []]

def Claim.toJson (claim : Claim) : Json := .mkObj [
  ("id", claim.id), ("direction", claim.direction), ("scope", claim.scope),
  ("theorems", .arr (claim.cited.map fun cited => Json.mkObj [
    ("name", cited.name), ("premises", Lean.toJson cited.premises)]).toArray),
  ("openPremises", Lean.toJson claim.openPremises)]

def Row.toJson (row : Row) : Json :=
  let (diagnostic, claims, unchanged) := match row.outcome with
    | .admitted claims unchanged => (Json.null, claims, unchanged)
    | .refused message => (Lean.toJson message, [], true)
  .mkObj [("surface", row.surface), ("op", row.op), ("context", row.context),
    ("target", row.target), ("combination", row.combination), ("diagnostic", diagnostic),
    ("claims", Lean.toJson claims),
    ("shippedUnchanged", unchanged)]

end CompositionInventory

open CompositionInventory in
/-- Print the derived inventory as JSON lines: the claims first, then one row per probe. -/
def main : IO Unit := do
  unless separable do
    throw (IO.userError "Map key and value admission interact: probe the full product")
  let rows ← IO.ofExcept do
    return parallel (← expressions) expressionRows ++ (← stateRows) ++ (← allEffectRows) ++
      (← allHelperRows) ++ (← passRows)
  -- The plain and coin record passes share every probe that uses neither record.
  let rows := (rows.foldl (init := ((∅ : Std.HashSet String), #[])) fun (seen, kept) row =>
    let key := row.toJson.compress
    if seen.contains key then (seen, kept) else (seen.insert key, kept.push key)).2
  IO.println (Json.mkObj [("claims", .arr (claims.map Claim.toJson).toArray)]).compress
  for row in rows do IO.println row
