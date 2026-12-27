import Noctium.Helpers
import Noctium.Verification.ReuseAccess

/-!
Reference semantics for helper programs over Native, Bool and UInt values and
aggregates of them. `Helpers.Program` is what the elaborator hands to the
compiler. This module runs it directly: calls bind their arguments, loops
iterate, and branches run one arm. It has no lets, activity guards or
constraints.

The interpreter is written once over a `Machine` of primitive steps. `concrete`
runs it on numbers and a ledger state. `HelperSymbolic` runs the same code on
terms, so both follow the same program structure by construction.

Name resolution and the type of a conditional use the compiler's own functions.
-/

namespace Noctium.Verification.HelperSource

open Helpers

/-- Resolve private helper functions by their real names. -/
elab "open_helpers " names:ident+ : command => do
  ReuseAccess.openPrivate `Noctium.Helpers `Noctium.Helpers names

open_helpers resolveUnchecked inferTerm aggregateInputName

/-- `failed` rejects a run. `unsupported` means the program lies outside this
semantics or ran out of fuel, so nothing is said about it. -/
inductive Fault where
  | failed (message : String)
  | unsupported (message : String)
  deriving Repr, BEq, DecidableEq

/-- A source value. Bool is 0 or 1. Aggregates keep their leaves in layout order. -/
inductive Val (S : Type) where
  | unit
  | scalar (ty : Ty) (value : S)
  | composite (type : Types.CompositeType) (leaves : List S)
  deriving Repr

namespace Val

variable {S T : Type}

def type : Val S → ResultType
  | .unit => .unit
  | .scalar ty _ => .scalar ty
  | .composite type _ => .composite type

def leaves : Val S → List S
  | .unit => []
  | .scalar _ value => [value]
  | .composite _ leaves => leaves

def map (f : S → T) : Val S → Val T
  | .unit => .unit
  | .scalar ty value => .scalar ty (f value)
  | .composite type leaves => .composite type (leaves.map f)

@[simp] theorem type_map (f : S → T) (value : Val S) : (value.map f).type = value.type := by
  cases value <;> rfl

@[simp] theorem leaves_map (f : S → T) (value : Val S) :
    (value.map f).leaves = value.leaves.map f := by
  cases value <;> rfl

end Val

/-- Total operations on numbers. `field` reduces modulo the field, `natural`
does not. The comparisons and connectives return 0 or 1. -/
inductive Op where
  | field (op : ScalarPolicy.Binary)
  | natural (op : ScalarPolicy.Binary)
  | eq | le | lt | and | or | xor
  deriving Repr, DecidableEq

def bit (value : Bool) : Nat := if value then 1 else 0

def Op.apply : Op → Nat → Nat → Nat
  | .field .add, a, b => (a + b) % Field.modulus
  | .field .sub, a, b => (Field.modulus + a - b) % Field.modulus
  | .field .mul, a, b => (a * b) % Field.modulus
  | .natural .add, a, b => a + b
  | .natural .sub, a, b => a - b
  | .natural .mul, a, b => a * b
  | .eq, a, b => bit (a == b)
  | .lt, a, b => bit (decide (a < b))
  | .le, a, b => bit (decide (a ≤ b))
  | .and, a, b => bit (a != 0 && b != 0)
  | .or, a, b => bit (a != 0 || b != 0)
  | .xor, a, b => bit ((a != 0) != (b != 0))

/-- The steps a program can take. Everything else in the semantics is control. -/
structure Machine (m : Type → Type) (S : Type) where
  constant : Nat → S
  op : Op → S → S → S
  /-- A Bool from a number: zero is false. -/
  boolean : S → m S
  /-- Which way a Bool goes. -/
  choose : S → m Bool
  fault : {α : Type} → Fault → m α
  poseidon : Nat → S → S → m S
  /-- A declared circuit input. -/
  input : String → Ty → S
  readCell : String → Ty → m S
  writeCell : String → Ty → S → m Unit
  readMap : String → Ty → Ty → S → m S
  readMember : String → Ty → Ty → S → m S
  writeMap : String → Ty → Ty → S → S → m Unit

def scalarTy : Ty → Bool
  | .native | .bool => true
  | .uint maximum => maximum ≤ ScalarPolicy.maxUint
  | _ => false

section Interpreter

variable {m : Type → Type} [Monad m] {S : Type} (M : Machine m S)

def failWith {α : Type} (message : String) : m α := M.fault (.failed message)
def unsupported {α : Type} (message : String) : m α := M.fault (.unsupported message)

def require (condition : S) (message : String) : m Unit := do
  if ← M.choose condition then pure () else failWith M message

def bounded (value : S) (maximum : Nat) : m Unit :=
  require M (M.op .le value (M.constant maximum)) "value exceeds its unsigned bound"

/-- An explicit cast. Narrowing is checked, and any nonzero number is true. -/
def convert (value : S) : Ty → m S
  | .native => pure value
  | .bool => M.boolean value
  | .uint maximum => do
    unless maximum ≤ ScalarPolicy.maxUint do unsupported M "unsigned bound exceeds the target"
    bounded M value maximum
    pure value
  | _ => unsupported M "cast target is outside the scalar fragment"

/-- An implicit conversion only widens, so the numbers stay the same. -/
def coerce (value : Val S) (target : ResultType) : m (Val S) :=
  if subtype value.type target then
    match value, target with
    | _, .unit => pure .unit
    | .scalar _ number, .scalar ty =>
      if scalarTy ty then pure (.scalar ty number)
      else unsupported M "value type is outside the scalar fragment"
    | .composite _ leaves, .composite type => pure (.composite type leaves)
    | _, _ => unsupported M "value kind mismatch"
  else unsupported M "implicit conversion does not widen"

def number (value : Val S) (ty : Ty) : m S := do
  match ← coerce M value (.scalar ty) with
  | .scalar _ number => pure number
  | _ => unsupported M "scalar value expected"

/-- Every leaf lies in its declared range. An enum names one variant, the fields
of that variant are admitted and the unused payload is zero. -/
def admit : Nat → Types.Layout → List S → m (List S)
  | 0, _, _ => unsupported M "layout fuel"
  | fuel + 1, layout, leaves =>
    match layout with
    | .unit => pure leaves
    | .scalar leaf =>
      match leaf, leaves with
      | .nativeField, _ :: rest => pure rest
      | .booleanField, value :: rest => do bounded M value 1; pure rest
      | .boundedUnsignedField maximum, value :: rest => do bounded M value maximum; pure rest
      | _, _ => unsupported M "layout leaf is outside the scalar fragment"
    | .tuple items => items.foldlM (fun rest item => admit fuel item rest) leaves
    | .structure _ fields => fields.foldlM (fun rest field => admit fuel field.2 rest) leaves
    | .vector length element =>
      (List.range length).foldlM (fun rest _ => admit fuel element rest) leaves
    | .bytes length .byteField =>
      if length ≤ leaves.length then do
        (leaves.take length).forM (bounded M · 255)
        pure (leaves.drop length)
      else unsupported M "layout is short of byte leaves"
    | .enumeration _ _ maximum payloadLeaves _ variants =>
      match leaves with
      | [] => unsupported M "layout is short of an enum tag"
      | tag :: rest =>
        if payloadLeaves ≤ rest.length then do
          bounded M tag maximum
          variants.zipIdx.forM fun (variant, index) => do
            if ← M.choose (M.op .eq tag (M.constant index)) then
              let padding ← variant.2.1.foldlM (fun rest field => admit fuel field.2 rest)
                (rest.take payloadLeaves)
              padding.forM fun value =>
                require M (M.op .eq value (M.constant 0)) "unused enum payload is nonzero"
          pure (rest.drop payloadLeaves)
        else unsupported M "layout is short of enum payload"
    | _ => unsupported M "layout is outside the scalar fragment"

def admitAll (compiled : Types.CompiledType) (leaves : List S) : m Unit := do
  match ← admit M (compiled.checked.layoutNodes + 1) compiled.checked.value leaves with
  | [] => pure ()
  | _ => unsupported M "aggregate has trailing leaves"

def lift {ε α : Type} (result : Except ε α) (message : String) : m α :=
  match result with
  | .ok value => pure value
  | .error _ => unsupported M message

def compiled (program : Program) (type : Types.CompositeType) : m Types.CompiledType :=
  lift M (Types.compileType program.composites type) "aggregate type does not compile"

/-- The value of a component, given the leaves of its slice. -/
def component (type : Types.CompositeType) (leaves : List S) : m (Val S) :=
  match resultTypeOfComposite type, leaves with
  | .unit, _ => pure .unit
  | .scalar ty, [value] =>
    if scalarTy ty then pure (.scalar ty value)
    else unsupported M "component type is outside the scalar fragment"
  | .scalar _, _ => unsupported M "scalar component leaf count mismatch"
  | .composite type, leaves => pure (.composite type leaves)

/-- An enum field exists only in its own variant. -/
def inVariant (layout : Types.Layout) (leaves : List S) (variant : String) : m Unit :=
  match layout, leaves with
  | .enumeration _ _ _ _ _ variants, tag :: _ =>
    match variants.findIdx? (·.1 == variant) with
    | some index =>
      require M (M.op .eq tag (M.constant index)) "enum field belongs to another variant"
    | none => unsupported M "enum projection has no variant"
  | _, _ => unsupported M "enum projection requires an enum"

/-- A projection selects a slice of the leaves. -/
def project (program : Program) (span : SourceSpan) (parent : Types.CompositeType)
    (leaves : List S) (projection : Types.Projection) : m (Val S) := do
  let selected ← lift M (projectedType program.composites span parent projection)
    "projection is ill typed"
  let layout ← compiled M program parent
  let slice ← lift M (projectionSlice layout.checked.value projection) "projection has no slice"
  match projection with
  | .enumField variant _ => inVariant M layout.checked.value leaves variant
  | _ => pure ()
  component M selected ((leaves.drop slice.1).take slice.2)

/-- The first position equal to `index`. The caller has bounded `index`, so only
the last position is left when no earlier one matches. -/
def pick (width : Nat) (leaves : List S) (index : S) : Nat → Nat → m (List S)
  | 0, position => pure ((leaves.drop (position * width)).take width)
  | later + 1, position => do
    if ← M.choose (M.op .eq index (M.constant position)) then
      pure ((leaves.drop (position * width)).take width)
    else pick width leaves index later (position + 1)

def conjunction : List S → S
  | [] => M.constant 1
  | first :: rest => rest.foldl (M.op .and) first

/-- The type each leaf term of an aggregate literal must have. -/
def leafTypes : Nat → Types.Layout → Option (List Ty)
  | 0, _ => none
  | fuel + 1, layout =>
    match layout with
    | .unit => some []
    | .scalar .nativeField => some [.native]
    | .scalar .booleanField => some [.bool]
    | .scalar (.boundedUnsignedField maximum) => some [.uint maximum]
    | .tuple items => List.flatten <$> items.mapM (leafTypes fuel)
    | .structure _ fields => List.flatten <$> fields.mapM fun field => leafTypes fuel field.2
    | .vector length element => (List.flatten ∘ List.replicate length) <$> leafTypes fuel element
    | .bytes length .byteField => some (List.replicate length .native)
    | .enumeration _ _ _ payloadLeaves _ _ => some (List.replicate (payloadLeaves + 1) .native)
    | _ => none

def common (left right : ResultType) : m ResultType :=
  match commonType left right with
  | some type => pure type
  | none => unsupported M "values have no common type"

def binary (op : ScalarPolicy.Binary) (left right : Val S) : m (Val S) :=
  match left, right with
  | .scalar (.uint a) x, .scalar (.uint b) y => do
    let maximum := match op with
      | .add => a + b
      | .sub => a
      | .mul => a * b
    unless maximum ≤ ScalarPolicy.maxUint do
      unsupported M "arithmetic result exceeds the target bound"
    if op = .sub then require M (M.op .le y x) "unsigned subtraction underflow"
    pure (.scalar (.uint maximum) (M.op (.natural op) x y))
  | left, right => do
    pure (.scalar .native (M.op (.field op) (← number M left .native) (← number M right .native)))

def equal (program : Program) (span : SourceSpan) (left right : Val S) : m (Val S) :=
  match left, right with
  | .composite a xs, .composite b ys => do
    let compiled ← lift M (checkedAggregateEquality program span a b)
      "aggregates are not comparable"
    unless xs.length = compiled.checked.expandedLeaves ∧ ys.length = xs.length do
      unsupported M "aggregate equality leaf count mismatch"
    pure (.scalar .bool (conjunction M ((xs.zip ys).map fun (x, y) => M.op .eq x y)))
  | left, right => do
    let .scalar ty ← common M left.type right.type
      | unsupported M "equality requires scalars or aggregates"
    pure (.scalar .bool (M.op .eq (← number M left ty) (← number M right ty)))

/-- Run a loop body for each index in order and stop at the first fault. -/
def iterate (body : Nat → m (Option (Val S))) : List Nat → m Unit
  | [] => pure ()
  | index :: rest => do
    if (← body index).isSome then unsupported M "a loop body cannot return"
    iterate body rest

/-- Later parameters shadow earlier ones. A helper sees its parameters only. -/
def bindParameters (declaration : Declaration) :
    List Parameter → List (Val S) → List (String × Val S) → m (List (String × Val S))
  | [], [], env => pure env
  | parameter :: parameters, value :: values, env => do
    let value ← coerce M value (declaration.parameterType parameter)
    bindParameters declaration parameters values ((parameter.name, value) :: env)
  | _, _, _ => unsupported M "argument count mismatch"

mutual

/-- Evaluate a term. Operands run from left to right. -/
def term (program : Program) : Nat → Nat → List (String × Val S) → SourceSpan → Term → m (Val S)
  | 0, _, _, _, _ => unsupported M "evaluation fuel"
  | fuel + 1, scope, env, span, value =>
    let run := term program fuel scope env span
    match value with
    | .unit => pure .unit
    | .native n =>
      if n < Field.modulus then pure (.scalar .native (M.constant n))
      else unsupported M "noncanonical literal"
    | .bool b => pure (.scalar .bool (M.constant (bit b)))
    | .uint maximum n =>
      if n ≤ maximum ∧ maximum ≤ ScalarPolicy.maxUint then
        pure (.scalar (.uint maximum) (M.constant n))
      else unsupported M "noncanonical literal"
    | .ref name =>
      match env.lookup name with
      | some value => pure value
      | none => unsupported M "unbound value"
    | .at span value => term program fuel scope env span value
    | .disclose _ value => run value
    | .binary op left right => do binary M op (← run left) (← run right)
    | .boolAnd left right => do
      let left ← run left
      let right ← run right
      pure (.scalar .bool (M.op .and (← number M left .bool) (← number M right .bool)))
    | .boolOr left right => do
      let left ← run left
      let right ← run right
      pure (.scalar .bool (M.op .or (← number M left .bool) (← number M right .bool)))
    | .boolXor left right => do
      let left ← run left
      let right ← run right
      pure (.scalar .bool (M.op .xor (← number M left .bool) (← number M right .bool)))
    | .ult left right => do
      let left ← run left
      let right ← run right
      match left, right with
      | .scalar (.uint _) x, .scalar (.uint _) y => pure (.scalar .bool (M.op .lt x y))
      | _, _ => unsupported M "order comparison requires UInt operands"
    | .eq left right => do equal M program span (← run left) (← run right)
    | .cast target value => do
      match ← run value with
      | .scalar source number =>
        if scalarTy source then pure (.scalar target (← convert M number target))
        else unsupported M "cast source is outside the scalar fragment"
      | _ => unsupported M "cast requires a scalar"
    | .castNominalUInt target value => do
      match ← run value with
      | .scalar source number =>
        if scalarTy source then
          pure (.scalar (.uint target.maximum) (← convert M number (.uint target.maximum)))
        else unsupported M "cast source is outside the scalar fragment"
      | _ => unsupported M "cast requires a scalar"
    | .castNominalField _ value => do
      match ← run value with
      | .scalar .native number => pure (.scalar .native number)
      | _ => unsupported M "nominal Field cast requires Native"
    | .select condition yes no => do
      let condition ← run condition
      let yes ← run yes
      let no ← run no
      let type ← common M yes.type no.type
      if ← M.choose (← number M condition .bool) then coerce M yes type else coerce M no type
    | .ite condition yes no => do
      let condition ← run condition
      let types := env.map fun (name, value) => (name, value.type)
      let info ← lift M (inferTerm fuel program scope types span value) "conditional is ill typed"
      let value ← if ← M.choose (← number M condition .bool) then run yes else run no
      coerce M value info.ty
    | .andThen left right => do
      if ← M.choose (← number M (← run left) .bool) then
        pure (.scalar .bool (← number M (← run right) .bool))
      else pure (.scalar .bool (M.constant 0))
    | .orElse left right => do
      if ← M.choose (← number M (← run left) .bool) then
        pure (.scalar .bool (M.constant 1))
      else pure (.scalar .bool (← number M (← run right) .bool))
    | .poseidon2 domain left right => do
      let left ← run left
      let right ← run right
      unless domain < Field.modulus do unsupported M "noncanonical hash domain"
      pure (.scalar .native
        (← M.poseidon domain (← number M left .native) (← number M right .native)))
    | .composite type leaves => do
      let compiled ← compiled M program type
      let some types := leafTypes (compiled.checked.layoutNodes + 1) compiled.checked.value
        | unsupported M "aggregate has leaves outside the scalar fragment"
      let values ← leaves.mapM run
      unless values.length = types.length do unsupported M "aggregate leaf count mismatch"
      let leaves ← (values.zip types).mapM fun (value, ty) => number M value ty
      admitAll M compiled leaves
      pure (.composite type leaves)
    | .project value projection => do
      match ← run value with
      | .composite type leaves => project M program span type leaves projection
      | _ => unsupported M "projection requires an aggregate"
    | .index value index => do
      match ← run value with
      | .composite (.vector (last + 1) element) leaves =>
        let index ← number M (← run index) .native
        bounded M index last
        let width := (← compiled M program element).checked.expandedLeaves
        component M element (← pick M width leaves index last 0)
      | _ => unsupported M "index requires a nonempty vector"
    | .call name arguments => do
      let values ← arguments.mapM run
      let declaration ← lift M (resolveUnchecked program scope name (values.map (·.type)) span)
        "call has no unique helper"
      let env ← bindParameters M declaration declaration.parameters values []
      match ← block program fuel declaration env declaration.body with
      | some value => pure value
      | none =>
        if declaration.result == .unit then pure .unit
        else unsupported M "helper ends without a result"
    | _ => unsupported M "term is outside the scalar fragment"

/-- Run statements until one returns. A branch or loop body has its own scope,
so its bindings end with it. -/
def block (program : Program) : Nat → Declaration → List (String × Val S) → List Statement →
    m (Option (Val S))
  | 0, _, _, _ => unsupported M "evaluation fuel"
  | _ + 1, _, _, [] => pure none
  | fuel + 1, declaration, env, statement :: rest =>
    let run := term program fuel declaration.id.scope env declaration.span
    let next := fun env => block program fuel declaration env rest
    match statement with
    | .bind name type value => do
      let value ← coerce M (← run value) type
      next ((name, value) :: env)
    | .evaluate value => do
      let _ ← run value
      next env
    | .assert condition _ => do
      require M (← number M (← run condition) .bool) "assertion failed"
      next env
    | .return none => some <$> coerce M .unit declaration.result
    | .return (some value) => do some <$> coerce M (← run value) declaration.result
    | .branch condition yes no => do
      let arm := if ← M.choose (← number M (← run condition) .bool) then yes else no
      match ← block program fuel declaration env arm with
      | some value => pure (some value)
      | none => next env
    | .forRange name start stop body => do
      unless stop ≤ Field.modulus do unsupported M "loop bound exceeds the field"
      iterate M (fun index => block program fuel declaration
        ((name, .scalar .native (M.constant index)) :: env) body)
        (List.range' start (stop - start))
      next env
    | .readCell state destination ty => do
      unless scalarTy ty do unsupported M "cell type is outside the scalar fragment"
      next ((destination, .scalar ty (← M.readCell state ty)) :: env)
    | .writeCell state ty value => do
      M.writeCell state ty (← number M (← run value) ty)
      next env
    | .readMap state destination keyTy valueTy key => do
      let key ← number M (← run key) keyTy
      unless scalarTy valueTy do unsupported M "map value type is outside the scalar fragment"
      next ((destination, .scalar valueTy (← M.readMap state keyTy valueTy key)) :: env)
    | .readMember state destination keyTy valueTy key => do
      let key ← number M (← run key) keyTy
      unless scalarTy valueTy do unsupported M "map value type is outside the scalar fragment"
      next ((destination, .scalar .bool (← M.readMember state keyTy valueTy key)) :: env)
    | .writeMap state keyTy valueTy key value => do
      let key ← number M (← run key) keyTy
      let value ← number M (← run value) valueTy
      M.writeMap state keyTy valueTy key value
      next env
    | _ => unsupported M "statement is outside the scalar fragment"

end

/-- The arguments of an exported helper, read from the declared inputs. -/
def arguments (program : Program) (declaration : Declaration) :
    List Parameter → List Input → List AggregateInput → m (List (Val S))
  | [], [], [] => pure []
  | parameter :: parameters, scalars, aggregates =>
    match declaration.parameterType parameter, scalars, aggregates with
    | .scalar _, input :: scalars, aggregates => do
      let rest ← arguments program declaration parameters scalars aggregates
      pure (.scalar input.ty (M.input input.name input.ty) :: rest)
    | .unit, scalars, input :: aggregates => do
      unless input.type = .unit do unsupported M "Unit input type mismatch"
      let rest ← arguments program declaration parameters scalars aggregates
      pure (.unit :: rest)
    | .composite type, scalars, input :: aggregates => do
      unless input.type = type do unsupported M "aggregate input type mismatch"
      let compiled ← compiled M program type
      let leaves := (sourceLeafPaths compiled.checked.value "").map fun path =>
        M.input (aggregateInputName input.name path) .native
      admitAll M compiled leaves
      let rest ← arguments program declaration parameters scalars aggregates
      pure (.composite type leaves :: rest)
    | _, _, _ => unsupported M "export inputs do not match its parameters"
  | [], _, _ => unsupported M "export inputs do not match its parameters"

def exported (program : Program) (entryName : String) : Option (Export × Declaration) := do
  let entry ← program.exports.find? (·.name == entryName)
  let declaration ← program.declarations.find? (·.id == entry.target)
  pure (entry, declaration)

/-- Enough for any program within the compiler's own nesting limits. -/
def fuel : Nat := 4096

def body (program : Program) (entryName : String) : m (Val S) := do
  let some (entry, declaration) := exported program entryName | unsupported M "unknown export"
  let values ← arguments M program declaration declaration.parameters entry.inputs
    entry.compositeInputs
  let env ← bindParameters M declaration declaration.parameters values []
  match ← block M program fuel declaration env declaration.body with
  | some value => pure value
  | none =>
    if declaration.result == .unit then pure .unit
    else unsupported M "helper ends without a result"

/-- The scalar inputs an export declares, aggregates as one Native per leaf. -/
def inputs (program : Program) (entry : Export) : Option (List (String × Ty)) := do
  let aggregates ← entry.compositeInputs.mapM fun input => do
    let compiled ← (Types.compileType program.composites input.type).toOption
    pure ((sourceLeafPaths compiled.checked.value "").map fun path =>
      (aggregateInputName input.name path, Ty.native))
  pure (entry.inputs.map (fun input => (input.name, input.ty)) ++ aggregates.flatten)

end Interpreter

/-! ### Running on values -/

/-- The number of a stored or supplied value, if it has the declared type and range. -/
def decode : Ty → Value → Option Nat
  | .native, .native n => if n < Field.modulus then some n else none
  | .bool, .bool b => some (bit b)
  | .uint maximum, .uint found n =>
    if maximum = found ∧ n ≤ maximum ∧ maximum ≤ ScalarPolicy.maxUint then some n else none
  | _, _ => none

def encode : Ty → Nat → Value
  | .native, n => .native n
  | .bool, n => .bool (n != 0)
  | .uint maximum, n => .uint maximum n
  | _, n => .native n

/-- The type of a stored value, without its range. A write replaces such a value. -/
def hasType : Ty → Value → Bool
  | .native, .native _ | .bool, .bool _ => true
  | .uint maximum, .uint found _ => maximum == found
  | _, _ => false

abbrev Hash := Nat → Nat → Nat → Except String Nat

/-- A run threads the ledger state. A fault leaves no successor state. -/
abbrev Run := StateT LedgerState (Except Fault)

def orFail {α : Type} (value : Option α) (message : String) : Run α :=
  match value with
  | some value => pure value
  | none => throw (.failed message)

def cellValue (state : LedgerState) (name : String) (ty : Ty) : Option Nat :=
  state.cells.lookup name >>= decode ty

def cellWritable (state : LedgerState) (name : String) (ty : Ty) : Bool :=
  (state.cells.lookup name).any (hasType ty)

def setCell (state : LedgerState) (name : String) (ty : Ty) (value : Nat) : LedgerState :=
  {state with cells := updateAssoc name (encode ty value) state.cells}

def mapValue (state : LedgerState) (name : String) (keyTy valueTy : Ty) (key : Nat) : Option Nat :=
  do decode valueTy (← (← state.maps.lookup name).lookup (encode keyTy key))

/-- Membership is defined only for a map whose entries are all well formed. -/
def mapMember (state : LedgerState) (name : String) (keyTy valueTy : Ty) (key : Nat) :
    Option Nat := do
  let entries ← state.maps.lookup name
  if entries.all fun entry => (decode keyTy entry.1).isSome && (decode valueTy entry.2).isSome then
    some (bit (entries.lookup (encode keyTy key)).isSome)
  else none

def mapWritable (state : LedgerState) (name : String) (keyTy valueTy : Ty) : Bool :=
  (state.maps.lookup name).any fun entries =>
    entries.all fun entry => hasType keyTy entry.1 && hasType valueTy entry.2

def setMap (state : LedgerState) (name : String) (keyTy valueTy : Ty) (key value : Nat) :
    LedgerState :=
  let entries := (state.maps.lookup name).getD []
  {state with maps :=
    updateAssoc name (updateAssoc (encode keyTy key) (encode valueTy value) entries) state.maps}

def inputValue (values : EvalEnv) (name : String) (ty : Ty) : Option Nat :=
  values.lookup name >>= decode ty

def hashValue (hash : Hash) (domain left right : Nat) : Option Nat :=
  match hash domain left right with
  | .ok value => if value < Field.modulus then some value else none
  | .error _ => none

def concrete (hash : Hash) (values : EvalEnv) : Machine Run Nat where
  constant := id
  op := Op.apply
  boolean value := pure (bit (value != 0))
  choose value := pure (value != 0)
  fault := throw
  poseidon domain left right := orFail (hashValue hash domain left right) "hash oracle refused"
  input name ty := (inputValue values name ty).getD 0
  readCell name ty := do orFail (cellValue (← get) name ty) "missing or malformed cell"
  writeCell name ty value := do
    if cellWritable (← get) name ty then modify (setCell · name ty value)
    else throw (.failed "missing or mistyped cell")
  readMap name keyTy valueTy key := do
    orFail (mapValue (← get) name keyTy valueTy key) "missing key or malformed value"
  readMember name keyTy valueTy key := do
    orFail (mapMember (← get) name keyTy valueTy key) "missing or malformed map"
  writeMap name keyTy valueTy key value := do
    if mapWritable (← get) name keyTy valueTy then modify (setMap · name keyTy valueTy key value)
    else throw (.failed "missing or mistyped map")

/-- Exactly the declared inputs are present, each once and in range. -/
def admitted (inputs : List (String × Ty)) (values : EvalEnv) : Bool :=
  uniqueNames (values.map Prod.fst) &&
  values.all (fun value => inputs.any (·.1 == value.1)) &&
  inputs.all (fun input => (inputValue values input.1 input.2).isSome)

/-- Token totals and claims belong to one call. -/
def startCall (state : LedgerState) : LedgerState :=
  state.resetCallEffects

/-- Run an exported helper on named inputs. -/
def run (program : Program) (entryName : String) (hash : Hash) (values : EvalEnv)
    (state : LedgerState) : Except Fault (Val Nat × LedgerState) :=
  match (exported program entryName).bind fun entry => inputs program entry.1 with
  | none => .error (.unsupported "export has no supported input list")
  | some inputs =>
    if admitted inputs values then
      body (concrete hash values) program entryName (startCall state)
    else .error (.failed "inputs are missing, undeclared or out of range")

end Noctium.Verification.HelperSource
