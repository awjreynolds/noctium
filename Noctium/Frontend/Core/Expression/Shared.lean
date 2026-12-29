import Lean.Data.EditDistance
import Noctium.AddressRole
import Noctium.Frontend.Surface.Tree
import Noctium.Helpers
import Noctium.IR
import Noctium.Modules

open Lean Elab Command Noctium

namespace Noctium

initialize noctiumNominalUIntTypeRegistry : SimplePersistentEnvExtension
    (String × Noctium.NominalUIntType) (Array (String × Noctium.NominalUIntType)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

structure NominalFieldType where
  name : String
  deriving Repr, BEq, DecidableEq

structure NominalEnumType where
  declaration : Types.EnumDecl
  deriving Repr, BEq, DecidableEq

def NominalEnumType.name (type : NominalEnumType) : String := type.declaration.id

def NominalEnumType.maximum (type : NominalEnumType) : Nat :=
  type.declaration.variants.length - 1

def NominalEnumType.valueType (type : NominalEnumType) : Ty := .uint type.maximum

def NominalEnumType.ordinalType (type : NominalEnumType) : NominalUIntType :=
  {name := type.name, maximum := type.maximum}

initialize noctiumNominalFieldTypeRegistry : SimplePersistentEnvExtension
    (String × NominalFieldType) (Array (String × NominalFieldType)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

initialize noctiumNominalEnumTypeRegistry : SimplePersistentEnvExtension
    (String × Noctium.NominalEnumType) (Array (String × Noctium.NominalEnumType)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

initialize noctiumImportedModuleTypeRegistry : SimplePersistentEnvExtension
    (String × Noctium.Modules.TypeInfo) (Array (String × Noctium.Modules.TypeInfo)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

inductive ContractInterface where
  | declared

end Noctium

namespace Noctium.Frontend.Core.Internal

structure CallInterface where
  contract : Name
  operation : String
  sourceExport? : Option (Name × String) := none
  argumentFields : List (String × Ty)
  argumentContractRefs : List (String × Name) := []
  argumentNominalUInts : List (String × NominalUIntType) := []
  argumentNominalFields : List (String × NominalFieldType) := []
  argumentViews : List (String × List (String × Ty))
  resultFields : List (String × Ty)
  resultContractRefs : List (String × Name) := []
  resultNominalUInts : List (String × NominalUIntType) := []
  resultNominalFields : List (String × NominalFieldType) := []
  resultViews : List (String × List (String × Ty))
  deriving Inhabited

structure InterfaceImplementation where
  contract : Name
  interface : Name
  deriving Inhabited

end Noctium.Frontend.Core.Internal

open Noctium.Frontend.Core.Internal

namespace Noctium

initialize callInterfaceRegistry : SimplePersistentEnvExtension CallInterface (Array CallInterface) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

initialize contractRegistry : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

initialize interfaceImplementationRegistry : SimplePersistentEnvExtension
    InterfaceImplementation (Array InterfaceImplementation) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

def nominalUIntTypeIdentifier (stx : TSyntax `nltype) : Option Syntax := do
  let `(nltype| $name:ident) := stx | none
  pure name.raw

end Noctium

namespace Noctium.Frontend.Core.Internal

def interfaceMethods (name : Name) : CommandElabM (Array CallInterface) := do
  pure ((callInterfaceRegistry.getState (← getEnv)).filter (·.contract == name))

def spellingHint (name : String) (choices : List String) : String := Id.run do
  let mut best := min 3 ((name.length + 2) / 3)
  let mut suggestion := ""
  for choice in choices do
    if let some distance := EditDistance.levenshtein name choice best then
      if distance ≤ best && (suggestion.isEmpty || distance < best) then
        best := distance
        suggestion := choice
  if suggestion.isEmpty || suggestion == name then return ""
  return s!"\nhelp: Did you mean '{suggestion}'?"

private def typeHint (name : String) : CommandElabM String := do
  let env ← getEnv
  return spellingHint name <| ["Native", "Bool", "UInt", "UIntRange", "Bytes32", "Bytes",
    "OpaqueBytes", "OpaqueString", "JubjubScalar", "JubjubPoint", "Secp256k1Base",
    "Secp256k1Scalar", "Secp256k1Point", "Secp256r1Base", "Secp256r1Scalar",
    "Secp256r1Point", "Curve25519Base", "Curve25519Scalar", "Curve25519Point"] ++
    (noctiumNominalUIntTypeRegistry.getState env).toList.map Prod.fst ++
    (noctiumNominalEnumTypeRegistry.getState env).toList.map Prod.fst ++
    (noctiumNominalFieldTypeRegistry.getState env).toList.map Prod.fst ++
    (noctiumImportedModuleTypeRegistry.getState env).toList.map Prod.fst

end Noctium.Frontend.Core.Internal

namespace Noctium

def resolveNominalUIntType (name : Name) (site : Syntax) : CommandElabM NominalUIntType := do
  let registry := noctiumNominalUIntTypeRegistry.getState (← getEnv)
  let current := ((← getCurrNamespace) ++ name).toString
  match registry.find? (·.1 == current) <|> registry.find? (·.1 == name.toString) with
  | some (_, declaration) => pure declaration
  | none =>
    let width := (name.toString.drop 4).toString
    if name.toString.toLower.startsWith "uint" && width.toNat?.isSome then
      throwErrorAt site s!"Unknown type '{name}'.\nhelp: Write UInt {width}."
    throwErrorAt site s!"unknown nominal UInt type '{name}'{← typeHint name.toString}"

def readTy (stx : TSyntax `nltype) : CommandElabM Ty :=
  match stx with
  | `(nltype| Native) => pure .native
  | `(nltype| Bool) => pure .bool
  | `(nltype| UInt $bits:num) =>
    match ScalarPolicy.sized bits.getNat with
    | .ok (.uint maximum) => pure (.uint maximum)
    | .error message => throwErrorAt stx message
    | _ => throwErrorAt stx "invalid unsigned width"
  | `(nltype| UIntRange $exclusive:num) =>
    match ScalarPolicy.bounded exclusive.getNat with
    | .ok (.uint maximum) => pure (.uint maximum)
    | .error message => throwErrorAt stx message
    | _ => throwErrorAt stx "invalid unsigned range"
  | `(nltype| Bytes32) => pure (.bytes 32)
  | `(nltype| Bytes $length:num) => do
    if length.getNat > Noctium.maxPublicBytesLength then
      throwErrorAt length s!"byte string length exceeds the maximum of {Noctium.maxPublicBytesLength}"
    pure (.bytes length.getNat)
  | `(nltype| OpaqueBytes) => pure .opaqueBytes
  | `(nltype| OpaqueString) => pure .opaqueString
  | `(nltype| JubjubScalar) => pure .jubjubScalar
  | `(nltype| JubjubPoint) => pure .jubjubPoint
  | `(nltype| Secp256k1Base) => pure (.foreign (.base .secp256k1))
  | `(nltype| Secp256k1Scalar) => pure (.foreign (.scalar .secp256k1))
  | `(nltype| Secp256k1Point) => pure (.foreign (.point .secp256k1))
  | `(nltype| Secp256r1Base) => pure (.foreign (.base .secp256r1))
  | `(nltype| Secp256r1Scalar) => pure (.foreign (.scalar .secp256r1))
  | `(nltype| Secp256r1Point) => pure (.foreign (.point .secp256r1))
  | `(nltype| Curve25519Base) => pure (.foreign (.base .curve25519))
  | `(nltype| Curve25519Scalar) => pure (.foreign (.scalar .curve25519))
  | `(nltype| Curve25519Point) => pure (.foreign (.point .curve25519))
  | `(nltype| $name:ident) => do
    throwErrorAt name s!"unsupported Noctium type '{name.getId}'{← typeHint name.getId.toString}"
  | _ => throwErrorAt stx "unsupported Noctium type"

structure CircuitSourceType where
  type : Ty
  nominalUInt : Option NominalUIntType := none
  nominalField : Option NominalFieldType := none
  nominalEnum : Option NominalEnumType := none
  contractRef : Option Name := none

def CircuitSourceType.nominalFieldName (source : CircuitSourceType) : Option String :=
  source.nominalField.map (·.name)

def readCircuitSourceType (stx : TSyntax `nltype)
    (allowNominalField : _root_.Bool := _root_.Bool.false)
    (allowNominalEnum : _root_.Bool := _root_.Bool.false) : CommandElabM CircuitSourceType := do
  if let `(nltype| ContractRef $interface:ident) := stx then
    let name ← liftCoreM <| resolveGlobalConstNoOverload interface
    let declaration ← getConstInfo name
    unless declaration.type.isConstOf ``ContractInterface do
      throwErrorAt interface s!"'{name}' is not a declared contract interface"
    if (← interfaceMethods name).isEmpty then
      throwErrorAt interface s!"'{name}' is not a declared contract interface"
    return {type := .bytes 32, contractRef := some name}
  if let `(nltype| $name:ident) := stx then
    let registry := noctiumNominalFieldTypeRegistry.getState (← getEnv)
    let current := ((← getCurrNamespace) ++ name.getId).toString
    if let some (_, declaration) := registry.find? (·.1 == current) <|>
        registry.find? (·.1 == name.getId.toString) then
      if allowNominalField then
        return {type := .native, nominalField := some declaration}
      throwErrorAt name s!"nominal Field alias '{name.getId}' is not supported here; use Native"
    if allowNominalEnum then
      let enumRegistry := noctiumNominalEnumTypeRegistry.getState (← getEnv)
      if let some (_, declaration) := enumRegistry.find? (·.1 == current) <|>
          enumRegistry.find? (·.1 == name.getId.toString) then
        return {
          type := declaration.valueType, nominalEnum := some declaration
          nominalUInt := some declaration.ordinalType}
  if let some name := nominalUIntTypeIdentifier stx then
    let declaration ← resolveNominalUIntType name.getId name
    return {type := .uint declaration.maximum, nominalUInt := some declaration}
  return {type := ← readTy stx}

def tyTerm : Ty → CommandElabM (TSyntax `term)
  | .native => `(Noctium.Ty.native)
  | .bool => `(Noctium.Ty.bool)
  | .uint maximum => `(Noctium.Ty.uint $(⟨Syntax.mkNumLit (toString maximum)⟩))
  | .bytes len => `(Noctium.Ty.bytes $(⟨Syntax.mkNumLit (toString len)⟩))
  | .opaqueBytes => `(Noctium.Ty.opaqueBytes)
  | .opaqueString => `(Noctium.Ty.opaqueString)
  | .jubjubScalar => `(Noctium.Ty.jubjubScalar)
  | .jubjubPoint => `(Noctium.Ty.jubjubPoint)
  | .foreign (.base .secp256k1) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.base Noctium.Foreign.Curve.secp256k1))
  | .foreign (.scalar .secp256k1) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.scalar Noctium.Foreign.Curve.secp256k1))
  | .foreign (.point .secp256k1) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.point Noctium.Foreign.Curve.secp256k1))
  | .foreign (.base .secp256r1) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.base Noctium.Foreign.Curve.secp256r1))
  | .foreign (.scalar .secp256r1) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.scalar Noctium.Foreign.Curve.secp256r1))
  | .foreign (.point .secp256r1) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.point Noctium.Foreign.Curve.secp256r1))
  | .foreign (.base .curve25519) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.base Noctium.Foreign.Curve.curve25519))
  | .foreign (.scalar .curve25519) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.scalar Noctium.Foreign.Curve.curve25519))
  | .foreign (.point .curve25519) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.point Noctium.Foreign.Curve.curve25519))

end Noctium

namespace Noctium.Frontend.Core.Internal

def stringTerm (value : String) : TSyntax `term := ⟨Syntax.mkStrLit value⟩

def natTerm (value : Nat) : TSyntax `term := ⟨Syntax.mkNumLit (toString value)⟩

def natListTerm : List Nat → CommandElabM (TSyntax `term)
  | [] => `(([] : List Nat))
  | value :: rest => do
    let tail ← natListTerm rest
    `($(natTerm value) :: $tail)

def spanTerm (stx : Syntax) : CommandElabM (TSyntax `term) := do
  let fileMap ← getFileMap
  let pos := fileMap.toPosition (stx.getPos?.getD 0)
  let file ← getFileName
  `({ file := $(stringTerm file), line := $(natTerm pos.line),
      column := $(natTerm (pos.column + 1)) : Noctium.SourceSpan })

abbrev Bindings := List (String × Ty × TSyntax `term)

private partial def constantMentions (environment : Environment) (name : String)
    (constant : Name) : _root_.Bool :=
  (environment.find? constant).any fun info =>
    info.type.isAppOf ``Noctium.Expr &&
      info.value?.any fun value =>
        (value.find? (· == .lit (.strVal name))).isSome ||
          value.getUsedConstants.any (constantMentions environment name)

end Noctium.Frontend.Core.Internal

namespace Noctium

partial def termMentions (environment : Environment) (name : String) : Syntax → _root_.Bool
  | .ident _ _ written resolved =>
    let constants := written.eraseMacroScopes :: resolved.filterMap fun
      | .decl constant _ => some constant
      | .namespace _ => none
    constants.any (constantMentions environment name)
  | stx@(.node _ _ children) =>
    stx.isStrLit? == some name || children.any (termMentions environment name)
  | .atom .. | .missing => _root_.Bool.false

def checkedNumeral (site : TSyntax `num) (type : Ty) : CommandElabM Nat := do
  let value := site.getNat
  match type with
  | .native =>
    unless value < Field.modulus do throwErrorAt site "Native literal is not canonical"
  | .uint maximum =>
    if value > ScalarPolicy.maxUint then
      throwErrorAt site s!"the literal {value} exceeds every UInt; use cast(Native, {value})"
    unless value ≤ maximum do throwErrorAt site "unsigned constant exceeds its type"
  | _ => throwErrorAt site "a number literal needs a UInt or Native type"
  pure value

def takesNumeral : Ty → _root_.Bool
  | .native | .uint _ => _root_.Bool.true
  | _ => _root_.Bool.false

def numeralTypeBeside (value : Nat) : Ty → Ty
  | .native => .native
  | .uint maximum => .uint (max value maximum)
  | _ => .uint value

def sourceScalarJoin (mismatch : String) (stx : Surface.Tree)
    (left right : Ty) : CommandElabM Ty := do
  match left, right with
  | .native, .uint _ | .uint _, .native =>
    match stx.form with
    | .number (.equal _ _) =>
      throwErrorAt stx "mixed Field and UInt equality requires an explicit Field cast"
    | .number (.conditional .call _ _ _) =>
      throwErrorAt stx "mixed Field and UInt conditional arms require an explicit Field cast"
    | _ => pure ()
  | _, _ => pure ()
  let some type := Types.scalarLeastUpperBound? left right
    | throwErrorAt stx mismatch
  pure type

end Noctium

namespace Noctium.Frontend.Core.Internal

private def freshBinderName (written : String) (values : List (TSyntax `term)) :
    CommandElabM String := do
  let environment ← getEnv
  let mut candidate := written
  let mut suffix := 0
  while values.any (termMentions environment candidate ·.raw) do
    candidate := s!"{written}_local{suffix}"
    suffix := suffix + 1
  return candidate

def freshBinder (env : Bindings) (written : String) (type : Ty) (values : List (TSyntax `term)) :
    CommandElabM (TSyntax `term × TSyntax `term) := do
  let name := stringTerm (← freshBinderName written (env.map (·.2.2) ++ values))
  return (name, ← `(Noctium.Expr.ref (ty := $(← tyTerm type)) $name))

def bindExpression (env : Bindings) (written : String) (type : Ty)
    (value : TSyntax `term) (values : List (TSyntax `term))
    (body : TSyntax `term → CommandElabM (α × TSyntax `term)) :
    CommandElabM (α × TSyntax `term) := do
  let (name, reference) ← freshBinder env written type values
  let (result, body) ← body reference
  return (result, ← `(Noctium.Expr.letE $name $value $body))

def diagnosticType : Ty → String
  | .native => "Native"
  | .bool => "Bool"
  | .uint maximum =>
    let bits := (maximum + 1).log2
    if 2 ^ bits == maximum + 1 then s!"UInt {bits}" else s!"UIntRange {maximum + 1}"
  | .bytes 32 => "Bytes32"
  | .bytes length => s!"Bytes {length}"
  | .opaqueBytes => "OpaqueBytes"
  | .opaqueString => "OpaqueString"
  | .jubjubScalar => "JubjubScalar"
  | .jubjubPoint => "JubjubPoint"
  | .foreign kind => kind.sourceName

def coerceExpression (stx : Syntax) (found target : Ty) (value : TSyntax `term) :
    CommandElabM (TSyntax `term) := do
  if found == target then return value
  match found, target with
  | .uint m, .uint n =>
    unless m ≤ n do throwErrorAt stx
      s!"Noctium expression type mismatch; use an explicit narrowing cast. Expected {diagnosticType target}, found {diagnosticType found}.\nhelp: Widen the destination or check the range with cast({diagnosticType target}, value)."
    `(Noctium.Expr.cast $(← tyTerm target) $value)
  | .uint _, .native => `(Noctium.Expr.cast Noctium.Ty.native $value)
  | _, _ =>
    let help := match target with
      | .bool => "Use a Bool condition, for example eq(value, 0) for a number."
      | .bytes 32 => "Supply a Bytes32 value. For a map key, match the type before =>."
      | _ => s!"Supply a {diagnosticType target} expression here."
    throwErrorAt stx s!"Noctium expression type mismatch. Expected {diagnosticType target}, found {diagnosticType found}.\nhelp: {help}"

private def commonType (stx : Surface.Tree) (left right : Ty) : CommandElabM Ty :=
  sourceScalarJoin s!"Noctium expression type mismatch. Cannot combine {diagnosticType left} and {diagnosticType right}." stx left right

def numeralTerm (site : TSyntax `num) (type : Ty) : CommandElabM (TSyntax `term) := do
  let value ← checkedNumeral site type
  match type with
  | .uint maximum => `(Noctium.Expr.uint $(natTerm maximum) $(natTerm value))
  | _ => `(Noctium.Expr.native $(natTerm value))

def besideType (source : Surface.Tree) (operand : Ty × TSyntax `term) (other : Ty) :
    CommandElabM (Ty × TSyntax `term) := do
  let some number := source.numeral? | return operand
  let type := numeralTypeBeside number.getNat other
  pure (type, ← numeralTerm number type)

def joinOperands (stx left right : Surface.Tree)
    (leftOperand rightOperand : Ty × TSyntax `term) :
    CommandElabM (Ty × TSyntax `term × TSyntax `term) := do
  let (leftType, leftTerm) ← besideType left leftOperand rightOperand.1
  let (rightType, rightTerm) ← besideType right rightOperand leftOperand.1
  let type ← commonType stx leftType rightType
  pure (type, ← coerceExpression stx leftType type leftTerm,
    ← coerceExpression stx rightType type rightTerm)

def numeralAs? (source : Surface.Tree) (type : Ty) : CommandElabM (Option (TSyntax `term)) := do
  let some number := source.numeral? | return none
  unless takesNumeral type do return none
  some <$> numeralTerm number type

abbrev Lower := Surface.Tree → CommandElabM (Ty × TSyntax `term)

def lowerAs (lower : Lower) (source : Surface.Tree) (type : Ty) :
    CommandElabM (TSyntax `term) := do
  if let some numeral ← numeralAs? source type then return numeral
  let (found, value) ← lower source
  coerceExpression source found type value

inductive NominalType
  | uint (type : NominalUIntType)
  | field (type : NominalFieldType)
  deriving BEq

inductive NominalMode
  | ignored
  | uint
  | field
  deriving BEq

def enumForOrdinal (ordinal : Option NominalUIntType) : CommandElabM (Option NominalEnumType) := do
  let some ordinal := ordinal | return none
  let registry := noctiumNominalEnumTypeRegistry.getState (← getEnv)
  return (registry.find? (·.2.ordinalType == ordinal)).map Prod.snd

structure MeasuredTrace where
  leaf : LeafTrace
  measured : _root_.Bool := Bool.true
  deriving Inhabited

def MeasuredTrace.join (left right : MeasuredTrace) : MeasuredTrace :=
  {leaf := left.leaf.join right.leaf, measured := left.measured || right.measured}

def MeasuredTrace.append (left : MeasuredTrace) (leftLength rightLength : Nat)
    (right : MeasuredTrace) : MeasuredTrace :=
  if left.measured && right.measured then
    {leaf := left.leaf.append leftLength rightLength right.leaf}
  else if left.leaf matches .raw && right.leaf matches .raw then
    {leaf := .raw, measured := Bool.false}
  else {leaf := .undetermined, measured := Bool.false}

def MeasuredTrace.reverse (trace : MeasuredTrace) : MeasuredTrace :=
  {trace with leaf := trace.leaf.reverse}

def measuredTraces (traces : List (String × LeafTrace)) : List (String × MeasuredTrace) :=
  traces.map fun (name, leaf) => (name, {leaf})

structure NameScope where
  bindings : Bindings
  nominalUInts : List (String × Option NominalUIntType) := []
  nominalFields : List (String × Option NominalFieldType) := []
  traces : List (String × MeasuredTrace) := []
  mode : NominalMode := .ignored

structure Checked where
  type : Ty
  term : TSyntax `term
  nominal : Option NominalType
  trace : MeasuredTrace
  deriving Inhabited

structure Reading (α : Type) where
  top : α
  uint : Except Exception α
  plain : Except Exception α
  deriving Inhabited

abbrev Walk := NameScope → Surface.Tree → CommandElabM (Reading Checked)

abbrev Visit := Surface.Tree → CommandElabM Checked

private def completed : Except Exception α → CommandElabM α
  | .ok value => pure value
  | .error error => throw error

private def attempt (action : CommandElabM α) : CommandElabM (Except Exception α) := do
  try return .ok (← action) catch error => return .error error

def Reading.at (reading : Reading α) : NominalMode → CommandElabM α
  | .ignored => completed reading.plain
  | .uint => completed reading.uint
  | .field => pure reading.top

private def Reading.same (value : α) : Reading α := {top := value, uint := .ok value, plain := .ok value}

def NameScope.read (scope : NameScope) (rule : NominalMode → CommandElabM α → CommandElabM α) :
    CommandElabM (Reading α) := do
  let plain := rule .ignored (throwError "a plain rule has no simpler reading")
  let .ignored := scope.mode | do
    let plain ← attempt plain
    let uint := rule .uint (completed plain)
    let .field := scope.mode | do
      let top ← uint
      return {top, uint := .ok top, plain}
    let uint ← attempt uint
    return {top := ← rule .field (completed uint), uint, plain}
  return .same (← plain)

def Checked.named (type : Ty × Option NominalType) (term : TSyntax `term) (trace : MeasuredTrace) :
    Checked :=
  {type := type.1, term, nominal := type.2, trace}

def Checked.moved (value : Checked) (operation : Helpers.BytesOp) : LeafTrace :=
  match value.trace with
  | {leaf := .raw, ..} => .raw
  | {leaf, measured} => if measured then .ofBytesOp operation [leaf] else .undetermined

def raw (value : Ty × TSyntax `term) : Checked :=
  .named (value.1, none) value.2 {leaf := .raw, measured := value.1.isBytes}

def NameScope.bind (scope : NameScope) (name : String) (value : Checked) (reference : TSyntax `term) :
    NameScope :=
  let scope := {scope with
    bindings := (name, value.type, reference) :: scope.bindings
    traces := (name, value.trace) :: scope.traces}
  match scope.mode, value.nominal with
  | .ignored, _ => scope
  | .uint, nominal =>
    let nominal := match nominal with | some (.uint type) => some type | _ => none
    {scope with nominalUInts := (name, nominal) :: scope.nominalUInts.filter (·.1 != name)}
  | .field, nominal =>
    let nominal := match nominal with | some (.field type) => some type | _ => none
    {scope with nominalFields := (name, nominal) :: scope.nominalFields.filter (·.1 != name)}

def NameScope.nominal? (scope : NameScope) (mode : NominalMode) (name : String) :
    Option NominalType :=
  match mode with
  | .ignored => none
  | .uint => (scope.nominalUInts.lookup name).join.map .uint
  | .field => (scope.nominalFields.lookup name).join.map .field

def readTypeIn (type : TSyntax `nltype) (mode : NominalMode) :
    CommandElabM (Ty × Option NominalType) := do
  match mode with
  | .ignored => pure (← readTy type, none)
  | .uint =>
    let source ← readCircuitSourceType type
    pure (source.type, source.nominalUInt.map .uint)
  | .field =>
    let source ← readCircuitSourceType type Bool.true
    pure (source.type, source.nominalField.map .field)

def mentionsNominal (names : List (String × Option α)) (typeKind : Option Name) (source : Syntax) :
    _root_.Bool :=
  match source with
  | .ident _ _ name _ => names.any fun (bound, nominal) => bound == name.toString && nominal.isSome
  | .node _ kind children =>
    typeKind == some kind ||
      children.attach.any fun ⟨child, _⟩ => mentionsNominal names typeKind child
  | _ => Bool.false
termination_by sizeOf source
decreasing_by
  rename_i inside
  have := Array.sizeOf_lt_of_mem inside
  simp +arith
  omega

def NameScope.mentionsUInt (scope : NameScope) (source : Syntax) : _root_.Bool :=
  mentionsNominal scope.nominalUInts (some ``nominalUIntTypeName) source

def NameScope.mentionsField (scope : NameScope) (source : Syntax) : _root_.Bool :=
  mentionsNominal scope.nominalFields none source

def requireNumeric (site : Syntax) (value : Checked) : CommandElabM Unit := do
  let some (.uint ordinal) := value.nominal | return
  if (← enumForOrdinal (some ordinal)).isSome then
    throwErrorAt site "cast an enum to UInt before arithmetic or order comparison"

def requireSameNominal (site : Syntax) (left right : Checked)
    (message : String → String) : CommandElabM Unit := do
  if left.nominal == right.nominal then return
  let kind := match left.nominal <|> right.nominal with
    | some (.field _) => "nominal Field"
    | _ => "nominal UInt"
  throwErrorAt site (message kind)

def NameScope.within (scope : NameScope) (site : Syntax) : NameScope :=
  match scope.mode with
  | .uint => if scope.mentionsUInt site then scope else {scope with mode := .ignored}
  | .ignored | .field => scope

def withoutFields (scope : NameScope) (site : Surface.Tree)
    (rule : NameScope → CommandElabM (Reading Checked)) : CommandElabM (Reading Checked) := do
  let .field := scope.mode | rule (scope.within site)
  if scope.mentionsField site then
    throwErrorAt site "nominal Field values require an explicit cast before this operation"
  let found ← rule ({scope with mode := .uint}.within site)
  pure {found with top := {found.top with nominal := none}}

def withoutNominals (walk : Walk) (scope : NameScope) (site : Surface.Tree)
    (rule : Visit → Lower → CommandElabM Checked) : CommandElabM (Reading Checked) :=
  withoutFields scope site fun scope => do
    if let .uint := scope.mode then
      throwErrorAt site "nominal UInt values require an explicit cast before this operation"
    let visit := fun source => return (← walk scope source).top
    let lower := fun source => do
      let value ← visit source
      pure (value.type, value.term)
    return .same (← rule visit lower)

def visitAs (visit : Visit) (source : Surface.Tree) (type : Ty) : CommandElabM Checked := do
  if let some numeral ← numeralAs? source type then return raw (type, numeral)
  let value ← visit source
  pure {value with type, term := ← coerceExpression source value.type type value.term}

def NameScope.towards (scope : NameScope) (source : Syntax) (target : CircuitSourceType) : NameScope :=
  let mode := if target.nominalField.isSome || scope.mentionsField source then .field
    else if target.nominalUInt.isSome || scope.mentionsUInt source then .uint
    else .ignored
  {scope with mode}

def refuseNominal (site : Syntax) (found expected : Option NominalType) : CommandElabM Unit := do
  for nominal in [found, expected] do
    if let some (.uint ordinal) := nominal then
      if (← enumForOrdinal (some ordinal)).isSome then throwErrorAt site
        "enum values must match the declared enum type. Use an explicit cast to store an ordinal"
  let kind := match expected <|> found with
    | some (.field _) => "nominal Field"
    | _ => "nominal UInt"
  throwErrorAt site s!"{kind} values require an explicit cast and must match the target type"

def nativeExprListTerm : List (TSyntax `term) → CommandElabM (TSyntax `term)
  | [] => `(([] : List (Noctium.Expr Noctium.Ty.native)))
  | value :: rest => do
    let tail ← nativeExprListTerm rest
    `($value :: $tail)

def foreignCurveTerm : Foreign.Curve → CommandElabM (TSyntax `term)
  | .secp256k1 => `(Noctium.Foreign.Curve.secp256k1)
  | .secp256r1 => `(Noctium.Foreign.Curve.secp256r1)
  | .curve25519 => `(Noctium.Foreign.Curve.curve25519)

end Noctium.Frontend.Core.Internal

namespace Noctium

def foreignKindTerm : Foreign.Kind → CommandElabM (TSyntax `term)
  | .base curve => do
    let curve ← foreignCurveTerm curve
    `(Noctium.Foreign.Kind.base $curve)
  | .scalar curve => do
    let curve ← foreignCurveTerm curve
    `(Noctium.Foreign.Kind.scalar $curve)
  | .point curve => do
    let curve ← foreignCurveTerm curve
    `(Noctium.Foreign.Kind.point $curve)

private def foreignFieldKindTerm : Foreign.FieldKind → CommandElabM (TSyntax `term)
  | .base curve => do
    let curve ← foreignCurveTerm curve
    `(Noctium.Foreign.FieldKind.base $curve)
  | .scalar curve => do
    let curve ← foreignCurveTerm curve
    `(Noctium.Foreign.FieldKind.scalar $curve)

def foreignUnaryOpTerm : Foreign.UnaryOp → CommandElabM (TSyntax `term)
  | .neg kind => do
    let kind ← foreignKindTerm kind
    `(Noctium.Foreign.UnaryOp.neg $kind)
  | .inv kind => do
    let kind ← foreignFieldKindTerm kind
    `(Noctium.Foreign.UnaryOp.inv $kind)
  | .mulGenerator curve => do
    let curve ← foreignCurveTerm curve
    `(Noctium.Foreign.UnaryOp.mulGenerator $curve)
  | .x curve => do
    let curve ← foreignCurveTerm curve
    `(Noctium.Foreign.UnaryOp.x $curve)
  | .y curve => do
    let curve ← foreignCurveTerm curve
    `(Noctium.Foreign.UnaryOp.y $curve)

def foreignBinaryOpTerm : Foreign.BinaryOp → CommandElabM (TSyntax `term)
  | .add kind => do
    let kind ← foreignKindTerm kind
    `(Noctium.Foreign.BinaryOp.add $kind)
  | .sub kind => do
    let kind ← foreignKindTerm kind
    `(Noctium.Foreign.BinaryOp.sub $kind)
  | .mul kind => do
    let kind ← foreignFieldKindTerm kind
    `(Noctium.Foreign.BinaryOp.mul $kind)
  | .ecMul curve => do
    let curve ← foreignCurveTerm curve
    `(Noctium.Foreign.BinaryOp.ecMul $curve)
  | .fromCoordinates curve => do
    let curve ← foreignCurveTerm curve
    `(Noctium.Foreign.BinaryOp.fromCoordinates $curve)

end Noctium
