import Lean.Data.EditDistance
import Noctium.Frontend.Syntax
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

def sourceScalarJoin (mismatch : String) (stx : TSyntax `nlexpr)
    (left right : Ty) : CommandElabM Ty := do
  match left, right with
  | .native, .uint _ | .uint _, .native =>
    match stx with
    | `(nlexpr| eq($_, $_)) =>
      throwErrorAt stx "mixed Field and UInt equality requires an explicit Field cast"
    | `(nlexpr| ite($_, $_, $_)) =>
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

def bindExpression (env : Bindings) (written : String) (type : Ty)
    (value : TSyntax `term) (values : List (TSyntax `term))
    (body : TSyntax `term → CommandElabM (α × TSyntax `term)) :
    CommandElabM (α × TSyntax `term) := do
  let name := stringTerm (← freshBinderName written (env.map (·.2.2) ++ values))
  let (result, body) ← body (← `(Noctium.Expr.ref (ty := $(← tyTerm type)) $name))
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

private def commonType (stx : TSyntax `nlexpr) (left right : Ty) : CommandElabM Ty :=
  sourceScalarJoin s!"Noctium expression type mismatch. Cannot combine {diagnosticType left} and {diagnosticType right}." stx left right

def numeralTerm (site : TSyntax `num) (type : Ty) : CommandElabM (TSyntax `term) := do
  let value ← checkedNumeral site type
  match type with
  | .uint maximum => `(Noctium.Expr.uint $(natTerm maximum) $(natTerm value))
  | _ => `(Noctium.Expr.native $(natTerm value))

def besideType (source : TSyntax `nlexpr) (operand : Ty × TSyntax `term) (other : Ty) :
    CommandElabM (Ty × TSyntax `term) := do
  let `(nlexpr| $number:num) := source | return operand
  let type := numeralTypeBeside number.getNat other
  pure (type, ← numeralTerm number type)

def joinOperands (stx left right : TSyntax `nlexpr)
    (leftOperand rightOperand : Ty × TSyntax `term) :
    CommandElabM (Ty × TSyntax `term × TSyntax `term) := do
  let (leftType, leftTerm) ← besideType left leftOperand rightOperand.1
  let (rightType, rightTerm) ← besideType right rightOperand leftOperand.1
  let type ← commonType stx leftType rightType
  pure (type, ← coerceExpression stx leftType type leftTerm,
    ← coerceExpression stx rightType type rightTerm)

def numeralAs? (source : TSyntax `nlexpr) (type : Ty) : CommandElabM (Option (TSyntax `term)) := do
  let `(nlexpr| $number:num) := source | return none
  unless takesNumeral type do return none
  some <$> numeralTerm number type

abbrev Lower := TSyntax `nlexpr → CommandElabM (Ty × TSyntax `term)

def lowerAs (lower : Lower) (source : TSyntax `nlexpr) (type : Ty) :
    CommandElabM (TSyntax `term) := do
  if let some numeral ← numeralAs? source type then return numeral
  let (found, value) ← lower source
  coerceExpression source found type value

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
