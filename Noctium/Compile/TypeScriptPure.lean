import Noctium.Helpers
import Noctium.TypeScriptBinding

namespace Noctium.TypeScriptBinding

private def pureCircuit (program : Helpers.Program) : Except String Circuit := do
  let some root := program.declarations.getLast? | throw "missing function declaration"
  let inputs := root.parameters.map fun p =>
    {name := p.name, ty := p.ty, visibility := .public : Input}
  let exportedFn : Helpers.Export := {name := root.name, target := root.id, inputs, span := root.span}
  let declarations := program.declarations.map fun d =>
    if d.id == root.id then {d with declaredPure := Bool.true} else d
  let exported := {program with declarations, exports := [exportedFn]}
  (Helpers.compile exported exportedFn.name).mapError (·.message)

private abbrev Emit := StateT (Array String) (Except String)
private abbrev Names := List (String × String)

private def line (text : String) : Emit Unit :=
  modify (·.push ("    " ++ text))

private def save (value : String) : Emit String := do
  let name := s!"v{(← get).size}"
  line s!"const {name} = {value}"
  return name

private def requireTrue (test : String) : Emit Unit :=
  line s!"if (!({test})) throw new sdk.SdkError(\"invalid_value\")"

private def descriptor : Ty → Emit String
  | .native => pure "rt.CompactTypeField"
  | .bool => pure "rt.CompactTypeBoolean"
  | .uint maximum => pure s!"new rt.CompactTypeUnsignedInteger({maximum}n, {unsignedByteWidth maximum})"
  | .bytes n => pure s!"new rt.CompactTypeBytes({n})"
  | ty => throw s!"unsupported hash input '{NativeExpression.typeName ty}'"

private def digest (op : String) (parts : List String) : Emit String := do
  let data ← save ("new Uint8Array([" ++ String.intercalate ", " (parts.map ("..." ++ ·)) ++ "])")
  save s!"rt.{op}(new rt.CompactTypeBytes({data}.length), {data})"

private def transient (parts : List String) : Emit String :=
  save s!"rt.transientHash(new rt.CompactTypeVector({parts.length}, rt.CompactTypeField), [{String.intercalate ", " parts}])"

private def reduceBytes (value : String) : Emit String :=
  save s!"{value}.reduceRight((n, b) => (n * 256n + BigInt(b)) % (rt.MAX_FIELD + 1n), 0n)"

private def scalarCast (target : Ty) (value : String) : Emit String := do
  match target with
  | .bool => save s!"Boolean({value})"
  | .uint maximum => save s!"sdk.uint(BigInt({value}), {maximum + 1}n)"
  | .native => save s!"sdk.uint(BigInt({value}), rt.MAX_FIELD + 1n)"
  | _ => throw "unsupported scalar cast"

private abbrev Render := {ty : Ty} → Expr ty → Emit String

private def fabDigest (render : Render) (op : String) (values : List (Sigma Expr)) : Emit String := do
  let parts ← values.mapM fun ⟨ty, value⟩ => do
    save s!"rt.serializeRaw({← descriptor ty}, {← render value})"
  digest op parts

private def bytesExpression (render : Render) {ty : Ty} (expr : Expr ty) : Emit String := do
  match ty, expr with
  | _, .bytesLiteral _ values | _, .bytes32Literal values => save s!"new Uint8Array({values})"
  | _, .bytesField (length := length) value index =>
    let start := ((length + 30) / 31 - 1 - index) * 31
    reduceBytes s!"{← render value}.slice({start}, {start + 31})"
  | _, .bytesAt value index => save s!"BigInt({← render value}[{index}]!)"
  | _, .reverseBytes value | _, .reverseBytes32 value => save s!"{← render value}.slice().reverse()"
  | _, .sliceBytes value start stop => save s!"{← render value}.slice({start}, {stop})"
  | _, .concatBytes a b => save s!"new Uint8Array([...{← render a}, ...{← render b}])"
  | _, .toBytes32 (source := .native) value => save s!"rt.serializeRaw(rt.CompactTypeField, {← render value})"
  | _, .fromBytes32 (target := .native) value | _, .fromBytes (target := .native) value =>
    reduceBytes (← render value)
  | _, .sha256 value | _, .persistentHash32 value => digest "persistentHash" [← render value]
  | _, .sha512 value => digest "sha512" [← render value]
  | _, .keccak256 value => digest "keccak256" [← render value]
  | _, .persistentHashVector32 values => digest "persistentHash" (← values.mapM render)
  | _, .persistentHashNative value => save s!"rt.persistentHash(rt.CompactTypeField, {← render value})"
  | _, .persistentHashNativeVector values =>
    let fields ← values.mapM render
    save s!"rt.persistentHash(new rt.CompactTypeVector({fields.length}, rt.CompactTypeField), [{String.intercalate ", " fields}])"
  | _, .persistentHashFab _ _ values => fabDigest render "persistentHash" values
  | _, .sha512Fab _ _ values => fabDigest render "sha512" values
  | _, .keccak256Fab _ _ values => fabDigest render "keccak256" values
  | _, .poseidon2 domain a b => transient [s!"{domain}n", ← render a, ← render b]
  | _, .transientHash values => transient (← values.mapM render)
  | ty, _ => throw s!"unsupported pure expression returning '{NativeExpression.typeName ty}'"

private def expression (fuel : Nat) (names : Names) {ty : Ty} (expr : Expr ty) : Emit String := do
  let fuel + 1 := fuel | throw "pure expression exceeds the expanded helper budget"
  let render : Render := fun {_} e => expression fuel names e
  match ty, expr with
  | _, .ref key =>
    let some value := names.lookup key | throw s!"unknown reference '{key}'"
    return value
  | _, .letE key value body => expression fuel ((key, ← render value) :: names) body
  | _, .assertE test body =>
    requireTrue (← render test)
    render body
  | _, .copyValue value | _, .disclose _ value => render value
  | _, .native n | _, .uint _ n => return s!"{n}n"
  | _, .bool b => return toString b
  | _, .add a b => save s!"rt.addField({← render a}, {← render b})"
  | _, .sub a b => save s!"rt.subField({← render a}, {← render b})"
  | _, .mul a b => save s!"rt.mulField({← render a}, {← render b})"
  | _, .uadd a b => save s!"({← render a} + {← render b})"
  | _, .umul a b => save s!"({← render a} * {← render b})"
  | _, .usub (m := m) a b => save s!"sdk.uint({← render a} - {← render b}, {m + 1}n)"
  | _, .cast target value => scalarCast target (← render value)
  | _, .ult a b => save s!"({← render a} < {← render b})"
  | _, .eq (ty := .bytes _) a b =>
    let left ← render a
    let right ← render b
    save s!"{left}.every((b, i) => b === {right}[i])"
  | _, .eq a b => save s!"Object.is({← render a}, {← render b})"
  | _, .boolAnd a b => save s!"({← render a} && {← render b})"
  | _, .boolOr a b => save s!"({← render a} || {← render b})"
  | _, .boolXor a b => save s!"!Object.is({← render a}, {← render b})"
  | _, .select c a b => save s!"({← render c} ? {← render a} : {← render b})"
  | _, value => bytesExpression render value

private def scalarCodec (ty : Ty) : Emit String :=
  liftM (codec #[] (NativeExpression.typeName ty))

private def functionBody (circuit : Circuit) : Emit (List String) := do
  let [result] := circuit.outputs | throw "expected one scalar result"
  requireTrue s!"args.length === {circuit.inputs.length}"
  let mut names := []
  let mut signature := []
  for (input, i) in circuit.inputs.zipIdx do
    let arg ← scalarCodec input.ty
    let type := match input.ty with
      | .bool => "boolean"
      | .bytes _ => "Uint8Array"
      | _ => "bigint"
    signature := type :: signature
    let value ← save s!"checked({arg}, args[{i}])"
    names := (input.name, value) :: names
  let fuel := ({} : Helpers.Limits).maxExpandedNodes
  for constraint in circuit.constraints do
    requireTrue (← expression fuel names constraint)
  let value ← expression fuel names result.value
  line s!"return checked({← scalarCodec result.ty}, {value})"
  return signature.reverse

private def pureFunction (name : String) (program : Helpers.Program) : Except String String := do
  let circuit ← pureCircuit program
  let (signature, body) ← (functionBody circuit).run #[]
  let args := String.intercalate ", " signature
  return "  " ++ (Lean.Json.str name).compress ++ ": (...args: [" ++ args ++ "]) => {\n" ++
    String.intercalate "\n" body.toList ++ "\n  }"

/-- Emit the local source functions after checking their complete helper call graphs. -/
def generatePure (functions : Array (Lean.Name × Helpers.Program)) : Except String String := do
  let mut seen := #[]
  let mut bindings := #[]
  for (fullName, program) in functions do
    let .str _ name := fullName | throw "expected a named function"
    checkName seen name
    seen := seen.push name
    let code ← (pureFunction name program).mapError fun message => s!"{fullName}: {message}"
    bindings := bindings.push code
  return String.intercalate "\n" [
    "import * as sdk from \"@noctium/sdk\"",
    "import * as rt from \"@midnightntwrk/compact-runtime-v2\"",
    "rt.checkRuntimeVersion(\"0.23.0\")",
    "function checked<T>(codec: sdk.Codec<T>, value: NoInfer<T>): T { return codec.decode(codec.encode(value)) }",
    "export const pureCircuits = {", String.intercalate ",\n" bindings.toList, "} as const"]

end Noctium.TypeScriptBinding
