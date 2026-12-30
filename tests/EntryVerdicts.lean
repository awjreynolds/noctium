import proofs.EffectCallPlan
import proofs.EffectCallTime

namespace Noctium.EntryVerdicts

open Lean Verification NativeRelation EffectCall
open OpenZeppelinPort.ConfidentialTokenNative (limitRows)

abbrev Flag := _root_.Bool

def typeName : Ty → String
  | .native => "Native"
  | .bool => "Bool"
  | .uint maximum => s!"UInt up to {maximum}"
  | .bytes length => s!"Bytes {length}"
  | .opaqueBytes => "OpaqueBytes"
  | .opaqueString => "OpaqueString"
  | .jubjubScalar => "JubjubScalar"
  | .jubjubPoint => "JubjubPoint"
  | .foreign kind => s!"foreign {(repr kind).pretty}"

def constructorName (text : String) : String :=
  let word := (text.dropWhile (· == '(')).takeWhile fun c => !c.isWhitespace && c != ')'
  ((word.toString.splitOn ".").getLast?).getD ""

def children {ty : Ty} : Expr ty → List (Sigma Expr)
  | .native _ | .bool _ | .uint .. | .opaqueBytesEmpty | .opaqueStringEmpty | .bytesLiteral ..
  | .bytes32Literal _ | .foreignBase .. | .foreignScalar .. | .foreignPoint .. | .ref _ => []
  | .boolAnd a b | .boolOr a b | .boolXor a b | .add a b | .mul a b | .sub a b
  | .jubjubAdd a b | .eq a b | .poseidon2 _ a b | .jubjubFromCoordinates a b =>
    [⟨_, a⟩, ⟨_, b⟩]
  | .concatBytes a b => [⟨_, a⟩, ⟨_, b⟩]
  | .jubjubMul a b => [⟨_, a⟩, ⟨_, b⟩]
  | .foreignBinary _ a b => [⟨_, a⟩, ⟨_, b⟩]
  | .uadd a b | .umul a b => [⟨_, a⟩, ⟨_, b⟩]
  | .usub a b => [⟨_, a⟩, ⟨_, b⟩]
  | .ult a b => [⟨_, a⟩, ⟨_, b⟩]
  | .bytesField e _ | .bytesAt e _ | .sliceBytes e .. => [⟨_, e⟩]
  | .opaqueBytesProjection e => [⟨_, e⟩]
  | .opaqueStringProjection e => [⟨_, e⟩]
  | .reverseBytes e | .sha256 e | .sha512 e | .keccak256 e | .persistentHash32 e
  | .reverseBytes32 e | .fromBytes32 e | .fromBytes e => [⟨_, e⟩]
  | .foreignFromBytes _ e => [⟨_, e⟩]
  | .keccak256Secp256k1Point e => [⟨_, e⟩]
  | .persistentHashNative e | .jubjubScalarFromNative e => [⟨_, e⟩]
  | .toBytes32 e | .cast _ e => [⟨_, e⟩]
  | .jubjubScalarToNative e | .jubjubMulGenerator e => [⟨_, e⟩]
  | .jubjubNeg e | .jubjubCoordinate e _ => [⟨_, e⟩]
  | .foreignEncodedField e _ | .foreignToBytes e => [⟨_, e⟩]
  | .foreignUnary _ e => [⟨_, e⟩]
  | .copyValue e | .inv e | .disclose _ e => [⟨_, e⟩]
  | .persistentHashVector32 es => es.map (⟨_, ·⟩)
  | .persistentHashNativeVector es | .hashToCurve es | .transientHash es => es.map (⟨_, ·⟩)
  | .hashToCurveFab _ _ es | .transientHashFab _ _ es | .persistentHashFab _ _ es
  | .sha512Fab _ _ es | .keccak256Fab _ _ es => es
  | .persistentCommitFab _ _ opening es => ⟨_, opening⟩ :: es
  | .transientCommitFab _ _ opening es => ⟨_, opening⟩ :: es
  | .letE _ value body => [⟨_, value⟩, ⟨_, body⟩]
  | .assertE condition body => [⟨_, condition⟩, ⟨_, body⟩]
  | .select condition yes no => [⟨_, condition⟩, ⟨_, yes⟩, ⟨_, no⟩]

def oneField : Ty → Flag
  | .native | .bool | .uint _ => Bool.true
  | _ => Bool.false

def fullRange (maximum : Nat) : Flag := maximum + 1 = 2 ^ Nat.log2 (maximum + 1)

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
  | .uadd (m := m) (n := n) _ _ => limited "uadd" (m + n)
  | .usub (m := m) (n := n) _ _ =>
    if m + 1 = 2 ^ Nat.log2 (m + 1) ∧ m + 1 + n ≤ Field.modulus then none
    else some s!"usub from {typeName (.uint m)}"
  | .eq (ty := operand) _ _ =>
    if oneField operand || operand = .jubjubPoint then none else some s!"eq of {typeName operand}"
  | .select _ _ _ => if oneField ty then none else some s!"select of {typeName ty}"
  | other => some (constructorName (reprStr other))
where
  limited (form : String) (maximum : Nat) : Option String :=
    if maximum ≤ ScalarPolicy.maxUint then none else some s!"{form} at {typeName (.uint maximum)}"

partial def refusedForms (e : Sigma Expr) : List String :=
  (refusedForm e.2).toList ++ (children e.2).flatMap refusedForms

def refusedEffect : Effect → Option String
  | .readCell .. | .readMap .. | .readPath .. | .readMember .. | .memberPath .. | .mapSize ..
  | .mapIsEmpty .. | .counterRead .. | .counterLessThan .. | .counterBound .. | .counterAdjust ..
  | .writeCell .. | .writeMap .. | .insertPath .. | .writePath .. | .setInsert ..
  | .emptyMapPath .. | .counterReset .. | .listLength .. | .listPushFront .. | .listPopFront ..
  | .listReset .. | .removePath .. | .readRecordMap .. | .memberRecordMap ..
  | .memberRecordSet .. | .writeRecordMap .. | .writeRecordMapComposite ..
  | .writeCompositePath .. | .setInsertRecord .. | .removeRecordMap .. | .removeRecordSet ..
  | .require _ | .requireAbsent .. | .readCompositePath .. | .readRecordMapComposite ..
  | .listHead .. | .blockTimeCompare .. => none
  | .readContractAddress _ => some "of the query context: "
  | .emitEvent kind _ =>
    if kind.payloadSize = 0 ∨ kind.payloadSize = 32 then none
    else some s!"with {kind.payloadSize} payload bytes: "
  | _ => some ""

def describe (effect : Effect) : String × List (Sigma Expr) :=
  match Disclosure.describeEffect effect with
  | .proofConstraint name predicate => (name, [⟨_, predicate⟩])
  | .publicEffect name _ _ _ operands _ => (name, operands.flatMap fun
    | .selector _ _ value | .payload _ _ value => [⟨_, value⟩]
    | .path _ keys => keys.map fun | .mk ty value => ⟨ty, value⟩)

def boundTypes : Effect → List Ty
  | .readCell _ _ ty | .readMap _ _ _ ty _ | .readPath _ _ _ ty | .readRecordMap _ _ ty _ _ => [ty]
  | effect => ((bindsAll effect).getD []).map Prod.snd

def keptType : Ty → List String
  | ty => if encodable ty then [] else [typeName ty]

def refusedShape : Shape → List String
  | .null | .counter => []
  | .scalar ty => keptType ty
  | .record _ tys | .list tys => tys.flatMap keptType
  | .map (.scalar ty) value => keptType ty ++ refusedShape value
  | .map (.record tys) value => tys.flatMap keptType ++ refusedShape value

def refusedState (d : StateDecl) : List String :=
  match declShape d with
  | some shape => (refusedShape shape).map (s!"state holds {·}")
  | none => match d.kind with
    | .opaqueString => ["state is an opaque string"]
    | .merkleTree _ | .historicMerkleTree _ | .tree (.merkleTree ..) => ["state is a Merkle tree"]
    | .tree (.numberedSet _) => ["state is a numbered set"]
    | _ => ["state has no record layout"]

def circuitLimit : Nat := 256 * 1024

def refusedHeader (bytes : ArtifactBytes.Bytes) : Except String (List String) := do
  if bytes.length > circuitLimit then return [s!"circuit file is over {circuitLimit / 1024} KiB"]
  let json ← ArtifactBytes.parseWithLimit circuitLimit bytes
  let inputs ← Backend.Native.arrayField json "inputs"
  let outputs ← Backend.Native.arrayField json "outputs"
  return (if inputs.isEmpty then [] else ["header declares call arguments"]) ++
    if outputs.all (· == .str "Scalar<BLS12-381>") then []
      else ["header returns a value that is no scalar"]

def reasons (decls : List StateDecl) (call : Entrypoint) (bytes : ArtifactBytes.Bytes) :
    Except String (List String) := do
  let expressions (es : List (Sigma Expr)) := (es.flatMap refusedForms).map (s!"expression {·}")
  let types (place : String) (tys : List Ty) := tys.filterMap fun ty =>
    if !EffectCall.hosted ty then some s!"{place} has type {typeName ty}"
    else match ty with
      | .uint maximum => if place = "return" || fullRange maximum then none
        else some s!"{place} has type {typeName ty}, no full bit range"
      | _ => none
  let effects := (conditional call).flatMap fun (effect, condition) =>
    let (name, operands) := describe effect
    let operands := match effect with
      | .emitEvent kind _ => if kind.payloadSize = 0 then [] else operands
      | _ => operands
    ((refusedEffect effect).map fun detail => s!"effect {detail}{name}").toList ++
      types "read" (boundTypes effect) ++
      expressions ((condition.map (⟨.bool, ·⟩)).toList ++ operands)
  let unused := if usesComparisons call then [] else ["unused block time comparison"]
  let sizes := if (checkSizes call).isOk then [] else ["cell or event over a ledger limit"]
  let fields := if decls.length ≤ Backend.Impact.rootSegmentLength then []
    else [s!"state has over {Backend.Impact.rootSegmentLength} fields"]
  return ((← refusedHeader bytes) ++ fields ++ decls.flatMap refusedState ++
    types "input" (call.circuit.inputs.map (·.ty)) ++
    expressions (call.circuit.constraints.map (⟨_, ·⟩) ++
      call.circuit.outputs.map fun out => ⟨_, out.value⟩) ++
    effects ++ types "return" (call.returns.map (·.ty)) ++
    expressions (call.returns.map fun out => ⟨_, out.value⟩) ++ sizes ++ unused).eraseDups

def stopsAt (decls : List StateDecl) (call : Entrypoint) (bytes : ArtifactBytes.Bytes) :
    Option String := Id.run do
  let steps ← match circuitRows bytes with
    | .error message => return some s!"rows: {message}"
    | .ok steps => pure steps
  let some i := compileInputs steps call.circuit.inputs | return some "inputs"
  let some _ := compileConstraints steps i.binds call.circuit.constraints
    | return some "constraints"
  let some o := compileOutputs steps i.binds call.circuit.outputs | return some "outputs"
  let some (final, _) := compileItems steps decls (opening call) (o.binds ++ i.binds)
    (conditional call) | return some "effects"
  let some _ := compileOutputs steps final call.returns | return some "returns"
  let some p := compileParts steps decls call | return some "arguments"
  unless accounts steps call p do return some "unaccounted rows"
  unless observable call do return some "conditions or disclosure"
  unless validates call do return some "source validation"
  unless applicable decls call.circuit.inputs do return some "state or input encoding"
  unless (checkSizes call).isOk do return some "ledger limits"
  unless usesComparisons call do return some "unused block time comparison"
  unless timed call do return some "query context"
  unless checkAt decls call bytes do return some "names"
  return none

def judge (contract : String) (bytes : ArtifactBytes.Bytes) (decls : List StateDecl)
    (call : Entrypoint) : IO Json := do
  let accepted := checkAt decls call bytes
  let refused ← IO.ofExcept (reasons decls call bytes)
  let at_ := stopsAt decls call bytes
  unless accepted == at_.isNone do
    throw (IO.userError s!"{contract}.{call.name}: the stages do not match the check")
  if accepted && !refused.isEmpty then
    throw (IO.userError s!"{contract}.{call.name}: accepted, yet listed as refused: {refused}")
  return .mkObj [("contract", contract), ("entry", call.name), ("check", accepted),
    ("reasons", toJson refused), ("stopsAt", toJson at_)]

private def changes (row : Json) : List Json := Id.run do
  let .obj fields := row | return []
  let mut copies := [Json.obj (fields.insert "extra" .null)]
  for (key, value) in fields.toList do
    let put := fun replacement => Json.obj (fields.insert key replacement)
    let replacement := if key == "b" && fields.get? "bit" == some (.str "0x01") then
      "%undefined_alternative" else "0x7f"
    copies := Json.obj (fields.erase key) :: put (.str replacement) :: copies
    if let .arr args := value then
      copies := put (.arr (args.push (.str "0x7f"))) :: copies
      for i in [:args.size] do
        copies := put (.arr (args.eraseIdx! i)) :: put (.arr (args.set! i (.str "0x7f"))) :: copies
  return copies

private def probe (name : String) (contract : Contract) (call : Entrypoint)
    (bytes impact : ArtifactBytes.Bytes) : IO Unit := do
  let .obj file ← IO.ofExcept (ArtifactBytes.parseWithLimit circuitLimit bytes)
    | throw (IO.userError "expected a circuit object")
  let rows ← IO.ofExcept (Backend.Native.arrayField (.obj file) "instructions")
  let mut count := 0
  for i in [:rows.size] do
    let row := rows[i]!
    let op ← IO.ofExcept (row.getObjValAs? String "op")
    let bit := (row.getObjValAs? String "bit").toOption.getD ""
    let literal := op == "cond_select" && bit.startsWith "0x" &&
      (row.getObjVal? "a").toOption == some (.str "0x01") &&
      (row.getObjVal? "b").toOption == some (.str "0x00")
    unless op == "transient_hash" || literal do continue
    if literal && bit == "0x01" then
      let unused := row.setObjVal! "b" (.str "0x7f")
      let equivalent := Json.obj (file.insert "instructions" (.arr (rows.set! i unused)))
      unless checkAt contract.state call equivalent.compress.toUTF8.data.toList do
        throw (IO.userError s!"{name}.{call.name} row {i}: bit 1 always selects a, so changing b must pass")
    for copy in changes row do
      let changed := Json.obj (file.insert "instructions" (.arr (rows.set! i copy)))
      if checkAt contract.state call changed.compress.toUTF8.data.toList then
        throw (IO.userError s!"{name}.{call.name} accepted changed row {i}: {copy.compress}")
      count := count + 1
  if count > 0 then
    unless checkPlan name.toName contract.constructor contract.state call bytes impact do
      throw (IO.userError s!"{name}.{call.name} failed the plan check")
    IO.println s!"{name}.{call.name}: plan accepted, {count} changed rows refused"

syntax (name := entryVerdicts) "#entry_verdicts " str str : command

open Elab Command in
@[command_elab entryVerdicts]
unsafe def elabEntryVerdicts : CommandElab := fun stx => liftTermElabM do
  let directory := stx[1].isStrLit?.getD ""
  let target := stx[2].isStrLit?.getD ""
  let manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile s!"{directory}/noctium.json"))
  let mut lines := #[]
  for listed in ← IO.ofExcept (Backend.Native.arrayField manifest "contracts") do
    let name ← IO.ofExcept (listed.getObjValAs? String "name")
    let contract ← Meta.evalExpr Contract (mkConst ``Contract) (mkConst name.toName)
    let written ← IO.ofExcept (Backend.Native.arrayField listed "entrypoints")
    unless written.size == contract.entrypoints.length do
      throwError "{name}: the compiler wrote {written.size} entrypoints"
    for (call, item) in contract.entrypoints.zip written.toList do
      let listedName ← IO.ofExcept (item.getObjValAs? String "name")
      unless listedName == call.name do
        throwError "{name}.{call.name}: the compiler wrote {listedName} in its place"
      let file ← IO.ofExcept (item.getObjValAs? String "nativeCircuitFile")
      let bytes := (← IO.FS.readBinFile s!"{directory}/{file}").data.toList
      if checkAt contract.state call bytes then
        let plan ← IO.ofExcept (item.getObjValAs? String "nativePlanFile")
        let impact := (← IO.FS.readBinFile s!"{directory}/{plan}").data.toList
        probe name contract call bytes impact
      lines := lines.push (← judge name bytes contract.state call).compress
  IO.FS.writeFile target (String.join (lines.toList.map (· ++ "\n")))

end Noctium.EntryVerdicts
