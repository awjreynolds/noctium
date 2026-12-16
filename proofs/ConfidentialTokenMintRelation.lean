import proofs.ConfidentialTokenMintNativeSupply

namespace OpenZeppelinPort.ConfidentialTokenMintRelation

open Noctium Noctium.Verification NativeRelation NativeRelationJson
open Lean (Json)

/-- Only the field and 32-byte FAB atoms occur in the selected hash preimages. -/
inductive Atom where
  | field
  | bytes32
  deriving Repr, DecidableEq

/-- The scalar decoder already covers unconditional Impact rows. A conditional
row keeps its guard reference separate from the unconditional relation. -/
inductive Row where
  | scalar (instruction : Instruction)
  | guardedImpact (guard : String) (inputs : List Operand)
  | fromCoordinates (x y : Operand) (dst : String)
  | intoCoordinates (point x y : String)
  | scalarFromNative (value : Operand) (dst : String)
  | mulGenerator (k dst : String)
  | pointMul (point k dst : String)
  | pointAdd (a b dst : String)
  | persistentHash (alignment : List Atom) (inputs : List Operand) (dst : String)
  | bytesIntoNatives (bytes low high : String)
  | encode (k dst : String)
  deriving Repr, DecidableEq

/-- The mint header fixes commitment mode and declares no return values.
The three call arguments are distinct from the ordered transcript inputs. -/
structure MintProgram where
  arguments : List String
  rows : List Row
  deriving Repr, DecidableEq

/-- Wire kinds shared with the delegated burn decoder. -/
inductive Kind where
  | field | point | scalar | digest
  deriving DecidableEq, BEq

abbrev Context := List (String × Kind)

def defineWire (ctx : Context) (kind : Kind) (name : String) : Except String Context := do
  ensure (validIdentifier name && (ctx.lookup name).isNone) s!"invalid or repeated wire '{name}'"
  pure ((name, kind) :: ctx)

def readWire (ctx : Context) (kind : Kind) (name : String) : Except String String := do
  ensure (ctx.lookup name == some kind) s!"wrong or unknown mint wire '{name}'"
  pure name

def fieldOperands (ctx : Context) (args : List Operand) : Except String Unit := do
  for arg in args do
    if let .reference name := arg then
      let _ ← readWire ctx .field name

private def atom (json : Json) : Except String Atom := do
  exactFields json ["tag", "value"]
  ensure ((← stringField json "tag") == "atom") "expected a FAB atom"
  let v ← json.getObjVal? "value"
  match ← stringField v "tag" with
  | "field" =>
    exactFields v ["tag"]
    pure .field
  | "bytes" =>
    exactFields v ["tag", "length"]
    ensure ((← naturalField v "length") == 32) "mint requires a 32-byte hash atom"
    pure .bytes32
  | _ => throw "unknown mint hash atom"

private def twoFields (ctx : Context) (row : Row) (x y : String) :
    Except String (Row × Context) := do
  let ctx ← defineWire ctx .field x
  pure (row, ← defineWire ctx .field y)

private def twoNames (json : Json) : Except String (String × String) := do
  let #[a, b] ← arrayField json "outputs" | throw "expected exactly two output wires"
  pure (← a.getStr?, ← b.getStr?)

/-- Only field-typed operands reach the ordinary scalar relation. The overloaded
addition is resolved from the actual preceding SSA definitions. -/
private def scalarRow (ctx : Context) (inst : Instruction) : Except String (Row × Context) := do
  let result := fun (args : List Operand) (dst : String) => do
    fieldOperands ctx args
    pure (Row.scalar inst, ← defineWire ctx .field dst)
  let checkArgs := fun (args : List Operand) => do
    fieldOperands ctx args
    pure (Row.scalar inst, ctx)
  match inst with
  | .input _ dst => result [] dst
  | .bits a _ | .boolean a | .assert a => checkArgs [a]
  | .equal a b => checkArgs [a, b]
  | .add (.reference a) (.reference b) dst =>
    if ctx.lookup a == some .point then
      let _ ← readWire ctx .point b
      pure (.pointAdd a b dst, ← defineWire ctx .point dst)
    else result [.reference a, .reference b] dst
  | .add a b dst | .mul a b dst | .lessThan a b _ dst | .testEq a b dst => result [a, b] dst
  | .select bit a b dst => result [bit, a, b] dst
  | .impact guard args => checkArgs (guard :: args)
  | .output [] => checkArgs []
  | _ => throw "instruction outside the mint scalar fragment"

def decodeRow (ctx : Context) (json : Json) : Except String (Row × Context) := do
  let sourceWire := fun kind key => do readWire ctx kind (← stringField json key)
  let dst := stringField json "output"
  match ← stringField json "op" with
  | "from_coordinates" =>
    exactFields json ["op", "inputs", "output"]
    let [x, y] ← decodeOperands (← json.getObjVal? "inputs")
      | throw "expected two Jubjub coordinates"
    fieldOperands ctx [x, y]
    let name ← dst
    pure (.fromCoordinates x y name, ← defineWire ctx .point name)
  | "into_coordinates" =>
    exactFields json ["op", "point", "outputs"]
    let p ← sourceWire .point "point"
    let (x, y) ← twoNames json
    twoFields ctx (.intoCoordinates p x y) x y
  | "jubjub_scalar_from_native" =>
    exactFields json ["op", "native", "output"]
    let value ← decodeOperandField json "native"
    fieldOperands ctx [value]
    let name ← dst
    pure (.scalarFromNative value name, ← defineWire ctx .scalar name)
  | "ec_mul_generator" =>
    exactFields json ["op", "scalar", "output"]
    let k ← sourceWire .scalar "scalar"
    let name ← dst
    pure (.mulGenerator k name, ← defineWire ctx .point name)
  | "ec_mul" =>
    exactFields json ["op", "scalar", "a", "output"]
    let p ← sourceWire .point "a"
    let k ← sourceWire .scalar "scalar"
    let name ← dst
    pure (.pointMul p k name, ← defineWire ctx .point name)
  | "persistent_hash" =>
    exactFields json ["op", "alignment", "inputs", "output"]
    let atoms ← (← arrayField json "alignment").toList.mapM atom
    let args ← decodeOperands (← json.getObjVal? "inputs")
    let count := atoms.foldl (fun n a => n + match a with | .field => 1 | .bytes32 => 2) 0
    ensure (!atoms.isEmpty && count == args.length) "mint hash alignment and operand count differ"
    fieldOperands ctx args
    let name ← dst
    pure (.persistentHash atoms args name, ← defineWire ctx .digest name)
  | "bytes_into_natives" =>
    exactFields json ["op", "bytes", "outputs"]
    let source ← sourceWire .digest "bytes"
    let (lo, hi) ← twoNames json
    twoFields ctx (.bytesIntoNatives source lo hi) lo hi
  | "encode" =>
    exactFields json ["op", "input", "outputs"]
    let k ← sourceWire .scalar "input"
    let #[v] ← arrayField json "outputs" | throw "expected one encoded scalar"
    let name ← v.getStr?
    pure (.encode k name, ← defineWire ctx .field name)
  | "impact" =>
    match ← decodeOperandField json "guard" with
    | .immediate _ => scalarRow ctx (← decodeInstruction json)
    | .reference g =>
      exactFields json ["op", "guard", "inputs"]
      let args ← decodeOperands (← json.getObjVal? "inputs")
      fieldOperands ctx (.reference g :: args)
      pure (.guardedImpact g args, ctx)
  | "copy" => throw "copy is outside the mint instruction set"
  | _ => scalarRow ctx (← decodeInstruction json)

/-- Use the existing scalar call decoder for the complete header and the
original scalar instruction decoder for all ordinary field operations. -/
def decode (json : Json) : Except String MintProgram := do
  let fields ← json.getObj?
  let body ← arrayField json "instructions"
  ensure (body.size == 317) "expected 317 mint rows"
  let header ← decodeScalarCall (.obj (fields.insert "instructions" (.arr #[])))
  ensure (header.body.outputArity == 0 && header.body.communicationsCommitment &&
    header.arguments == ConfidentialTokenMintNativeSupply.supplyCall.arguments)
    "unexpected mint communication header"
  let mut ctx := header.arguments.map fun name => (name, Kind.field)
  let mut rows := []
  for jsonRow in body do
    let (row, next) ← decodeRow ctx jsonRow
    if let .scalar (.output _) :: _ := rows then throw "unexpected row after mint output"
    ctx := next
    rows := row :: rows
  let .scalar (.output []) :: _ := rows | throw "missing terminal mint output"
  pure ⟨header.arguments, rows.reverse⟩

/-- Select exactly the 15 ordered supply rows from the fully typed trace. -/
def MintProgram.selected (program : MintProgram) : List Row :=
  (program.rows.drop 2).take 1 ++ (program.rows.drop 205).take 2 ++ program.rows.drop 305

theorem MintProgram.selected_mem {program : MintProgram} {row : Row}
    (h : row ∈ program.selected) : row ∈ program.rows := by
  simp only [MintProgram.selected, List.mem_append] at h
  rcases h with (h | h) | h
  · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
  · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
  · exact List.mem_of_mem_drop h

open ConfidentialTokenMintNativeSupply (supplyCall supplyProgram project)

/-- Agreement of the two supply projections is checked separately from artifact
identity. The caller must bind these bytes to the selected compiler emission. -/
def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  ConfidentialTokenMintNativeSupply.check bytes &&
    match (ArtifactBytes.parse bytes).bind decode with
    | .error _ => _root_.Bool.false
    | .ok p => decide (p.arguments = supplyCall.arguments ∧ p.rows.length = 317 ∧
        p.selected = supplyProgram.instructions.map Row.scalar)

theorem check_sound {bytes : ArtifactBytes.Bytes} (checked : check bytes = _root_.Bool.true) :
    ArtifactBytes.parse bytes = .ok (ArtifactBytes.tree bytes) ∧
    project (ArtifactBytes.tree bytes) = .ok supplyCall ∧
    ∃ p, decode (ArtifactBytes.tree bytes) = .ok p ∧
      p.arguments = supplyCall.arguments ∧ p.rows.length = 317 ∧
      p.selected = supplyProgram.instructions.map Row.scalar := by
  obtain ⟨supply, typed⟩ := _root_.Bool.and_eq_true_iff.mp checked
  obtain ⟨parsed, selected⟩ := ConfidentialTokenMintNativeSupply.check_sound supply
  refine ⟨parsed, selected, ?_⟩
  simp only [parsed, Except.bind] at typed
  cases h : decode (ArtifactBytes.tree bytes) with
  | error message =>
    rw [h] at typed
    contradiction
  | ok p =>
    refine ⟨p, rfl, ?_⟩
    rw [h] at typed
    exact of_decide_eq_true typed

private def changeField (json : Json) (key : String) (v : Json) : Except String Json := do
  pure (.obj ((← json.getObj?).insert key v))

/-- Exercise malformed instructions through the whole decoder, including the
unchanged preceding wire environment. The malformed case must reach the
intended rejection rather than failing on an unrelated input. -/
private def rejectChange (json : Json) (i : Nat) (key : String) (v : Json)
    (reason : String) : IO Unit := do
  let body ← IO.ofExcept (arrayField json "instructions")
  let some row := body[i]? | throw (IO.userError "missing mutation target")
  let changed ← IO.ofExcept (changeField row key v)
  let candidate ← IO.ofExcept (changeField json "instructions" (.arr (body.set! i changed)))
  match decode candidate with
  | .error message =>
    unless message == reason do throw (IO.userError s!"row {i} failed unexpectedly: {message}")
  | .ok _ => throw (IO.userError s!"accepted malformed mint instruction at row {i}")

/-- Run structural checks only. The surrounding audit owns the raw artifact
identity and separate relation and ledger obligations. -/
def run (zkirPath : System.FilePath) : IO Unit := do
  let bytes := (← IO.FS.readBinFile zkirPath).data.toList
  let json ← IO.ofExcept (ArtifactBytes.parse bytes)
  let p ← IO.ofExcept (decode json)
  unless check bytes do throw (IO.userError "mint supply projections disagree")
  unless p.rows[174]? == some (.pointAdd "%v3" "%v95" "%v96") &&
      p.rows[188]? == some (.scalar (.add (.reference "%input_value") (.reference "%v108") "%v116"))
      do throw (IO.userError "mint addition overload mismatch")
  rejectChange json 5 "extra" .null "missing, unknown or mismatched native JSON fields"
  rejectChange json 6 "outputs" (.arr #[.str "%v1", .str "%v1"]) "invalid or repeated wire '%v1'"
  rejectChange json 89 "alignment" (.arr #[]) "mint hash alignment and operand count differ"
  rejectChange json 89 "alignment" (.arr #[Json.mkObj [("tag", .str "atom"),
    ("value", Json.mkObj [("tag", .str "field"), ("length", Lean.toJson (32 : Nat))])]])
    "missing, unknown or mismatched native JSON fields"
  rejectChange json 90 "bytes" (.str "%v0") "wrong or unknown mint wire '%v0'"
  rejectChange json 157 "outputs" (.arr #[]) "expected one encoded scalar"
  rejectChange json 174 "b" (.str "%input_value") "wrong or unknown mint wire '%input_value'"
  rejectChange json 176 "scalar" (.str "%v95") "wrong or unknown mint wire '%v95'"
  rejectChange json 188 "a" (.str "%v116") "wrong or unknown mint wire '%v116'"
  rejectChange json 262 "guard" (.str "%v0") "wrong or unknown mint wire '%v0'"
  let body ← IO.ofExcept (arrayField json "instructions")
  let some impact := body[262]? | throw (IO.userError "missing Impact mutation target")
  let inactive ← IO.ofExcept (changeField impact "guard" (.str "0x00"))
  let candidate ← IO.ofExcept (changeField json "instructions" (.arr (body.set! 262 inactive)))
  let zeroProgram ← IO.ofExcept (decode candidate)
  unless zeroProgram.rows[262]?.any (fun row => match row with
      | .scalar (.impact (.immediate guard) _) => guard == zero
      | _ => .false) do
    throw (IO.userError "literal-zero Impact did not decode as an inactive scalar row")
  rejectChange json 262 "guard" (.str "0x02") "Impact literal guard must be zero or one"
  rejectChange json 316 "vals" (.arr #[.str "%input_value"]) "instruction outside the mint scalar fragment"
  IO.println "mint ZKIR: 317 typed rows, 15 supply rows, 12 malformed rows rejected"

end OpenZeppelinPort.ConfidentialTokenMintRelation
