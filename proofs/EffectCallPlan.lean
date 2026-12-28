import Noctium.Compiler
import proofs.EffectCallDecides

/-! The plan file of one call, and its meaning. Each operand of the file is read back as a typed
expression, and each entry as one operation of the compiler. The program of a plan is the
instruction fields of its operations, evaluated over the values that the host may see. A checked
plan gives exactly the program that the circuit publishes. -/
namespace Noctium.EffectCall

open Verification Verification.NativeRelation Verification.NativeRelationJson
open OpenZeppelinPort.ConfidentialTokenNative
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness)
open Lean (Json)

abbrev Types := List (String × Ty)

def typed (ty : Ty) (e : Sigma Expr) : Except String (Expr ty) :=
  if same : e.1 = ty then .ok (same ▸ e.2) else .error "wrong operand type"

def unsigned (e : Sigma Expr) : Except String ((maximum : Nat) × Expr (.uint maximum)) :=
  match e with
  | ⟨.uint maximum, e⟩ => .ok ⟨maximum, e⟩
  | _ => .error "expected an unsigned operand"

def decimal (text : String) : Except String Nat :=
  match ImpactDecimal.parseCanonical text with
  | some n => .ok n
  | none => .error "noncanonical decimal"

def typeNamed (name : String) : Except String Ty :=
  if name = "Bytes<32>" then .ok (.bytes 32) else
    match ImpactScalarType.parseScalarTypeName name with
    | some ty => .ok ty
    | none => .error "unsupported type"

def pair (here : Json → Except String (Sigma Expr)) (raw : Json) :
    Except String (Sigma Expr × Sigma Expr) := do
  exactFields raw ["tag", "left", "right"]
  return (← here (← raw.getObjVal? "left"), ← here (← raw.getObjVal? "right"))

/-- Read the bindings in order. Each one is in scope for the next. -/
def bindings (operand : Types → Json → Except String (Sigma Expr)) (types : Types) (body : Json) :
    List (String × Json) → Except String (Sigma Expr)
  | [] => operand types body
  | (name, raw) :: rest => do
    let value ← operand types raw
    let inner ← bindings operand ((name, value.1) :: types) body rest
    return ⟨inner.1, .letE name value.2 inner.2⟩

def readExpr (common : List (String × Json) := []) :
    Nat → Types → Json → Except String (Sigma Expr)
  | 0, _, _ => throw "operand is nested too deeply"
  | fuel + 1, types, raw => do
    let here := readExpr common fuel types
    match ← stringField raw "tag" with
    | "sharedLets" =>
      exactFields raw ["tag", "body"]
      bindings (readExpr common fuel) types (← raw.getObjVal? "body") common
    | "bytes32Literal" =>
      exactFields raw ["tag", "values"]
      return ⟨_, .bytes32Literal (← (← arrayField raw "values").toList.mapM Json.getNat?)⟩
    | "bytesLiteral" =>
      exactFields raw ["tag", "length", "values"]
      let length ← naturalField raw "length"
      return ⟨.bytes length, .bytesLiteral length
        (← (← arrayField raw "values").toList.mapM Json.getNat?)⟩
    | "bytesField" =>
      exactFields raw ["tag", "index", "value"]
      return ⟨_, .bytesField (← typed (.bytes 32) (← here (← raw.getObjVal? "value")))
        (← naturalField raw "index")⟩
    | "boolAnd" =>
      let (a, b) ← pair here raw
      return ⟨_, .boolAnd (← typed .bool a) (← typed .bool b)⟩
    | "boolOr" =>
      let (a, b) ← pair here raw
      return ⟨_, .boolOr (← typed .bool a) (← typed .bool b)⟩
    | "boolXor" =>
      let (a, b) ← pair here raw
      return ⟨_, .boolXor (← typed .bool a) (← typed .bool b)⟩
    | "persistentHash32" =>
      exactFields raw ["tag", "value"]
      return ⟨_, .persistentHash32 (← typed (.bytes 32) (← here (← raw.getObjVal? "value")))⟩
    | _ => match ← ImpactExpressionNode.decode raw with
      | .native text => return ⟨_, .native (← decimal text)⟩
      | .bool b => return ⟨_, .bool b⟩
      | .uint maximum text => return ⟨_, .uint (← decimal maximum) (← decimal text)⟩
      | .reference name => match types.lookup name with
        | some ty => return ⟨ty, .ref name⟩
        | none => throw "operand names an undeclared value"
      | .binary .eq left right =>
        let a ← here left
        return ⟨_, .eq a.2 (← typed a.1 (← here right))⟩
      | .binary .less left right =>
        return ⟨_, .ult (← unsigned (← here left)).2 (← unsigned (← here right)).2⟩
      | .binary .add left right =>
        return ⟨_, .add (← typed .native (← here left)) (← typed .native (← here right))⟩
      | .binary .mul left right =>
        return ⟨_, .mul (← typed .native (← here left)) (← typed .native (← here right))⟩
      | .binary .sub left right =>
        return ⟨_, .sub (← typed .native (← here left)) (← typed .native (← here right))⟩
      | .unsigned .add maximum left right =>
        let a ← unsigned (← here left)
        let b ← unsigned (← here right)
        ensure ((← decimal maximum) = a.1 + b.1) "wrong bound of a sum"
        return ⟨_, .uadd a.2 b.2⟩
      | .unsigned .sub maximum left right =>
        let a ← unsigned (← here left)
        ensure ((← decimal maximum) = a.1) "wrong bound of a difference"
        return ⟨_, .usub a.2 (← unsigned (← here right)).2⟩
      | .unsigned .mul maximum left right =>
        let a ← unsigned (← here left)
        let b ← unsigned (← here right)
        ensure ((← decimal maximum) = a.1 * b.1) "wrong bound of a product"
        return ⟨_, .umul a.2 b.2⟩
      | .cast target value => return ⟨_, .cast (← typeNamed target) (← here value).2⟩
      | .bind rows body => bindings (readExpr common fuel) types body rows
      | .assertThen condition body =>
        return ⟨_, .assertE (← typed .bool (← here condition)) (← here body).2⟩
      | .select condition yes no =>
        let a ← here yes
        return ⟨_, .select (← typed .bool (← here condition)) a.2 (← typed a.1 (← here no))⟩
      | .poseidon2 domain left right =>
        return ⟨_, .poseidon2 (← decimal domain) (← typed .native (← here left))
          (← typed .native (← here right))⟩

structure Item where
  guard : Option (Expr .bool)
  op : Backend.Impact.Op

def small (raw : Json) (name : String) (limit : Nat) : Except String Nat := do
  let n ← naturalField raw name
  ensure (n < limit) "operand exceeds its width"
  return n

def readAligned (types : Types) (raw : Json) : Except String Backend.Impact.Aligned := do
  let e ← readExpr [] fuel types (← raw.getObjVal? "expression")
  match ← stringField raw "alignment" with
  | "field" => return .field (← typed .native e)
  | "bit" => return .bitExpr (← typed .bool e)
  | "bytes32" => return .bytes32 (← typed (.bytes 32) e)
  | "u64" => return .counter (← typed _ e)
  | text => match ImpactWireDecoder.byteAlignmentWidth text with
    | some width => return .sized width (← typed .native e)
    | none => throw "unsupported alignment"

def readKey (types : Types) (raw : Json) : Except String Backend.Impact.Aligned := do
  exactFields raw ["alignment", "expression"]
  readAligned types raw

def readKeys (types : Types) (raw : Json) : Except String (List Backend.Impact.Aligned) := do
  (← arrayField raw "keys").toList.mapM (readKey types)

/-- An amount is a number, or an operand of 32 bits. -/
def readAmount (types : Types) (raw : Json) : Except String (Expr (.uint (2 ^ 32 - 1))) := do
  let amount ← raw.getObjVal? "amount"
  match amount.getNat? with
  | .ok n =>
    ensure (n < 2 ^ 32) "amount exceeds 32 bits"
    return .uint _ n
  | .error _ => typed _ (← readExpr [] fuel types amount)

def readCount (types : Types) (raw : Json) (name : String) :
    Except String (Expr (.uint (2 ^ 64 - 1))) := do
  typed _ (← readExpr [] fuel types (← raw.getObjVal? name))

def eventKinds : List EventKind :=
  [.shieldedSpend, .shieldedReceive, .shieldedMint, .shieldedBurn, .unshieldedSpend,
    .unshieldedReceive, .unshieldedMint, .unshieldedBurn, .paused, .unpaused, .misc]

def readBare (types : Types) (raw : Json) : Except String Backend.Impact.Op := do
  match ← stringField raw "op" with
  | "dup" => exactFields raw ["op"]; return .dup
  | "new" => exactFields raw ["op"]; return .newMap
  | "member" => exactFields raw ["op"]; return .member
  | "insert" => exactFields raw ["op", "n"]; return .insert (← small raw "n" 16)
  | "index" => match raw.getObjVal? "key" with
    | .ok key =>
      exactFields raw ["op", "slot", "pushPath", "key"]
      ensure (!(← raw.getObjValAs? _root_.Bool "pushPath")) "a keyed index leaves no path"
      return .mapIndex (← small raw "slot" 256) (← readKey types key)
    | .error _ =>
      exactFields raw ["op", "slot", "pushPath"]
      return .index (← small raw "slot" 256) (← raw.getObjValAs? _root_.Bool "pushPath")
  | "indexPath" =>
    exactFields raw ["op", "slot", "pushPath", "keys"]
    return .indexPath (← small raw "slot" 256) (← raw.getObjValAs? _root_.Bool "pushPath")
      (← readKeys types raw)
  | "push" =>
    exactFields raw ["op", "storage", "alignment", "expression"]
    return .push (← readAligned types raw) (← raw.getObjValAs? _root_.Bool "storage")
  | "popeq" =>
    exactFields raw ["op", "alignment", "expression"]
    return .popeq (← readAligned types raw)
  | "mapRemove" =>
    exactFields raw ["op", "slot", "keys"]
    return .mapRemove (← small raw "slot" 256) (← readKeys types raw)
  | "mapSize" =>
    exactFields raw ["op", "slot", "keys", "expression"]
    return .mapSize (← small raw "slot" 256) (← readKeys types raw)
      (← readCount types raw "expression")
  | "mapIsEmpty" =>
    exactFields raw ["op", "slot", "keys", "destination"]
    return .mapIsEmpty (← small raw "slot" 256) (← readKeys types raw)
      (← stringField raw "destination")
  | "addImmediate" =>
    exactFields raw ["op", "amount"]
    return .addImmediate (← readAmount types raw)
  | "subImmediate" =>
    exactFields raw ["op", "amount"]
    return .subImmediate (← readAmount types raw)
  | "counterLessThan" =>
    exactFields raw ["op", "slot", "keys", "threshold", "destination"]
    return .counterLessThan (← small raw "slot" 256) (← readKeys types raw)
      (← readCount types raw "threshold") (← stringField raw "destination")
  | "counterRaiseTo" =>
    exactFields raw ["op", "slot", "keys", "threshold"]
    return .counterBound (← small raw "slot" 256) (← readKeys types raw) .raiseTo
      (← readCount types raw "threshold")
  | "counterLowerTo" =>
    exactFields raw ["op", "slot", "keys", "threshold"]
    return .counterBound (← small raw "slot" 256) (← readKeys types raw) .lowerTo
      (← readCount types raw "threshold")
  | "listLength" =>
    exactFields raw ["op", "slot", "keys", "expression"]
    return .listLength (← small raw "slot" 256) (← readKeys types raw)
      (← readCount types raw "expression")
  | "listPopFront" =>
    exactFields raw ["op", "slot", "keys"]
    return .listPopFront (← small raw "slot" 256) (← readKeys types raw)
  | "listReset" =>
    exactFields raw ["op", "slot", "keys"]
    return .listReset (← small raw "slot" 256) (← readKeys types raw)
  | "emitEvent" =>
    exactFields raw ["op", "tag", "payload"]
    let tag ← naturalField raw "tag"
    match eventKinds.find? (·.tag = tag) with
    | some kind =>
      return .emitEvent kind (← typed _ (← readExpr [] fuel types (← raw.getObjVal? "payload")))
    | none => throw "unknown event"
  | _ => throw "unsupported operation"

def readItem (types : Types) (raw : Json) : Except String Item := do
  if (← stringField raw "op") = "guarded" then
    exactFields raw ["op", "guard", "operation"]
    return ⟨some (← typed .bool (← readExpr [] fuel types (← raw.getObjVal? "guard"))),
      ← readBare types (← raw.getObjVal? "operation")⟩
  return ⟨none, ← readBare types raw⟩

/-- A value that the host takes from the transcript when its condition holds. -/
structure Taken where
  name : String
  ty : Ty
  guard : Option (Expr .bool)

structure Returned where
  name : String
  value : Sigma Expr

/-- The parts of a plan. A host takes the declared values, evaluates the outputs of the circuit,
builds the operations and evaluates the returns. The tests and the constraints name the assertions
of the source. -/
structure HostPlan where
  reads : List Taken
  tests : List (Expr .bool)
  items : List Item
  returns : List Returned
  outputs : List Returned
  constraints : List (Expr .bool)
  file : Json

def nameAndType (raw : Json) : Except String (String × Ty) := do
  return (← stringField raw "name", ← typeNamed (← stringField raw "type"))

def optional (raw : Json) (name : String) : Option Json := (raw.getObjVal? name).toOption

/-- The two parts of a Bytes32 value in the transcript. -/
def projections (name : String) : Json :=
  let part (index : Nat) (type : String) := Json.mkObj [
    ("name", .str ("_noctium_bytes_" ++ name ++ "_" ++ toString index)), ("type", .str type)]
  .arr #[part 0 "UIntRange<256>",
    part 1 ("UIntRange<" ++ toString (2 ^ 248) ++ ">")]

/-- Read one declared value. The host needs the parts of a Bytes32 value from the ledger. A public
argument has none. -/
def readDeclared (argument : _root_.Bool) (types : Types) (raw : Json) : Except String Taken := do
  let (name, ty) ← nameAndType raw
  let parted := !argument && ty = .bytes 32
  exactFields raw (["name", "type"] ++ (if parted then ["projections"] else []) ++
    if (optional raw "guard").isSome then ["guard"] else [])
  if parted then
    ensure ((← raw.getObjVal? "projections") == projections name) "wrong parts of a declared value"
  match optional raw "guard" with
  | none => return ⟨name, ty, none⟩
  | some guard => return ⟨name, ty, some (← typed .bool (← readExpr [] fuel types guard))⟩

def readReturned (types : Types) (raw : Json) : Except String Returned := do
  exactFields raw ["name", "type", "visibility", "expression"]
  let (name, ty) ← nameAndType raw
  ensure ((← stringField raw "visibility") = "public") "a return is public"
  return ⟨name, ⟨ty, ← typed ty (← readExpr [] fuel types (← raw.getObjVal? "expression"))⟩⟩

/-- The bindings that the outputs and the constraints share. -/
def commonBindings (circuit : Json) : Except String (List (String × Json)) := do
  match ← ImpactExpressionNode.decode (.mkObj [("tag", "lets"),
      ("bindings", ← circuit.getObjVal? "sharedBindings"), ("body", .null)]) with
  | .bind rows _ => return rows
  | _ => throw "malformed shared bindings"

def readOutput (common : List (String × Json)) (types : Types) (raw : Json) :
    Except String Returned := do
  let (name, ty) ← nameAndType raw
  let value ← bindings (readExpr common fuel) types (← raw.getObjVal? "expression") common
  return ⟨name, ⟨ty, ← typed ty value⟩⟩

def privateInputs (call : Entrypoint) : List Input :=
  call.circuit.inputs.filter (·.visibility = .«private»)

/-- Read a plan for this call. A plan may also name the circuit's outputs and its private inputs.
A plan with calls to other contracts, hosted inputs or an earlier state is refused. -/
def readPlan (call : Entrypoint) (raw : Json) : Except String HostPlan := do
  ensure (PlanFields.listed raw) "unlisted plan field"
  for name in ["continuations", "callInputs", "priorState", "opaqueBytesCodec"] do
    ensure (optional raw name).isNone "unsupported plan field"
  ensure ((← stringField raw "entrypoint") = call.name) "plan of another entrypoint"
  let declared := (← arrayField raw "reads").toList
  let types := (← declared.mapM nameAndType) ++
    call.circuit.outputs.map (fun out => (out.name, out.ty)) ++
    (privateInputs call).map fun input => (input.name, input.ty)
  let returns ← match optional raw "returns" with
    | none => pure []
    | some rows => (← rows.getArr?).toList.mapM (readReturned types)
  let circuit ← raw.getObjVal? "circuit"
  let common ← commonBindings circuit
  let arguments := (call.circuit.inputs.filter (·.visibility = .«public»)).length
  return {
    reads := ← declared.zipIdx.mapM fun (row, i) => readDeclared (i < arguments) types row
    tests := ← (← arrayField raw "guards").toList.mapM fun test => do
      typed .bool (← readExpr [] fuel types test)
    items := ← (← arrayField raw "operations").toList.mapM (readItem types)
    returns := returns
    outputs := ← (← arrayField circuit "outputs").toList.mapM (readOutput common types)
    constraints := ← (← arrayField circuit "constraints").toList.mapM fun test => do
      typed .bool (← readExpr common fuel types test)
    file := raw }

def hostPlan (call : Entrypoint) (bytes : ArtifactBytes.Bytes) : Except String HostPlan :=
  (ArtifactBytes.parseWithLimit (1024 * 1024) bytes).bind (readPlan call)

def groupValue (ctx : EvalContext) (env : EvalEnv) (group : List (Expr .native)) :
    Option (List Scalar) :=
  group.mapM fun e => (e.eval ctx env).toOption.map scalar

def Item.active (ctx : EvalContext) (env : EvalEnv) (item : Item) : Option _root_.Bool :=
  match item.guard with
  | none => some Bool.true
  | some condition => (condition.eval ctx env).toOption

/-- The instructions of one entry. An entry whose condition is false gives none, and its operands
are not evaluated. -/
def Item.program (ctx : EvalContext) (env : EvalEnv) (item : Item) :
    Option (List (List Scalar)) := do
  let active ← item.active ctx env
  if active then item.op.fieldGroups.mapM (groupValue ctx env) else some []

def program (ctx : EvalContext) (env : EvalEnv) (items : List Item) :
    Option (List (List Scalar)) :=
  (items.mapM (Item.program ctx env)).map List.flatten

/-- The wire of one instruction field. A Bool is published as zero or one. -/
def partOf (steps : List Step) (Γ : Symbols) : Expr .native → Option Part
  | .select condition (.native 1) (.native 0) => do
    let f ← locate steps fuel Γ condition
    let .field a := f.rep | none
    return ⟨a, Bool.true⟩
  | .cast (source := .bool) .native condition => do
    let f ← locate steps fuel Γ condition
    let .field a := f.rep | none
    return ⟨a, Bool.true⟩
  | e => do
    let f ← locate steps fuel Γ e
    let .field a := f.rep | none
    return ⟨a, Bool.false⟩

/-- The wires of a value while `g` is one. A selection on `g` is then its first alternative. -/
def whileOn (steps : List Step) (g : Operand) : Symbols → {ty : Ty} → Expr ty → Option Rep
  | Γ, _, .letE (source := source) name value body => do
    let v ← locate steps fuel Γ value
    whileOn steps g ((name, (source, v.rep)) :: Γ) body
  | Γ, _, .select condition yes no => do
    let c ← locate steps fuel Γ condition
    guard (c.rep = .field g)
    discard (locate steps fuel Γ no)
    whileOn steps g Γ yes
  | Γ, _, e => (locate steps fuel Γ e).map (·.rep)

/-- The wire of one field of an active instruction. -/
def fieldOf (steps : List Step) (Γ : Symbols) (g : Operand) (e : Expr .native) : Option Part :=
  match partOf steps Γ e with
  | some p => some p
  | none => match e with
    | .bytesField (length := 32) value index => do
      let .bytes hi lo ← whileOn steps g Γ value | none
      match index with
      | 0 => return ⟨hi, Bool.false⟩
      | 1 => return ⟨lo, Bool.false⟩
      | _ => none
    | .letE (source := source) _ value (.native 0) =>
      if source = .bytes 0 ∧ emptyLiteral value then some (lit 0) else none
    | _ => none

def carried (steps : List Step) (Γ : Symbols) (g : Operand) :
    List (Expr .native) → List Operand → _root_.Bool
  | [], [] => Bool.true
  | e :: es, a :: as' => (match fieldOf steps Γ g e with
    | some p => carries steps g p a
    | none => Bool.false) && carried steps Γ g es as'
  | _, _ => Bool.false

/-- One Impact row for each instruction, in order. The rows that follow are returned. -/
def rowsOf (steps : List Step) (Γ : Symbols) (g : Operand) : List (List (Expr .native)) →
    List (Operand × List Operand) → Option (List (Operand × List Operand))
  | [], rows => some rows
  | group :: groups, (h, fields) :: rows =>
    if g = h ∧ carried steps Γ g group fields then rowsOf steps Γ g groups rows else none
  | _, _ => none

def guardWire (steps : List Step) (Γ : Symbols) : Option (Expr .bool) → Option Operand
  | none => some (.immediate one)
  | some condition => do
    let f ← locate steps fuel Γ condition
    let .field g := f.rep | none
    return g

def fits (steps : List Step) (Γ : Symbols) :
    List Item → List (Operand × List Operand) → _root_.Bool
  | [], rows => rows.isEmpty
  | item :: items, rows => match guardWire steps Γ item.guard with
    | some g => match rowsOf steps Γ g item.op.fieldGroups rows with
      | some rest => fits steps Γ items rest
      | none => Bool.false
    | none => Bool.false

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Step} {Γ : Symbols}
  {env : EvalEnv}

private theorem field_native {a : Operand} {v : Nat}
    (is : (Rep.field a).Is ctx w .native v) : a.read w.native = scalar v := by
  rw [← show (a.read w.native).val = v from is, scalar_val]

private theorem partOf_sound (modulus : ctx.modulus = Field.modulus)
    (rows : ∀ step ∈ steps, Holds ctx hash w step) (bound : Bound ctx w Γ env)
    {e : Expr .native} {p : Part} (found : partOf steps Γ e = some p) :
    ∃ v, e.eval ctx env = .ok v ∧ p.read w = scalar v ∧ p.Fine w := by
  have defined : ∀ step ∈ steps, Defines ctx w step := fun step inside =>
    defines_of_holds (hash := hash) (rows step inside)
  unfold partOf at found
  split at found
  · rename_i condition
    obtain ⟨⟨rep, _, _⟩, located, found⟩ := Option.bind_eq_some_iff.mp found
    cases rep <;> cases found
    obtain ⟨b, value, is, _⟩ := locate_sound (hash := hash) modulus defined located bound
      (.inl rows)
    have wired : _ = bit b := is
    have positive : 1 < ctx.modulus := by rw [modulus]; decide
    refine ⟨if b then 1 else 0, ?_, ?_, fun _ => ?_⟩
    · rw [Expr.eval, value, Expr.eval, Expr.eval]
      simp [positive, Nat.lt_trans Nat.zero_lt_one positive, Bind.bind, Except.bind, Pure.pure,
        Except.pure]
    · rw [Part.read, wired]; cases b <;> rfl
    · rw [Part.read, wired]; cases b <;> simp [bit]
  · rename_i condition
    obtain ⟨⟨rep, _, _⟩, located, found⟩ := Option.bind_eq_some_iff.mp found
    cases rep <;> cases found
    obtain ⟨b, value, is, _⟩ := locate_sound (hash := hash) modulus defined located bound
      (.inl rows)
    have wired : _ = bit b := is
    have positive : 1 < ctx.modulus := by rw [modulus]; decide
    refine ⟨if b then 1 else 0, ?_, ?_, fun _ => ?_⟩
    · have shape : (Expr.cast .native condition).eval ctx env =
          (condition.eval ctx env >>= fun b => if (if b then 1 else 0) < ctx.modulus then
            Except.ok (if b then 1 else 0) else .error "noncanonical scalar conversion") := by
        rw [Expr.eval]; rfl
      rw [shape, value]
      cases b <;> simp [positive, Nat.lt_trans Nat.zero_lt_one positive, Bind.bind, Except.bind]
    · rw [Part.read, wired]; cases b <;> rfl
    · rw [Part.read, wired]; cases b <;> simp [bit]
  · obtain ⟨⟨rep, _, _⟩, located, found⟩ := Option.bind_eq_some_iff.mp found
    cases rep <;> cases found
    obtain ⟨v, value, is, _⟩ := locate_sound (hash := hash) modulus defined located bound
      (.inl rows)
    exact ⟨v, value, field_native is, by simp [Part.Fine]⟩

private theorem ok_bind {α β : Type} {x : Except String α} {g : α → Except String β} {a : α}
    (h : x = .ok a) : (x >>= g) = g a := by rw [h]; rfl

private theorem whileOn_sound (modulus : ctx.modulus = Field.modulus)
    (rows : ∀ step ∈ steps, Holds ctx hash w step) {g : Operand}
    (active : g.read w.native = one) {ty : Ty} {e : Expr ty} {rep : Rep}
    (bound : Bound ctx w Γ env) (found : whileOn steps g Γ e = some rep) :
    ∃ v, e.eval ctx env = .ok v ∧ rep.Is ctx w ty v := by
  have defined : ∀ step ∈ steps, Defines ctx w step := fun step inside =>
    defines_of_holds (hash := hash) (rows step inside)
  fun_induction whileOn steps g Γ e generalizing env with
  | case1 Γ ty source name value body ih =>
    obtain ⟨f, located, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨u, first, is, _⟩ := locate_sound (hash := hash) modulus defined located bound
      (.inl rows)
    obtain ⟨v, second, holds⟩ := ih f (env := (name, Value.pack source u) :: env) (by
      intro other found_ rep_ at_
      rw [List.lookup_cons] at at_ ⊢
      cases same : other == name <;> rw [same] at at_
      · exact bound other found_ rep_ at_
      · cases at_; exact ⟨u, rfl, is⟩) found
    exact ⟨v, by rw [Expr.eval, ok_bind first, second], holds⟩
  | case2 Γ ty condition yes no ih =>
    obtain ⟨c, located, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, same, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, other, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, blank, _⟩ := Option.map_eq_some_iff.mp other
    have same : c.rep = .field g := by simpa [guard] using same
    obtain ⟨b, picked, is, _⟩ := locate_sound (hash := hash) modulus defined located bound
      (.inl rows)
    obtain ⟨z, unused, _⟩ := locate_sound (hash := hash) modulus defined blank bound (.inl rows)
    obtain ⟨v, value, holds⟩ := ih bound found
    rw [same] at is
    have on : b = Bool.true := by
      have wired : g.read w.native = bit b := is
      rw [active] at wired
      cases b
      · exact absurd wired.symm zero_ne_one
      · rfl
    subst on
    exact ⟨v, by rw [Expr.eval, ok_bind picked, ok_bind value, ok_bind unused]; rfl, holds⟩
  | case3 Γ ty e =>
    obtain ⟨f, located, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨v, value, is, _⟩ := locate_sound (hash := hash) modulus defined located bound
      (.inl rows)
    exact ⟨v, value, is⟩

private theorem empty_value {ty : Ty} {e : Expr ty} (none_ : ty = .bytes 0)
    (literal : emptyLiteral e = Bool.true) : ∃ v, e.eval ctx env = .ok v := by
  cases e <;> try contradiction
  rename_i values
  cases List.isEmpty_iff.mp literal
  cases none_
  exact ⟨[], by simp [Expr.eval, Pure.pure, Except.pure]⟩

private theorem limb_sound (modulus : ctx.modulus = Field.modulus)
    (rows : ∀ step ∈ steps, Holds ctx hash w step) {value : Expr (.bytes 32)} {v : List Nat}
    {hi lo a : Operand} {index : Nat} (known : value.eval ctx env = .ok v)
    (is : (Rep.bytes hi lo).Is ctx w (.bytes 32) v)
    (picked : (index = 0 ∧ a = hi) ∨ (index = 1 ∧ a = lo)) :
    ∃ n, (Expr.bytesField value index).eval ctx env = .ok n ∧ a.read w.native = scalar n := by
  have defined : ∀ step ∈ steps, Defines ctx w step := fun step inside =>
    defines_of_holds (hash := hash) (rows step inside)
  let Γ : Symbols := [("value", (.bytes 32, .bytes hi lo))]
  let single : EvalEnv := [("value", Value.pack (.bytes 32) v)]
  have bound : Bound ctx w Γ single := by
    intro name ty rep at_
    rw [List.lookup_cons] at at_ ⊢
    cases same : name == "value" <;> rw [same] at at_
    · cases at_
    · cases at_; exact ⟨v, rfl, is⟩
  have whole : locate steps fuel Γ (.ref (ty := .bytes 32) "value") =
      some ⟨.bytes hi lo, [], []⟩ := rfl
  obtain ⟨u, named, _⟩ := locate_sound (hash := hash) modulus defined whole bound (.inl rows)
  have same : u = v := by
    rw [Expr.eval] at named
    simp only [single, List.lookup_cons, beq_self_eq_true, Value.pack, Value.as] at named
    repeat' split at named
    all_goals try contradiction
    rename_i shown _
    split at shown <;> try contradiction
    cases shown
    exact (Except.ok.inj named).symm
  subst same
  have limb : locate steps fuel Γ (.bytesField (.ref (ty := .bytes 32) "value") index) =
      some ⟨.field a, [], []⟩ := by
    rcases picked with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  obtain ⟨n, part, wired, _⟩ := locate_sound (hash := hash) modulus defined limb bound (.inl rows)
  refine ⟨n, ?_, field_native wired⟩
  rw [Expr.eval, ok_bind named] at part
  rw [Expr.eval, ok_bind known]
  exact part

private theorem fieldOf_sound (modulus : ctx.modulus = Field.modulus)
    (rows : ∀ step ∈ steps, Holds ctx hash w step) (bound : Bound ctx w Γ env) {g : Operand}
    (active : g.read w.native = one) {e : Expr .native} {p : Part}
    (found : fieldOf steps Γ g e = some p) :
    ∃ v, e.eval ctx env = .ok v ∧ p.read w = scalar v ∧ p.Fine w := by
  unfold fieldOf at found
  split at found
  · rename_i located
    cases found
    exact partOf_sound modulus rows bound located
  · split at found <;> try contradiction
    · rename_i value index
      obtain ⟨rep, located, found⟩ := Option.bind_eq_some_iff.mp found
      cases rep <;> try contradiction
      rename_i hi lo
      obtain ⟨v, known, is⟩ := whileOn_sound modulus rows active bound located
      dsimp only at found
      split at found <;> cases found
      · obtain ⟨n, part, wired⟩ := limb_sound modulus rows known is (.inl ⟨rfl, rfl⟩)
        exact ⟨n, part, wired, by simp [Part.Fine]⟩
      · obtain ⟨n, part, wired⟩ := limb_sound modulus rows known is (.inr ⟨rfl, rfl⟩)
        exact ⟨n, part, wired, by simp [Part.Fine]⟩
    · rename_i value _
      rw [Option.ite_none_right_eq_some] at found
      obtain ⟨⟨none_, literal⟩, found⟩ := found
      cases found
      obtain ⟨v, known⟩ := empty_value (ctx := ctx) (env := env) none_ literal
      have positive : 0 < ctx.modulus := by rw [modulus]; decide
      refine ⟨0, ?_, rfl, by simp [Part.Fine]⟩
      rw [Expr.eval, ok_bind known, Expr.eval]
      simp [positive, Pure.pure, Except.pure]

private theorem carried_sound (modulus : ctx.modulus = Field.modulus)
    (rows : ∀ step ∈ steps, Holds ctx hash w step) (bound : Bound ctx w Γ env) {g : Operand}
    (active : g.read w.native = one) {group : List (Expr .native)} {fields : List Operand}
    (ok : carried steps Γ g group fields = Bool.true) :
    groupValue ctx env group = some (fields.map (·.read w.native)) := by
  have defined : ∀ step ∈ steps, Defines ctx w step := fun step inside =>
    defines_of_holds (hash := hash) (rows step inside)
  induction group generalizing fields with
  | nil => cases fields <;> first | rfl | contradiction
  | cons e group ih =>
    cases fields with
    | nil => contradiction
    | cons a fields =>
      rw [carried, Bool.and_eq_true] at ok
      obtain ⟨here, others⟩ := ok
      split at here <;> try contradiction
      rename_i p found
      obtain ⟨v, value, reads, fine⟩ := fieldOf_sound modulus rows bound active found
      have next := ih others
      unfold groupValue at next ⊢
      rw [List.mapM_cons, next, value]
      simp [Except.toOption, carries_read defined here fine active, reads]

private theorem rowsOf_sound (modulus : ctx.modulus = Field.modulus)
    (holds : ∀ step ∈ steps, Holds ctx hash w step) (bound : Bound ctx w Γ env) {g : Operand}
    {groups : List (List (Expr .native))} {rows rest : List (Operand × List Operand)}
    (ok : rowsOf steps Γ g groups rows = some rest) :
    ∃ front, rows.filterMap (readRow w) = front ++ rest.filterMap (readRow w) ∧
      (g.read w.native = one → groups.mapM (groupValue ctx env) = some front) ∧
      (g.read w.native ≠ one → front = []) := by
  induction groups generalizing rows with
  | nil => cases ok; exact ⟨[], rfl, fun _ => rfl, fun _ => rfl⟩
  | cons group groups ih =>
    cases rows with
    | nil => contradiction
    | cons row rows =>
      obtain ⟨h, fields⟩ := row
      rw [rowsOf] at ok
      split at ok <;> try contradiction
      rename_i same
      obtain ⟨rfl, same⟩ := same
      obtain ⟨front, eq, on, off⟩ := ih ok
      by_cases active : g.read w.native = one
      · refine ⟨fields.map (·.read w.native) :: front, ?_, fun _ => ?_, fun no => absurd active no⟩
        · rw [List.filterMap_cons, readRow, ite_eq_left active, eq]; rfl
        · rw [List.mapM_cons, carried_sound modulus holds bound active same, on active]; rfl
      · refine ⟨front, ?_, fun yes => absurd yes active, off⟩
        rw [List.filterMap_cons, readRow, ite_eq_right active, eq]

/-- A plan whose operations fit the Impact rows gives the program that the circuit publishes. -/
theorem fits_sound (modulus : ctx.modulus = Field.modulus)
    (holds : ∀ step ∈ steps, Holds ctx hash w step) (bound : Bound ctx w Γ env)
    {items : List Item} {rows : List (Operand × List Operand)}
    (ok : fits steps Γ items rows = Bool.true) :
    program ctx env items = some (rows.filterMap (readRow w)) := by
  have defined : ∀ step ∈ steps, Defines ctx w step := fun step inside =>
    defines_of_holds (hash := hash) (holds step inside)
  induction items generalizing rows with
  | nil =>
    cases List.isEmpty_iff.mp ok
    rfl
  | cons item items ih =>
    rw [fits] at ok
    split at ok <;> try contradiction
    rename_i g wired
    split at ok <;> try contradiction
    rename_i rest split_
    obtain ⟨front, eq, on, off⟩ := rowsOf_sound modulus holds bound split_
    have condition : ∃ b, item.active ctx env = some b ∧ g.read w.native = bit b := by
      unfold Item.active
      cases found : item.guard with
      | none => rw [found] at wired; cases wired; exact ⟨Bool.true, rfl, rfl⟩
      | some c =>
        rw [found] at wired
        obtain ⟨⟨rep, _, _⟩, located, wired⟩ := Option.bind_eq_some_iff.mp wired
        cases rep <;> cases wired
        obtain ⟨b, value, is, _⟩ := locate_sound (hash := hash) modulus defined located bound
          (.inl holds)
        exact ⟨b, by simp [value, Except.toOption], is⟩
    obtain ⟨b, guarded, flag⟩ := condition
    have here : item.program ctx env = some front := by
      unfold Item.program
      rw [guarded]
      cases b
      · rw [off (by rw [flag]; decide)]; rfl
      · exact on (by rw [flag]; rfl)
    have next := ih ok
    unfold program at next ⊢
    rw [List.mapM_cons, here]
    obtain ⟨parts, ran, flat⟩ := Option.map_eq_some_iff.mp next
    rw [ran, eq, ← flat]
    rfl

/-- The transcript values that the host takes, in the declared order. A value whose condition is
false is not in the transcript. -/
def activeWhen (ctx : EvalContext) (env : EvalEnv) : Option (Expr .bool) → Option _root_.Bool
  | none => some Bool.true
  | some condition => (condition.eval ctx env).toOption

def Taken.tape (ctx : EvalContext) (env : EvalEnv) (taken : Taken) : Option (List Scalar) :=
  (activeWhen ctx env taken.guard).bind fun active => if active then
    ((Expr.ref (ty := taken.ty) taken.name).eval ctx env).toOption.map fun v =>
      valueFields (Value.pack taken.ty v)
  else some []

def readTape (ctx : EvalContext) (env : EvalEnv) (reads : List Taken) : Option (List Scalar) :=
  (reads.mapM (Taken.tape ctx env)).map List.flatten

def returnTape (ctx : EvalContext) (env : EvalEnv) (returns : List Returned) :
    Option (List Scalar) :=
  (returns.mapM fun (out : Returned) => (out.value.2.eval ctx env).toOption.map fun v =>
    valueFields (Value.pack out.value.1 v)).map List.flatten

def wiresOf : Rep → Option (List Operand)
  | .field a => some [a]
  | .bytes hi lo => some [hi, lo]
  | _ => none

def valueWires (steps : List Step) (Γ : Symbols) {ty : Ty} (e : Expr ty) : Option (List Operand) :=
  (locate steps fuel Γ e).bind fun f => wiresOf f.rep

def named : Operand → Option String
  | .reference name => some name
  | _ => none

def conditionWire (steps : List Step) (Γ : Symbols) :
    Option (Expr .bool) → Option (Option String)
  | none => some none
  | some condition => match valueWires steps Γ condition with
    | some [wire] => (named wire).map some
    | _ => none

def conditionOperand : Option String → Operand
  | none => .immediate one
  | some g => .reference g

/-- The public input behind a wire. A conditional value may pass through a selection. -/
def source (steps : List Step) (g : Option String) (a : Operand) : Option String :=
  ((inputNames .«public» steps).map Prod.snd).find? fun name =>
    gated steps (conditionOperand g) (.reference name) a

/-- The transcript wires of one declared value, with the wire of its condition. -/
def Taken.wires (steps : List Step) (Γ : Symbols) (taken : Taken) :
    Option (List (Option String × String)) :=
  (conditionWire steps Γ taken.guard).bind fun g =>
    (valueWires steps Γ (Expr.ref (ty := taken.ty) taken.name)).bind fun wires =>
      (wires.mapM (source steps g)).map fun names => names.map (g, ·)

/-- The circuit asserts this condition. -/
def asserted (steps : List Step) (Γ : Symbols) (test : Expr .bool) : _root_.Bool :=
  match valueWires steps Γ test with
  | some [a] => a = .immediate one || steps.contains (instr (.assert a))
  | _ => Bool.false

/-- The circuit forces this wire to zero. -/
def silent (steps : List Step) (a : Operand) : _root_.Bool := steps.any fun
  | .base (.shared (.scalar (.testEq b (.immediate v) d))) => b = a && v = zero &&
    steps.contains (instr (.assert (.reference d)))
  | _ => Bool.false

def expressionNames {ty : Ty} (e : Expr ty) : List String := Backend.Impact.expressionNames e

/-- The names that a plan uses. -/
def HostPlan.names (plan : HostPlan) : List String :=
  plan.reads.flatMap (fun taken => (taken.guard.map expressionNames).getD []) ++
    plan.tests.flatMap expressionNames ++
    plan.items.flatMap (fun item => (item.guard.map expressionNames).getD [] ++
      item.op.fieldGroups.flatten.flatMap expressionNames) ++
    plan.returns.flatMap (fun out => expressionNames out.value.2) ++
    plan.outputs.flatMap (fun out => expressionNames out.value.2) ++
    plan.constraints.flatMap expressionNames

/-- The private inputs that some part of this plan names. -/
def opened (call : Entrypoint) (plan : HostPlan) : List String :=
  ((privateInputs call).map (·.name)).filter plan.names.contains

/-- Every name except the private inputs that the plan does not need. -/
def visible (call : Entrypoint) (plan : HostPlan) (name : String) : _root_.Bool :=
  (opened call plan).contains name || !((privateInputs call).map (·.name)).contains name

/-- The declared membership reads of absent keys. The source gives them no name. -/
def HostPlan.absent (plan : HostPlan) : List String :=
  ((List.range plan.reads.length).map absence).filter fun name =>
    plan.reads.any (·.name = name)

/-- The values of the host: those of the source run, and false for each absent key. -/
def view (call : Entrypoint) (plan : HostPlan) (env : EvalEnv) : EvalEnv :=
  plan.absent.map (·, .bool Bool.false) ++ env.filter fun row => visible call plan row.1

def absentWire (name : String) : Operand := .reference ("%input_" ++ name)

def hostSymbols (call : Entrypoint) (plan : HostPlan) (Γ : Symbols) : Symbols :=
  plan.absent.map (fun name => (name, (.bool, .field (absentWire name)))) ++
    Γ.filter fun row => visible call plan row.1

/-- The assertions of the source in the form of the plan, after `count` public values. The compiler
gives a conditional assertion another form, so its place is open here. -/
def required : Nat → List Conditional → List (Option Json)
  | _, [] => []
  | count, (.require condition, guard) :: rest =>
    (if guard.isNone then some (NativeExpression.toJson condition) else none) ::
      required count rest
  | count, (.requireAbsent .., _) :: rest =>
    some (NativeExpression.toJson (.eq (.ref (absence count) : Expr .bool) (.bool Bool.false))) ::
      required (count + 1) rest
  | count, (effect, _) :: rest => required (count + reads effect) rest

/-- The plan names the assertions of the source in their order and without another test. -/
def testsSource (call : Entrypoint) (plan : HostPlan) : _root_.Bool :=
  let expected := required (opening call) (conditional call)
  match arrayField plan.file "guards" with
  | .ok written => written.size = expected.length &&
      (written.toList.zip expected).all fun (test, assertion) => assertion.all (· == test)
  | .error _ => Bool.false

/-- The plans that the compiler writes for this call of the source. A plan names the standalone
circuit file only when the build writes one. -/
def writtenPlans (contract : Lean.Name) (ctor : Option Constructor) (decls : List StateDecl)
    (call : Entrypoint) : List Json :=
  let call := Passes.pruneEntrypoint call
  match Backend.Impact.lower decls call with
  | .ok lowered => [Bool.true, Bool.false].map fun standalone =>
      Compiler.nativePlanJson TargetProfile.current contract decls ctor call lowered standalone
  | .error _ => []

/-- The file is a plan that the compiler writes for this call of the source, in every field. -/
def describesSource (contract : Lean.Name) (ctor : Option Constructor) (decls : List StateDecl)
    (call : Entrypoint) (plan : HostPlan) : _root_.Bool :=
  (writtenPlans contract ctor decls call).any (plan.file == ·)

/-- The output expression and the output name have the same wires. -/
def computed (steps : List Step) (Γ : Symbols) (out : Returned) : _root_.Bool :=
  match locate steps fuel Γ out.value.2,
      locate steps fuel Γ (Expr.ref (ty := out.value.1) out.name) with
  | some value, some known => value.rep = known.rep
  | _, _ => Bool.false

/-- The plan takes the transcript values of the circuit in their order, has one instruction for
each Impact row and returns the returned wires. Its outputs are the outputs of the circuit. The
circuit asserts each test and each constraint. -/
def agreesPlan (steps : List Step) (call : Entrypoint) (final : Symbols) (plan : HostPlan) :
    _root_.Bool :=
  let Γ := hostSymbols call plan final
  plan.absent.all (fun name => silent steps (absentWire name)) &&
    (plan.reads.mapM (Taken.wires steps Γ)).map List.flatten = some (inputNames .«public» steps) &&
    plan.tests.all (asserted steps Γ) && fits steps Γ plan.items (steps.filterMap impactRow) &&
    (plan.returns.mapM fun (out : Returned) => valueWires steps Γ out.value.2).map List.flatten =
      some (returnRow steps) &&
    plan.outputs.all (computed steps Γ) && plan.constraints.all (asserted steps Γ)

/-- The part of `checkPlan` that follows the parsing of both files. `written` are the plans that
the compiler writes for this call of the source. -/
def checkParsed (steps : List Step) (call : Entrypoint) (final : Symbols) (written : List Json)
    (file : Json) : _root_.Bool :=
  match readPlan call file with
  | .ok plan => written.any (plan.file == ·) && testsSource call plan &&
      agreesPlan steps call final plan
  | .error _ => Bool.false

def checkPlan (contract : Lean.Name) (ctor : Option Constructor) (decls : List StateDecl)
    (call : Entrypoint) (circuit impact : ArtifactBytes.Bytes) : _root_.Bool :=
  match circuitRows circuit, ArtifactBytes.parseWithLimit (1024 * 1024) impact with
  | .ok steps, .ok file => match compileParts steps decls call with
    | some p => checkParsed steps call p.final (writtenPlans contract ctor decls call) file
    | none => Bool.false
  | _, _ => Bool.false

private theorem computed_sound (modulus : ctx.modulus = Field.modulus)
    (rows : ∀ step ∈ steps, Holds ctx hash w step) (bound : Bound ctx w Γ env) {out : Returned}
    (ok : computed steps Γ out = Bool.true) : ∃ v, out.value.2.eval ctx env = .ok v ∧
      (Expr.ref (ty := out.value.1) out.name).eval ctx env = .ok v := by
  have defined : ∀ step ∈ steps, Defines ctx w step := fun step inside =>
    defines_of_holds (hash := hash) (rows step inside)
  unfold computed at ok
  split at ok <;> try contradiction
  rename_i value known here there
  obtain ⟨v, first, is, _⟩ := locate_sound (hash := hash) modulus defined here bound (.inl rows)
  obtain ⟨u, second, is', _⟩ := locate_sound (hash := hash) modulus defined there bound (.inl rows)
  rw [of_decide_eq_true ok] at is
  cases is.unique is'
  exact ⟨v, first, second⟩

private theorem wires_sound (modulus : ctx.modulus = Field.modulus)
    (rows : ∀ step ∈ steps, Holds ctx hash w step) (bound : Bound ctx w Γ env) {ty : Ty}
    {e : Expr ty} {wires : List Operand} (found : valueWires steps Γ e = some wires) :
    ∃ v, e.eval ctx env = .ok v ∧
      wires.map (·.read w.native) = valueFields (Value.pack ty v) := by
  have defined : ∀ step ∈ steps, Defines ctx w step := fun step inside =>
    defines_of_holds (hash := hash) (rows step inside)
  obtain ⟨f, located, shown⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨v, value, is, _⟩ := locate_sound (hash := hash) modulus defined located bound
    (.inl rows)
  refine ⟨v, value, ?_⟩
  obtain ⟨rep, _, _⟩ := f
  cases rep <;> cases shown
  · cases ty <;> try exact is.elim
    · exact congrArg (· :: []) (field_native is)
    · exact congrArg (· :: []) is
    · exact congrArg (· :: []) (by rw [← is.1, scalar_val])
  · unfold Rep.Is at is
    split at is <;> try contradiction
    rename_i same
    cases same
    simp [is.2.1, is.2.2, Value.pack, valueFields]

private theorem source_all (rows : ∀ step ∈ steps, Holds ctx hash w step) {g : Option String}
    (active : (g.all fun g => w.native g = one) = Bool.true) {wires : List Operand}
    {found : List String} (ok : wires.mapM (source steps g) = some found) :
    wires.map (·.read w.native) = found.map w.native := by
  have defined : ∀ step ∈ steps, Defines ctx w step := fun step inside =>
    defines_of_holds (hash := hash) (rows step inside)
  have on : (conditionOperand g).read w.native = one := by
    cases g
    · rfl
    · simpa [conditionOperand, Operand.read] using active
  induction wires generalizing found with
  | nil => cases ok; rfl
  | cons a wires ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨n, one_, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ns, more, ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    have from_ : gated steps (conditionOperand g) (.reference n) a = Bool.true :=
      List.find?_some (p := fun name => gated steps (conditionOperand g) (.reference name) a) one_
    rw [List.map_cons, List.map_cons, ih more, gated_read defined from_ on]
    rfl

private theorem consumed_same (g : Option String) (found : List String) :
    consumed w.native (found.map (g, ·)) =
      if g.all fun g => w.native g = one then found.map w.native else [] := by
  induction found with
  | nil => simp [consumed]
  | cons n found ih =>
    unfold consumed at ih ⊢
    rw [List.map_cons, List.filterMap_cons]
    by_cases on : (g.all fun g => w.native g = one) = Bool.true
    · simp only [on, ite_true] at ih ⊢
      rw [ih]; rfl
    · simp only [on] at ih ⊢
      exact ih

private theorem declared_sound (modulus : ctx.modulus = Field.modulus)
    (rows : ∀ step ∈ steps, Holds ctx hash w step) (bound : Bound ctx w Γ env)
    {taken : Taken} {found : List (Option String × String)}
    (ok : taken.wires steps Γ = some found) :
    taken.tape ctx env = some (consumed w.native found) := by
  obtain ⟨g, guarded, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨wires, located, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ns, names_, rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨v, value, reads⟩ := wires_sound modulus rows bound located
  have condition : ∃ b, activeWhen ctx env taken.guard = some b ∧
      (g.all fun g => w.native g = one) = b := by
    cases when_ : taken.guard with
    | none => rw [when_] at guarded; cases guarded; exact ⟨Bool.true, rfl, rfl⟩
    | some c =>
      rw [when_, conditionWire] at guarded
      split at guarded <;> try contradiction
      rename_i wire at_
      obtain ⟨name, called, rfl⟩ := Option.map_eq_some_iff.mp guarded
      cases wire <;> cases called
      obtain ⟨b, tested, bits⟩ := wires_sound modulus rows bound at_
      refine ⟨b, by simp [activeWhen, tested, Except.toOption], ?_⟩
      have flag : w.native name = bit b := (List.cons.inj bits).1
      cases b <;> simp [flag, bit, zero_ne_one]
  obtain ⟨b, tested, flag⟩ := condition
  rw [consumed_same, flag, Taken.tape, tested, value]
  cases b
  · rfl
  · rw [source_all rows flag names_] at reads
    simp [Except.toOption, reads]

private theorem gathered_all {α β γ : Type} {f : α → Option (List β)} {g : α → Option (List γ)}
    (h : List β → List γ) (join : ∀ a b, h (a ++ b) = h a ++ h b) (start : h [] = [])
    {items : List α} (each : ∀ a ∈ items, ∀ b, f a = some b → g a = some (h b)) {all : List β}
    (ok : (items.mapM f).map List.flatten = some all) :
    (items.mapM g).map List.flatten = some (h all) := by
  induction items generalizing all with
  | nil => cases ok; exact congrArg some start.symm
  | cons a items ih =>
    obtain ⟨first, others⟩ := List.forall_mem_cons.mp each
    rw [List.mapM_cons] at ok
    cases one_ : f a with
    | none => rw [one_] at ok; cases ok
    | some b =>
      cases more : items.mapM f with
      | none => rw [one_, more] at ok; cases ok
      | some bs =>
        rw [one_, more] at ok
        cases ok
        obtain ⟨cs, ran, flat⟩ := Option.map_eq_some_iff.mp
          (ih others (all := bs.flatten) (by rw [more]; rfl))
        rw [List.mapM_cons, first b one_, ran]
        change some (h b ++ cs.flatten) = some (h (b ++ bs.flatten))
        rw [flat, join]

private theorem reads_sound (modulus : ctx.modulus = Field.modulus)
    (rows : ∀ step ∈ steps, Holds ctx hash w step) (bound : Bound ctx w Γ env)
    {reads : List Taken} {found : List (Option String × String)}
    (ok : (reads.mapM (Taken.wires steps Γ)).map List.flatten = some found) :
    readTape ctx env reads = some (consumed w.native found) :=
  gathered_all (consumed w.native) (fun _ _ => List.filterMap_append ..) rfl
    (fun _ _ _ one_ => declared_sound modulus rows bound one_) ok

private theorem returned_sound (modulus : ctx.modulus = Field.modulus)
    (rows : ∀ step ∈ steps, Holds ctx hash w step) (bound : Bound ctx w Γ env)
    {returns : List Returned} {found : List Operand}
    (ok : (returns.mapM fun (out : Returned) => valueWires steps Γ out.value.2).map List.flatten = some found) :
    returnTape ctx env returns = some (found.map (·.read w.native)) :=
  gathered_all
    (g := fun (out : Returned) => (out.value.2.eval ctx env).toOption.map fun v =>
      valueFields (Value.pack out.value.1 v))
    (List.map fun (a : Operand) => a.read w.native) (fun _ _ => List.map_append ..) rfl
    (fun _ _ _ one_ => by
      obtain ⟨v, value, reads⟩ := wires_sound modulus rows bound one_
      simp [value, Except.toOption, reads]) ok

private theorem asserted_sound (modulus : ctx.modulus = Field.modulus)
    (rows : ∀ step ∈ steps, Holds ctx hash w step) (bound : Bound ctx w Γ env)
    {test : Expr .bool} (ok : asserted steps Γ test = Bool.true) :
    test.eval ctx env = .ok Bool.true := by
  unfold asserted at ok
  split at ok <;> try contradiction
  rename_i a located
  obtain ⟨b, value, bits⟩ := wires_sound modulus rows bound located
  have wired : a.read w.native = bit b := by simpa [Value.pack, valueFields] using bits
  have nonzero : a.read w.native ≠ zero := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at ok
    rcases ok with rfl | inside
    · exact zero_ne_one.symm
    · exact rows _ inside
  cases b
  · exact absurd wired nonzero
  · exact value

private theorem silent_sound (rows : ∀ step ∈ steps, Holds ctx hash w step) {a : Operand}
    (ok : silent steps a = Bool.true) : a.read w.native = zero := by
  obtain ⟨step, inside, ok⟩ := List.any_eq_true.mp ok
  split at ok <;> try contradiction
  rename_i b v d
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at ok
  obtain ⟨⟨rfl, rfl⟩, asserted_⟩ := ok
  have tested : w.native d = bit (decide (b.read w.native = zero)) := rows _ inside
  have nonzero : w.native d ≠ zero := rows _ asserted_
  by_cases same : b.read w.native = zero
  · exact same
  · simp [tested, same, bit] at nonzero

private theorem lookup_filter {α : Type} (keep : String → _root_.Bool) (rows : List (String × α))
    (name : String) : (rows.filter fun row => keep row.1).lookup name =
      if keep name then rows.lookup name else none := by
  induction rows with
  | nil => cases keep name <;> rfl
  | cons row rows ih =>
    obtain ⟨key, value⟩ := row
    rw [List.filter_cons, List.lookup_cons]
    by_cases same : name = key
    · subst same
      cases kept : keep name
      · simpa [kept] using ih
      · simp
    · have other := beq_false_of_ne same
      cases kept : keep key <;> simp [List.lookup_cons, other, ih]

private theorem bound_host {call : Entrypoint} {plan : HostPlan} (bound : Bound ctx w Γ env)
    (zeros : ∀ name ∈ plan.absent, (absentWire name).read w.native = zero) :
    Bound ctx w (hostSymbols call plan Γ) (view call plan env) := by
  unfold hostSymbols view
  generalize plan.absent = absent at zeros
  induction absent with
  | nil =>
    intro name ty rep found
    rw [List.map_nil, List.nil_append, lookup_filter] at found
    split at found <;> try contradiction
    rename_i kept
    obtain ⟨v, value, is⟩ := bound name ty rep found
    exact ⟨v, by rw [List.map_nil, List.nil_append, lookup_filter, ite_eq_left kept, value], is⟩
  | cons first rest ih =>
    obtain ⟨here, others⟩ := List.forall_mem_cons.mp zeros
    intro name ty rep found
    rw [List.map_cons, List.cons_append, List.lookup_cons] at found ⊢
    cases same : name == first <;> rw [same] at found
    · exact ih others name ty rep found
    · cases found
      exact ⟨Bool.false, rfl, here⟩

variable {contract : Lean.Name} {ctor : Option Constructor} {decls : List StateDecl} {call : Entrypoint} {circuit impact : ArtifactBytes.Bytes}
  {state : LedgerState} {xs : List Node} {out : Outcome}

/-- What a host gets from the parts of a plan over its values. The declared reads are the public
transcript. Each output expression has the value of that output. The operations are the program
that the circuit publishes. The returns are the returned fields. Each test and each constraint of
the plan holds. -/
structure Follows (plan : HostPlan) (ctx : EvalContext) (host : EvalEnv)
    (groups : List (List Scalar)) (out : Outcome) : Prop where
  reads : readTape ctx host plan.reads = some out.streams.publicValues
  outputs : ∀ made ∈ plan.outputs, ∃ v, made.value.2.eval ctx host = .ok v ∧
    (Expr.ref (ty := made.value.1) made.name).eval ctx host = .ok v
  program : program ctx host plan.items = some groups
  returns : returnTape ctx host plan.returns = some out.returned
  tests : ∀ test ∈ plan.tests, test.eval ctx host = .ok Bool.true
  constraints : ∀ test ∈ plan.constraints, test.eval ctx host = .ok Bool.true

/-- The host follows this plan over the values of the source run with the arguments `env`,
without the private inputs that the plan does not need. Its program is the one that the accepted
circuit publishes, and it runs from the entering state to the next state of the source call. -/
def BuildsWith (contract : Lean.Name) (ctor : Option Constructor) (decls : List StateDecl)
    (call : Entrypoint) (circuit impact : ArtifactBytes.Bytes) (ctx : EvalContext) (hash : Hash)
    (state : LedgerState) (xs : List Node) (env : EvalEnv) (out : Outcome) : Prop :=
  ∃ steps w plan final, circuitRows circuit = .ok steps ∧
    Satisfies ctx hash steps w out.streams ∧ hostPlan call impact = .ok plan ∧
    CalledWith decls call ctx state env out ∧
    (∃ made next log, call.circuit.run ctx env = .ok made ∧
      observe ctx (conditional call) (made ++ env) (entering state) = .ok (final, next, log)) ∧
    Follows plan ctx (view call plan final) (published w steps) out ∧
    execute (published w steps) (holding [] xs state.events) =
      some ⟨[(Bool.true, .array out.state)], out.events, 0⟩ ∧
    testsSource call plan = Bool.true ∧
    describesSource contract ctor decls call plan = Bool.true

/-- `BuildsWith` for some arguments in the declared order. -/
def Builds (contract : Lean.Name) (ctor : Option Constructor) (decls : List StateDecl)
    (call : Entrypoint) (circuit impact : ArtifactBytes.Bytes) (ctx : EvalContext) (hash : Hash)
    (state : LedgerState) (xs : List Node) (out : Outcome) : Prop :=
  ∃ env, env.map Prod.fst = call.circuit.inputs.map (·.name) ∧
    BuildsWith contract ctor decls call circuit impact ctx hash state xs env out

/-- An accepted circuit has a source call, and the host follows the plan for that call. -/
theorem accepted_builds (checked : check decls call circuit = Bool.true)
    (planned : checkPlan contract ctor decls call circuit impact = Bool.true)
    (encoded : encodeState decls state = some xs)
    (native : Accepted circuit ctx hash xs state.events out) :
    Builds contract ctor decls call circuit impact ctx hash state xs out := by
  obtain ⟨checked, scene⟩ := check_in checked
  obtain ⟨steps, w, p, env, final, decoded, compiled, sat, ran, answer, behind⟩ :=
    to_behind_in checked scene encoded native
  unfold checkPlan at planned
  rw [decoded] at planned
  split at planned <;> try contradiction
  rename_i file same parsed
  cases same
  simp only [compiled, checkParsed] at planned
  split at planned <;> try contradiction
  rename_i plan read_
  have read_ : hostPlan call impact = .ok plan := by rw [hostPlan, parsed]; exact read_
  simp only [agreesPlan, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at planned
  obtain ⟨⟨describes, asks⟩, ⟨⟨⟨⟨⟨zeros, reads⟩, tests⟩, rows⟩, returns⟩, outputs⟩, constraints⟩ :=
    planned
  have bound := bound_host (call := call) behind.bound fun name inside =>
    silent_sound sat.constraints (zeros name inside)
  refine ⟨env, behind.order, steps, w, plan, final, decoded, sat, read_, behind.called,
    behind.seen, ?_, ran, asks, describes⟩
  exact {
    reads := by rw [reads_sound sat.modulus sat.constraints bound reads, sat.publicInputs]
    outputs := fun made inside =>
      computed_sound sat.modulus sat.constraints bound (outputs made inside)
    program := fits_sound sat.modulus sat.constraints bound rows
    returns := by rw [returned_sound sat.modulus sat.constraints bound returns, answer]
    tests := fun test inside => asserted_sound sat.modulus sat.constraints bound (tests test inside)
    constraints := fun test inside =>
      asserted_sound sat.modulus sat.constraints bound (constraints test inside) }

/-- A successful source call has an accepted circuit, and the host follows its plan. -/
theorem called_builds (checked : check decls call circuit = Bool.true)
    (planned : checkPlan contract ctor decls call circuit impact = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState decls state = some xs) (source : Called decls call ctx state out) :
    Builds contract ctor decls call circuit impact ctx hash state xs out :=
  accepted_builds checked planned encoded (to_accepted checked modulus law hash encoded source)

/-- A run of the source entrypoint with fixed arguments, from a state that encodes. The next
state encodes, the circuit accepts these arguments, and the host follows the plan over the values
of this run. -/
theorem run_builds (checked : check decls call circuit = Bool.true)
    (planned : checkPlan contract ctor decls call circuit impact = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState decls state = some xs) {outputs : EvalEnv} {next : LedgerState}
    (order : env.map Prod.fst = call.circuit.inputs.map (·.name))
    (ran : call.run ctx env state = .ok (outputs, next)) :
    ∃ out, encodeState decls next = some out.state ∧ Passes call env out.streams ∧
      Accepted circuit ctx hash xs state.events out ∧
      BuildsWith contract ctor decls call circuit impact ctx hash state xs env out := by
  obtain ⟨out, called, after, passes, native⟩ := run_accepted checked modulus law hash encoded ran
  obtain ⟨other, names, builds⟩ := accepted_builds checked planned encoded native
  obtain ⟨_, _, _, _, _, _, _, again, _⟩ := id builds
  cases called_same checked modulus order names called again
  exact ⟨out, after, passes, native, builds⟩

end Noctium.EffectCall
