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

/-! ### Reading an operand -/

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

def readExpr : Nat → Types → Json → Except String (Sigma Expr)
  | 0, _, _ => throw "operand is nested too deeply"
  | fuel + 1, types, raw => do
    let here := readExpr fuel types
    match ← stringField raw "tag" with
    | "bytes32Literal" =>
      exactFields raw ["tag", "values"]
      return ⟨_, .bytes32Literal (← (← arrayField raw "values").toList.mapM Json.getNat?)⟩
    | "bytesLiteral" =>
      exactFields raw ["tag", "length", "values"]
      let length ← naturalField raw "length"
      return ⟨.bytes length, .bytesLiteral length
        (← (← arrayField raw "values").toList.mapM Json.getNat?)⟩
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
      | .bind rows body => bindings (readExpr fuel) types body rows
      | .assertThen condition body =>
        return ⟨_, .assertE (← typed .bool (← here condition)) (← here body).2⟩
      | .select condition yes no =>
        let a ← here yes
        return ⟨_, .select (← typed .bool (← here condition)) a.2 (← typed a.1 (← here no))⟩
      | .poseidon2 domain left right =>
        return ⟨_, .poseidon2 (← decimal domain) (← typed .native (← here left))
          (← typed .native (← here right))⟩

/-! ### Reading an operation -/

structure Item where
  guard : Option (Expr .bool)
  op : Backend.Impact.Op

def small (raw : Json) (name : String) (limit : Nat) : Except String Nat := do
  let n ← naturalField raw name
  ensure (n < limit) "operand exceeds its width"
  return n

def readAligned (types : Types) (raw : Json) : Except String Backend.Impact.Aligned := do
  let e ← readExpr fuel types (← raw.getObjVal? "expression")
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
  | .error _ => typed _ (← readExpr fuel types amount)

def readCount (types : Types) (raw : Json) (name : String) :
    Except String (Expr (.uint (2 ^ 64 - 1))) := do
  typed _ (← readExpr fuel types (← raw.getObjVal? name))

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
      return .emitEvent kind (← typed _ (← readExpr fuel types (← raw.getObjVal? "payload")))
    | none => throw "unknown event"
  | _ => throw "unsupported operation"

def readItem (types : Types) (raw : Json) : Except String Item := do
  if (← stringField raw "op") = "guarded" then
    exactFields raw ["op", "guard", "operation"]
    return ⟨some (← typed .bool (← readExpr fuel types (← raw.getObjVal? "guard"))),
      ← readBare types (← raw.getObjVal? "operation")⟩
  return ⟨none, ← readBare types raw⟩

/-- The name and type of one value that the host takes from the transcript. -/
def readDeclared (raw : Json) : Except String (String × Ty) := do
  return (← stringField raw "name", ← typeNamed (← stringField raw "type"))

def privateInputs (call : Entrypoint) : List Input :=
  call.circuit.inputs.filter (·.visibility = .«private»)

/-- Read the operations of a plan for this call. A plan may also name the circuit's outputs and
its private inputs. A plan with calls to other contracts, hosted inputs or an earlier state is refused. -/
def readPlan (call : Entrypoint) (raw : Json) : Except String (List Item) := do
  ensure (PlanFields.listed raw) "unlisted plan field"
  for name in ["continuations", "callInputs", "priorState", "opaqueBytesCodec"] do
    ensure (raw.getObjVal? name).toOption.isNone "unsupported plan field"
  ensure ((← stringField raw "entrypoint") = call.name) "plan of another entrypoint"
  let reads ← (← arrayField raw "reads").toList.mapM readDeclared
  let types := reads ++ call.circuit.outputs.map (fun out => (out.name, out.ty)) ++
    (privateInputs call).map fun input => (input.name, input.ty)
  (← arrayField raw "operations").toList.mapM (readItem types)

def planItems (call : Entrypoint) (bytes : ArtifactBytes.Bytes) : Except String (List Item) :=
  (ArtifactBytes.parseWithLimit (1024 * 1024) bytes).bind (readPlan call)

/-! ### The program of a plan -/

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

/-! ### The check -/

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

/-- One limb of a located value is one of its two wires. -/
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

/-! ### The plan of a checked call -/

/-- The names in the operands and conditions of a plan. -/
def names (items : List Item) : List String := items.flatMap fun item =>
  (item.guard.map Backend.Impact.expressionNames).getD [] ++
    item.op.fieldGroups.flatten.flatMap Backend.Impact.expressionNames

/-- The private inputs that the host needs for this plan. -/
def opened (call : Entrypoint) (items : List Item) : List String :=
  ((privateInputs call).map (·.name)).filter (names items).contains

/-- Every name except the private inputs that the plan does not need. -/
def visible (call : Entrypoint) (items : List Item) (name : String) : _root_.Bool :=
  (opened call items).contains name || !((privateInputs call).map (·.name)).contains name

def view (call : Entrypoint) (items : List Item) (env : EvalEnv) : EvalEnv :=
  env.filter fun row => visible call items row.1

/-- The plan file has one operation for each Impact row of the circuit, in order, with the same
condition and operands. -/
def checkPlan (decls : List StateDecl) (call : Entrypoint)
    (circuit impact : ArtifactBytes.Bytes) : _root_.Bool :=
  match circuitRows circuit, planItems call impact with
  | .ok steps, .ok items => match compileParts steps decls call with
    | some p => fits steps (p.final.filter fun row => visible call items row.1) items
      (steps.filterMap impactRow)
    | none => Bool.false
  | _, _ => Bool.false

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

theorem bound_view {call : Entrypoint} (items : List Item) (bound : Bound ctx w Γ env) :
    Bound ctx w (Γ.filter fun row => visible call items row.1) (view call items env) := by
  intro name ty rep found
  rw [lookup_filter] at found
  split at found <;> try contradiction
  rename_i kept
  obtain ⟨v, value, is⟩ := bound name ty rep found
  exact ⟨v, by rw [view, lookup_filter, ite_eq_left kept, value], is⟩

variable {decls : List StateDecl} {call : Entrypoint} {circuit impact : ArtifactBytes.Bytes}
  {state : LedgerState} {xs : List Node} {out : Outcome}

/-- The host reads this plan, evaluates it over the values of the source run without the private
inputs that the plan does not need, and gets the program that the accepted circuit publishes. The program runs from the
entering state to the next state of the source call. -/
def Builds (decls : List StateDecl) (call : Entrypoint) (circuit impact : ArtifactBytes.Bytes)
    (ctx : EvalContext) (hash : Hash) (state : LedgerState) (xs : List Node) (out : Outcome) :
    Prop :=
  ∃ steps w items env final, circuitRows circuit = .ok steps ∧
    Satisfies ctx hash steps w out.streams ∧ planItems call impact = .ok items ∧
    CalledWith decls call ctx state env out ∧
    (∃ made next log, call.circuit.run ctx env = .ok made ∧
      observe ctx (conditional call) (made ++ env) (entering state) = .ok (final, next, log)) ∧
    program ctx (view call items final) items = some (published w steps) ∧
    execute (published w steps) (holding [] xs state.events) =
      some ⟨[(Bool.true, .array out.state)], out.events, 0⟩

/-- An accepted circuit has a source call, and the plan builds the program that both run. -/
theorem accepted_builds (checked : check decls call circuit = Bool.true)
    (planned : checkPlan decls call circuit impact = Bool.true)
    (encoded : encodeState decls state = some xs)
    (native : Accepted circuit ctx hash xs state.events out) :
    Builds decls call circuit impact ctx hash state xs out := by
  obtain ⟨checked, scene⟩ := check_in checked
  obtain ⟨steps, w, p, env, final, decoded, compiled, sat, ran, behind⟩ :=
    to_behind_in checked scene encoded native
  unfold checkPlan at planned
  rw [decoded] at planned
  split at planned <;> try contradiction
  rename_i items same read_
  cases same
  rw [compiled] at planned
  exact ⟨steps, w, items, env, final, decoded, sat, read_, behind.called, behind.seen,
    fits_sound sat.modulus sat.constraints (bound_view items behind.bound) planned, ran⟩

/-- A successful source call has an accepted circuit, and the plan builds its program. -/
theorem called_builds (checked : check decls call circuit = Bool.true)
    (planned : checkPlan decls call circuit impact = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState decls state = some xs) (source : Called decls call ctx state out) :
    Builds decls call circuit impact ctx hash state xs out :=
  accepted_builds checked planned encoded (to_accepted checked modulus law hash encoded source)

end Noctium.EffectCall
