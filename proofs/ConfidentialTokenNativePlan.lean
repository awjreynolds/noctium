import proofs.ConfidentialTokenNativeInputs
import proofs.ConfidentialTokenBurnFromImpactBytes

/-! Impact plans of the token operations that remove or conditionally read a
ledger record. The decoder reuses the mint operand grammar. It adds map removal
and the comparison of two addresses by their field limbs. -/
namespace OpenZeppelinPort.ConfidentialTokenNative

open Noctium Verification NativeRelation NativeRelationJson
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintImpactPlan (Term Operation decodeOperation decodeGuard)
open ConfidentialTokenMintImpactExecution (evaluate instantiate valid)
open ConfidentialTokenMintNativeMeaning (Witness ValidPoint ValidDigest littleEndian)
open ConfidentialTokenMintCreditCompleteness (high low)
open Lean (Json toJson)

inductive Op where
  | base (op : Operation)
  | drop (slot : Nat) (keys : List Term)
  deriving Repr, DecidableEq

structure Item where
  guard : Option Term
  op : Op
  deriving Repr, DecidableEq

/-- A condition that the host checks before it builds the transcript. -/
inductive Test where
  | term (t : Term)
  | distinct (a b : Term)
  deriving Repr, DecidableEq

/-- A removal has the operands of an indexed path, so the path decoder reads them. -/
def decodeItem (raw : Json) : Except String Item := do
  if (← stringField raw "op") == "mapRemove" then
    exactFields raw ["op", "slot", "keys"]
    let path := (raw.setObjVal! "op" (.str "indexPath")).setObjVal! "pushPath" (.bool Bool.true)
    let ⟨none, .indexPath slot _ keys⟩ ← decodeOperation path | throw "invalid map removal"
    return ⟨none, .drop slot keys⟩
  let ⟨guard, op⟩ ← decodeOperation raw
  return ⟨guard, .base op⟩

/-- The emitted comparison of two addresses, one packed limb at a time. -/
private def distinctJson (a b : Json) : Json :=
  let no := Json.mkObj [("tag", .str "bool"), ("value", .bool Bool.false)]
  let limb (i : Nat) (value : Json) :=
    Json.mkObj [("tag", .str "bytesField"), ("index", toJson i), ("value", value)]
  let same (i : Nat) :=
    Json.mkObj [("tag", .str "eq"), ("left", limb i a), ("right", limb i b)]
  Json.mkObj [("tag", .str "eq"), ("right", no),
    ("left", .mkObj [("tag", .str "select"), ("condition", same 0), ("yes", same 1), ("no", no)])]

def decodeTest (raw : Json) : Except String Test := do
  if let .ok t := decodeGuard raw then return .term t
  let limbs ← (← raw.getObjVal? "left").getObjVal? "condition"
  let a ← (← limbs.getObjVal? "left").getObjVal? "value"
  let b ← (← limbs.getObjVal? "right").getObjVal? "value"
  ensure (raw == distinctJson a b) "unsupported host condition"
  return .distinct (← decodeGuard a) (← decodeGuard b)

/-- A declared read, with the condition under which the transcript carries it. -/
structure Declared where
  guard : Option Term
  value : ConfidentialTokenMintImpactPlan.Read
  deriving Repr, DecidableEq

private def decodeRead (raw : Json) : Except String Declared := do
  let fields ← raw.getObj?
  let guard ← (fields.get? "guard").mapM decodeGuard
  return ⟨guard, ← ConfidentialTokenBurnFrom.ImpactBytes.declaration
    (.obj (fields.erase "guard"))⟩

structure Plan where
  reads : List Declared
  tests : List Test
  items : List Item
  deriving Repr, DecidableEq

/-- The emitted form of a returned expression. A disclosure has no form of its own. -/
def returnedJson : {ty : Ty} → Expr ty → Option Json
  | _, .ref name => some (.mkObj [("tag", .str "reference"), ("name", .str name)])
  | _, .disclose _ value => returnedJson value
  | _, .native n => some (.mkObj [("tag", .str "constant"), ("value", .str (toString n))])
  | _, .select condition yes no => do
    return .mkObj [("tag", .str "select"), ("condition", ← returnedJson condition),
      ("yes", ← returnedJson yes), ("no", ← returnedJson no)]
  | _, .jubjubFromCoordinates x y => do
    return .mkObj [("tag", .str "jubjubFromCoordinates"), ("x", ← returnedJson x),
      ("y", ← returnedJson y)]
  | _, .persistentHash32 value => do
    return .mkObj [("tag", .str "persistentHash32"), ("value", ← returnedJson value)]
  | _, _ => none

def returnedType : Ty → Option String
  | .native => some "Native"
  | .bool => some "Bool"
  | .uint maximum => some s!"UIntRange<{maximum + 1}>"
  | .bytes 32 => some "Bytes<32>"
  | .jubjubPoint => some "JubjubPoint"
  | _ => none

/-- The declarations that the plan must make for the source returns. -/
def declaredReturns (returns : List Output) : Option (List Json) :=
  returns.mapM fun out => do
    return .mkObj [("name", .str out.name), ("type", .str (← returnedType out.ty)),
      ("visibility", .str "public"), ("expression", ← returnedJson out.value)]

/-- Check the plan's identity and its declared returns, then decode every operand. A plan
without returns omits the field. Schema 2 differs only in the shared bindings that the
plan's copy of the circuit may have. -/
def decodePlan (call : Entrypoint) (raw : Json) : Except String Plan := do
  exactFields raw (["schemaVersion", "target", "targetProfile", "contractName", "entrypoint",
    "nativeCircuitFile", "reads", "guards", "operations", "stateLayout", "state", "constructor",
    "circuit"] ++
    if call.returns.isEmpty then [] else ["returns"])
  let profile ← (← raw.getObjValAs? TargetProfile "targetProfile").validate
  let shared := ((← raw.getObjVal? "circuit").getObjVal? "sharedBindings").isOk
  ensure (profile.name == "midnight-ledger-10-zkir-4.0.0-rc.2" &&
    (← stringField raw "target") == profile.name &&
    (← raw.getObjVal? "targetProfile") == toJson profile &&
    NativeRelationJson.currentLayout raw &&
    (← naturalField raw "schemaVersion") == (if shared then 2 else 1) &&
    (← stringField raw "contractName") == "OpenZeppelinPort.ConfidentialToken" &&
    (← stringField raw "entrypoint") == call.name &&
    (← stringField raw "nativeCircuitFile") ==
      s!"OpenZeppelinPort.ConfidentialToken.{call.name}.zkir")
    "incorrect plan identity"
  let some returns := declaredReturns call.returns | throw "unsupported source return"
  unless call.returns.isEmpty do
    ensure ((← arrayField raw "returns") == returns.toArray) "incorrect returns"
  return ⟨← (← arrayField raw "reads").toList.mapM decodeRead,
    ← (← arrayField raw "guards").toList.mapM decodeTest,
    ← (← arrayField raw "operations").toList.mapM decodeItem⟩

/-- The emitted plans exceed the default 64 KiB limit. The largest, for `transferFrom`, has
143 KiB. The limit bounds the parser and does not change what it returns. -/
def planBytes (call : Entrypoint) (bytes : ArtifactBytes.Bytes) : Except String Plan :=
  (ArtifactBytes.parseWithLimit (160 * 1024) bytes).bind (decodePlan call)

/-! ### Execution

The machine steps are those of the mint model. `Rem` pops the key and the map. The
new map keeps the strength of the old one, as in onchain-vm/src/vm.rs at a2b3012. -/

def removeKey : Stack → Option Stack
  | ⟨_, .cell (.bytes32 key)⟩ :: ⟨s, .map entries⟩ :: rest =>
    some (⟨s, .map (entries.filter fun pair => pair.1 != key)⟩ :: rest)
  | _ => none

/-- Index the parent map, remove the last key and rebuild each parent. -/
def removeOp (m : Machine) (slot : Nat) (keys : List (List Nat)) : Option Machine := do
  let last ← keys.getLast?
  let path := slotCell slot :: keys.dropLast.map Cell.bytes32
  let stack ← index Bool.true path m.stack
  let removed ← removeKey (⟨Bool.false, .cell (.bytes32 last)⟩ :: stack)
  return { m with stack := ← insertPath keys.length removed }

def runOp (ctx : EvalContext) (env : EvalEnv) (m : Machine) : Op → Option Machine
  | .base op => do applyOp m (← instantiate ctx env op)
  | .drop slot keys => do
    removeOp m slot (← keys.mapM (ConfidentialTokenMintImpactExecution.key ctx env))

/-- An item with an inactive guard has no effect, and its operands are not evaluated. -/
def runItem (ctx : EvalContext) (env : EvalEnv) (m : Machine) (item : Item) : Option Machine :=
  match item.guard with
  | none => runOp ctx env m item.op
  | some g => match evaluate ctx env g with
    | some (.bool active) => if active then runOp ctx env m item.op else some m
    | _ => none

def runItems (ctx : EvalContext) (env : EvalEnv) (items : List Item) (m : Machine) :
    Option Machine := items.foldlM (runItem ctx env) m

def Test.passes (ctx : EvalContext) (env : EvalEnv) : Test → _root_.Bool
  | .term t => decide (evaluate ctx env t = some (.bool Bool.true))
  | .distinct a b => match evaluate ctx env a, evaluate ctx env b with
    | some (.bytes 32 x), some (.bytes 32 y) =>
      decide ¬(high x = high y ∧ low x = low y)
    | _, _ => Bool.false

/-! ### Host terms of source expressions -/

/-- The types that a host term can refer to. -/
def hosted : Ty → _root_.Bool
  | .native | .bool | .uint _ | .bytes 32 | .jubjubPoint => Bool.true
  | _ => Bool.false

/-- The host term of a source expression over the given names. -/
def termOf (scope : List String) : {ty : Ty} → Expr ty → Option Term
  | ty, .ref name => if name ∈ scope ∧ hosted ty then some (.ref name) else none
  | _, .disclose _ value => termOf scope value
  | _, .bool b => some (.bool b)
  | _, .native n => if n < Field.modulus then some (.field n) else none
  | _, .uint maximum n =>
    if maximum ≤ ScalarPolicy.maxUint ∧ n ≤ maximum then some (.uint maximum n) else none
  | _, .bytes32Literal bs =>
    if bs.length == 32 && bs.all (· < 256) then some (.bytes32 bs) else none
  | _, .jubjubCoordinate point index =>
    if index < 2 then (termOf scope point).map (.coordinate index) else none
  | _, .cast (source := .uint _) .native value => (termOf scope value).map (.cast .native)
  | _, .letE name value body =>
    (termOf scope value).bind fun v => (termOf (name :: scope) body).map (.bind name v)
  | _, .eq (ty := ty) a b => match ty with
    | .native | .bool | .uint _ =>
      (termOf scope a).bind fun x => (termOf scope b).map (.eq x)
    | _ => none
  | ty, .select c a b => match ty with
    | .native | .bool | .uint _ | .bytes 32 =>
      (termOf scope c).bind fun x => (termOf scope a).bind fun y =>
        (termOf scope b).map (.select x y)
    | _ => none
  | _, .usub (m := maximum) a b =>
    (termOf scope a).bind fun x => (termOf scope b).map (.usub maximum x)
  | _, _ => none

def testOf (scope : List String) : Expr .bool → Option Test
  | .eq (ty := .bool) (.select (.eq (ty := .native) (.bytesField (length := 32) a 0)
        (.bytesField (length := 32) b 0))
      (.eq (ty := .native) (.bytesField (length := 32) a' 1) (.bytesField (length := 32) b' 1))
      (.bool Bool.false)) (.bool Bool.false) => do
    let x ← termOf scope a
    let y ← termOf scope b
    guard (termOf scope a' = some x ∧ termOf scope b' = some y)
    return .distinct x y
  | e => (termOf scope e).map .term

variable {ctx : EvalContext} {env host : EvalEnv}

private theorem peel {α β : Type} {x : Except String α} {g : α → Except String β} {b : β}
    (h : (x >>= g) = .ok b) : ∃ a, x = .ok a ∧ g a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- The host evaluates a term to a well-formed value. -/
def Yields (ctx : EvalContext) (host : EvalEnv) (t : Term) (v : Value) : Prop :=
  evaluate ctx host t = some v ∧ valid ctx v = Bool.true

private theorem canonical_valid {ty : Ty} {v : ty.Denote}
    (ok : (mint_semantics_helper% canonical) ctx ty v = Bool.true)
    (shape : hosted ty = Bool.true) : valid ctx (Value.pack ty v) = Bool.true := by
  rw [canonical_eq] at ok
  unfold hosted at shape
  split at shape <;> try contradiction
  case h_4 =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at ok
    simp only [Value.pack, valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq]
    exact ⟨ok.1, fun b m => Nat.lt_succ_of_le (ok.2 b m)⟩
  all_goals simp_all [Value.pack, valid, ImpactScalarPrimitives.canonical]

private theorem scalar_valid {v : Value} (ok : valid ctx v = Bool.true)
    (scalar : ImpactScalarPrimitives.scalarType? v ≠ none) :
    ImpactScalarPrimitives.canonical ctx.modulus v = Bool.true := by
  cases v <;> simp_all [valid, ImpactScalarPrimitives.scalarType?]

private theorem uint_self (m : Nat) : (Ty.uint m == Ty.uint m) = Bool.true := by
  change (m == m) = Bool.true
  exact beq_self_eq_true m

private theorem equal_yields {a b : Term} {x y : Value} {same : _root_.Bool}
    (left : Yields ctx host a x) (right : Yields ctx host b y)
    (eq : ImpactScalarPrimitives.scalarType? x = ImpactScalarPrimitives.scalarType? y)
    (scalar : ImpactScalarPrimitives.scalarType? x ≠ none)
    (result : same = (ImpactScalarPrimitives.scalarNumber? x ==
      ImpactScalarPrimitives.scalarNumber? y)) :
    Yields ctx host (.eq a b) (.bool same) := by
  refine ⟨?_, rfl⟩
  rw [evaluate, left.1, right.1]
  have cx := scalar_valid left.2 scalar
  have cy := scalar_valid right.2 (eq ▸ scalar)
  subst result
  cases x <;> cases y <;>
    simp_all [ImpactScalarPrimitives.equal, ImpactScalarPrimitives.scalarType?,
      ImpactScalarPrimitives.scalarNumber?, guard, uint_self]
  · rfl
  · rename_i p q
    cases p <;> cases q <;> rfl

private theorem select_yields {c a b : Term} {x y : Value} {pick : _root_.Bool}
    (condition : Yields ctx host c (.bool pick))
    (yes : Yields ctx host a x) (no : Yields ctx host b y)
    (kind : (ImpactScalarPrimitives.scalarType? x = ImpactScalarPrimitives.scalarType? y ∧
      ImpactScalarPrimitives.scalarType? x ≠ none) ∨
      ∃ xs ys, x = .bytes 32 xs ∧ y = .bytes 32 ys) :
    Yields ctx host (.select c a b) (if pick then x else y) := by
  refine ⟨?_, by cases pick <;> first | exact yes.2 | exact no.2⟩
  rw [evaluate, condition.1, yes.1, no.1]
  rcases kind with ⟨eq, scalar⟩ | ⟨xs, ys, rfl, rfl⟩
  · have cx := scalar_valid yes.2 scalar
    have cy := scalar_valid no.2 (eq ▸ scalar)
    cases x <;> cases y <;>
      simp_all [ImpactScalarPrimitives.select, ImpactScalarPrimitives.scalarType?, guard,
        ImpactScalarPrimitives.canonical, uint_self] <;> cases pick <;> rfl
  · rfl

private theorem difference_yields {a b : Term} {m n p q r : Nat}
    (modulus : ctx.modulus = Field.modulus)
    (left : Yields ctx host a (.uint m p)) (right : Yields ctx host b (.uint n q))
    (ok : (if p < q then Except.error "unsigned subtraction underflow" else
      ((mint_semantics_helper% scalarCast) ctx (.uint m) (p - q) : Except String Nat)) = .ok r) :
    Yields ctx host (.usub m a b) (.uint m r) := by
  have cp : ImpactScalarPrimitives.canonical ctx.modulus (.uint m p) = Bool.true := left.2
  have cq : ImpactScalarPrimitives.canonical ctx.modulus (.uint n q) = Bool.true := right.2
  split at ok
  · cases ok
  rename_i ordered
  have eq : p - q = r := by
    revert ok
    mint_unfold_semantics scalarCast
    dsimp only
    split <;> intro ok <;> cases ok
    rfl
  subst eq
  simp only [ImpactScalarPrimitives.canonical, Bool.and_eq_true, decide_eq_true_eq] at cp cq
  have top : p - q ≤ m := Nat.le_trans (Nat.sub_le p q) cp.1.2
  have small : p - q < ctx.modulus := Nat.lt_of_le_of_lt (Nat.sub_le p q) cp.2
  refine ⟨?_, by simp [valid, ImpactScalarPrimitives.canonical, cp.1.1, top, small]⟩
  have positive : 0 < ctx.modulus := by rw [modulus]; decide
  rw [evaluate, left.1, right.1]
  simp [ImpactScalarPrimitives.unsignedBinary, ImpactScalarPrimitives.canonical, cp, cq, guard,
    positive, ordered, small, show p ≤ m + q by omega]

/-- A host term evaluates to the value of its source expression. -/
theorem term_sound (modulus : ctx.modulus = Field.modulus) (scope : List String) {ty : Ty}
    (e : Expr ty) {t : Term} (found : termOf scope e = some t) {v : ty.Denote}
    (same : ∀ n ∈ scope, host.lookup n = env.lookup n) (ok : e.eval ctx env = .ok v) :
    Yields ctx host t (Value.pack ty v) := by
  fun_induction termOf scope e generalizing t env host with
  | case1 scope ty name h =>
    cases found
    rw [Expr.eval] at ok
    have look := same name h.1
    cases raw : env.lookup name with
    | none => rw [raw] at ok; cases ok
    | some value =>
      rw [raw] at ok look
      dsimp only at ok
      cases cast : value.as ty with
      | none => rw [cast] at ok; cases ok
      | some x =>
        rw [cast] at ok
        cases good : (mint_semantics_helper% canonical) ctx ty x with
        | «false» => dsimp only at ok; rw [good] at ok; cases ok
        | «true» =>
          simp only [good, pure, Except.pure] at ok
          cases ok
          have packed : value = Value.pack ty v := by
            cases ty <;> cases value <;> simp_all [Value.as, Value.pack, hosted]
            exact ⟨congrArg Prod.fst cast, congrArg Prod.snd cast⟩
          have fine := canonical_valid good h.2
          refine ⟨?_, fine⟩
          rw [evaluate, look, packed]
          simp [ConfidentialTokenMintImpactExecution.validated, fine]
  | case3 scope ty span value ih => exact ih found same (by rwa [Expr.eval] at ok)
  | case4 scope b => cases found; rw [Expr.eval] at ok; cases ok; exact ⟨rfl, rfl⟩
  | case5 scope n h =>
    cases found
    rw [Expr.eval] at ok
    have : v = n := by simp [modulus, h, pure, Except.pure] at ok; exact ok.symm
    subst this
    refine ⟨?_, by simp [Value.pack, valid, ImpactScalarPrimitives.canonical, modulus, h]⟩
    simp [evaluate, ImpactScalarPrimitives.nativeLiteral, modulus, h, Value.pack]
  | case7 scope maximum n h =>
    cases found
    have fits : n < Field.modulus := Nat.lt_of_le_of_lt (Nat.le_trans h.2 h.1)
      ScalarPolicy.maxUint_lt_native
    rw [Expr.eval] at ok
    have : v = n := by
      split at ok <;> first | contradiction | (cases ok; rfl)
    subst this
    refine ⟨?_, by simp [Value.pack, valid, ImpactScalarPrimitives.canonical, modulus, h, fits]⟩
    simp [evaluate, ImpactScalarPrimitives.uintLiteral, modulus, h, fits, Value.pack]
  | case9 scope bs h =>
    cases found
    rw [Expr.eval] at ok
    have : v = bs := by
      split at ok <;> first | contradiction | (cases ok; rfl)
    subst this
    refine ⟨?_, h⟩
    simp only [evaluate, ConfidentialTokenMintImpactExecution.validated]
    exact ite_eq_left h
  | case11 scope point index h ih =>
    obtain ⟨p, one, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [Expr.eval] at ok
    obtain ⟨⟨x, y⟩, value, ok⟩ := peel ok
    obtain ⟨at_, fine⟩ := ih one same value
    simp only [Value.pack, valid, Bool.and_eq_true, decide_eq_true_eq] at fine
    have cases_ : index = 0 ∨ index = 1 := by omega
    rcases cases_ with rfl | rfl <;> cases ok
    · exact ⟨by simp only [evaluate, at_, Value.pack]; rfl,
        by simp [Value.pack, valid, ImpactScalarPrimitives.canonical, fine]⟩
    · exact ⟨by simp only [evaluate, at_, Value.pack]; rfl,
        by simp [Value.pack, valid, ImpactScalarPrimitives.canonical, fine]⟩
  | case13 scope maximum value ih =>
    obtain ⟨p, one, rfl⟩ := Option.map_eq_some_iff.mp found
    have shape : (Expr.cast .native value).eval ctx env = (value.eval ctx env >>= fun n =>
        if n < ctx.modulus then Except.ok n else .error "noncanonical scalar conversion") := by
      rw [Expr.eval]; rfl
    rw [shape] at ok
    obtain ⟨x, value, ok⟩ := peel ok
    split at ok <;> cases ok
    rename_i small
    obtain ⟨at_, fine⟩ := ih one same value
    have good : ImpactScalarPrimitives.canonical ctx.modulus (.uint maximum v) = Bool.true := fine
    refine ⟨?_, by simp [Value.pack, valid, ImpactScalarPrimitives.canonical, small]⟩
    simp only [evaluate, at_, Value.pack, Option.bind_eq_bind, Option.bind_some]
    simp [ImpactScalarPrimitives.cast, good, guard, ImpactScalarPrimitives.scalarNumber?,
      ImpactScalarPrimitives.nativeLiteral, small]
  | case14 scope ty source name value body ih2 ih1 =>
    obtain ⟨x, one, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨y, two, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [Expr.eval] at ok
    obtain ⟨u, value, ok⟩ := peel ok
    have first := ih2 one same value
    have second := ih1 (env := (name, Value.pack source u) :: env)
      (host := (name, Value.pack source u) :: host) two (fun n mem => by
        rw [List.lookup_cons, List.lookup_cons]
        cases h : n == name
        · exact same n ((List.mem_cons.mp mem).resolve_left (by simpa using h))
        · rfl) ok
    refine ⟨?_, second.2⟩
    rw [evaluate, first.1]
    exact second.1
  | case15 scope a b ih2 ih1 | case16 scope a b ih2 ih1 | case17 scope _ a b ih2 ih1 =>
    obtain ⟨x, one, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨y, two, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [Expr.eval] at ok
    obtain ⟨p, left, ok⟩ := peel ok
    obtain ⟨q, right, ok⟩ := peel ok
    cases ok
    refine equal_yields (ih2 one same left) (ih1 two same right) rfl (by simp [Value.pack,
      ImpactScalarPrimitives.scalarType?]) ?_
    first
      | rfl
      | (cases p <;> cases q <;> rfl)
  | case19 scope c a b ih3 ih2 ih1 | case20 scope c a b ih3 ih2 ih1
  | case21 scope _ c a b ih3 ih2 ih1 | case22 scope c a b ih3 ih2 ih1 =>
    obtain ⟨z, zeroth, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨x, one, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨y, two, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [Expr.eval] at ok
    obtain ⟨r, pick, ok⟩ := peel ok
    obtain ⟨p, left, ok⟩ := peel ok
    obtain ⟨q, right, ok⟩ := peel ok
    cases ok
    have result := select_yields (ih3 zeroth same pick) (ih2 one same left) (ih1 two same right)
      (by first
        | exact .inr ⟨p, q, rfl, rfl⟩
        | exact .inl ⟨rfl, by simp [Value.pack, ImpactScalarPrimitives.scalarType?]⟩)
    cases r <;> exact result
  | case24 scope maximum _ a b ih2 ih1 =>
    obtain ⟨x, one, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨y, two, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [Expr.eval] at ok
    obtain ⟨p, left, ok⟩ := peel ok
    obtain ⟨q, right, ok⟩ := peel ok
    exact difference_yields modulus (ih2 one same left) (ih1 two same right) ok
  | _ => contradiction

/-- The host term of an address keeps the address. -/
private theorem address_yields {a : Term} {x : List Nat}
    (at_ : Yields ctx host a (Value.pack (.bytes 32) x)) :
    evaluate ctx host a = some (.bytes 32 x) ∧ ValidDigest x := by
  refine ⟨at_.1, ?_⟩
  have := at_.2
  simp only [Value.pack, valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at this
  exact this

private theorem limb {a : Expr (.bytes 32)} {index : Nat} {x : Nat}
    (ok : (Expr.bytesField a index).eval ctx env = .ok x) :
    ∃ v, a.eval ctx env = .ok v ∧ (mint_semantics_helper% bytesFieldChunk) 32 index v = x := by
  rw [Expr.eval] at ok
  obtain ⟨v, value, ok⟩ := peel ok
  dsimp only at ok
  split at ok <;> cases ok
  exact ⟨v, value, rfl⟩

/-- A condition that the source accepts passes on the host. -/
theorem test_sound (modulus : ctx.modulus = Field.modulus) (scope : List String)
    (e : Expr .bool) {t : Test} (found : testOf scope e = some t)
    (same : ∀ n ∈ scope, host.lookup n = env.lookup n)
    (ok : e.eval ctx env = .ok Bool.true) : t.passes ctx host = Bool.true := by
  unfold testOf at found
  split at found
  · rename_i a b a' b'
    obtain ⟨x, one, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨y, two, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, again, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    have again : termOf scope a' = some x ∧ termOf scope b' = some y := by
      simpa [guard] using again
    rw [Expr.eval] at ok
    obtain ⟨r, chosen, ok⟩ := peel ok
    obtain ⟨no, literal, ok⟩ := peel ok
    rw [Expr.eval] at chosen
    rw [Expr.eval] at literal
    cases literal
    obtain ⟨r1, first, chosen⟩ := peel chosen
    rw [Expr.eval] at first
    obtain ⟨p, p_, first⟩ := peel first
    obtain ⟨q, q_, first⟩ := peel first
    obtain ⟨r2, second, chosen⟩ := peel chosen
    obtain ⟨no, literal, chosen⟩ := peel chosen
    rw [Expr.eval] at second
    rw [Expr.eval] at literal
    cases literal
    obtain ⟨p', p'_, second⟩ := peel second
    obtain ⟨q', q'_, second⟩ := peel second
    cases first; cases second; cases chosen
    obtain ⟨u, u_, rfl⟩ := limb p_
    obtain ⟨v, v_, rfl⟩ := limb q_
    obtain ⟨u', u'_, rfl⟩ := limb p'_
    obtain ⟨v', v'_, rfl⟩ := limb q'_
    have hu := address_yields (term_sound modulus scope a one same u_)
    have hv := address_yields (term_sound modulus scope b two same v_)
    have hu' := address_yields (term_sound modulus scope a' again.1 same u'_)
    have hv' := address_yields (term_sound modulus scope b' again.2 same v'_)
    have eu : u = u' := by simpa using hu.1.symm.trans hu'.1
    have ev : v = v' := by simpa using hv.1.symm.trans hv'.1
    subst eu ev
    rw [(ConfidentialTokenMintInputCompleteness.chunks hu.2).1,
      (ConfidentialTokenMintInputCompleteness.chunks hv.2).1,
      (ConfidentialTokenMintInputCompleteness.chunks hu.2).2,
      (ConfidentialTokenMintInputCompleteness.chunks hv.2).2] at ok
    simp only [Test.passes, hu.1, hv.1]
    refine decide_eq_true fun ⟨top, rest⟩ => ?_
    unfold high at top
    unfold low at rest
    rw [top, rest, sameValue_native_eq, sameValue_native_eq] at ok
    simp only [beq_self_eq_true, ite_true] at ok
    cases ok
  · obtain ⟨t, one, rfl⟩ := Option.map_eq_some_iff.mp found
    exact decide_eq_true (term_sound modulus scope e one same ok).1

/-! ### Guarded keys

A guarded operation selects a zero address when its guard is off. The machine never
sees that value, because it skips the whole operation. `Item.plain` removes the
selection, so a guarded plan is compared with the operands of the source effect. -/

/-- The free names of a term. -/
def refs : Term → List String
  | .ref n => [n]
  | .field _ | .bool _ | .uint .. | .bytes32 _ => []
  | .coordinate _ t | .cast _ t => refs t
  | .uadd _ a b | .usub _ a b | .eq a b => refs a ++ refs b
  | .bind n a b => refs a ++ (refs b).filter (· != n)
  | .select a b c => refs a ++ refs b ++ refs c

private theorem evaluate_congr {t : Term} {env host : EvalEnv}
    (same : ∀ n ∈ refs t, env.lookup n = host.lookup n) :
    evaluate ctx env t = evaluate ctx host t := by
  induction t generalizing env host with
  | ref n => rw [evaluate, evaluate, same n (by simp [refs])]
  | field | bool | uint | bytes32 => rfl
  | coordinate _ _ ih | cast _ _ ih => rw [evaluate, evaluate, ih same]
  | uadd _ a b iha ihb | usub _ a b iha ihb | eq a b iha ihb =>
    have a := iha fun n m => same n (List.mem_append_left _ m)
    have b := ihb fun n m => same n (List.mem_append_right _ m)
    rw [evaluate, evaluate, a, b]
  | bind name a b iha ihb =>
    have a := iha fun n m => same n (List.mem_append_left _ m)
    rw [evaluate, evaluate, a]
    congr 1
    funext v
    refine ihb fun n m => ?_
    rw [List.lookup_cons, List.lookup_cons]
    cases other : n == name
    · exact same n (List.mem_append_right _ (List.mem_filter.mpr ⟨m, by simp [bne, other]⟩))
    · rfl
  | select a b c iha ihb ihc =>
    have a := iha fun n m => same n (List.mem_append_left _ (List.mem_append_left _ m))
    have b := ihb fun n m => same n (List.mem_append_left _ (List.mem_append_right _ m))
    have c := ihc fun n m => same n (List.mem_append_right _ m)
    rw [evaluate, evaluate, a, b, c]

def unselected (g : Term) : Term → Term
  | .bind n v (.select (.ref m) k (.bytes32 zs)) =>
    if v = g ∧ n = m ∧ n ∉ refs k ∧ zs = List.replicate 32 0 then k
    else .bind n v (.select (.ref m) k (.bytes32 zs))
  | t => t

private def octets : Option Value → Option (List Nat)
  | some (.bytes 32 bs) => some bs
  | _ => none

private theorem octets_other {v : Value} (other : ∀ bs, v ≠ .bytes 32 bs) :
    octets (some v) = none := by
  unfold octets
  split
  · rename_i same; cases same; exact absurd rfl (other _)
  · rfl

private theorem unselected_octets {g : Term} (active : evaluate ctx host g = some (.bool Bool.true))
    (t : Term) : octets (evaluate ctx host (unselected g t)) = octets (evaluate ctx host t) := by
  unfold unselected
  split <;> try rfl
  split <;> try rfl
  rename_i n v m k zs h
  obtain ⟨rfl, rfl, fresh, rfl⟩ := h
  have inner : evaluate ctx ((n, .bool Bool.true) :: host) k = evaluate ctx host k :=
    evaluate_congr fun x mem => by
      rw [List.lookup_cons]
      have : (x == n) = Bool.false := by
        simp only [beq_eq_false_iff_ne]; rintro rfl; exact fresh mem
      rw [this]
  have flag : evaluate ctx ((n, .bool Bool.true) :: host) (.ref n) = some (.bool Bool.true) := by
    simp [evaluate, ConfidentialTokenMintImpactExecution.validated, valid,
      ImpactScalarPrimitives.canonical]
  have zeros : evaluate ctx ((n, .bool Bool.true) :: host) (.bytes32 (List.replicate 32 0)) =
      some (.bytes 32 (List.replicate 32 0)) := rfl
  rw [evaluate, active]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [evaluate, flag, inner, zeros]
  simp only [Option.bind_eq_bind, Option.bind_some]
  cases h : evaluate ctx host k with
  | none => rfl
  | some x =>
    simp only [Option.bind_some]
    by_cases address : ∃ bs, x = .bytes 32 bs
    · obtain ⟨bs, rfl⟩ := address; rfl
    · have other : ∀ bs, x ≠ .bytes 32 bs := fun bs eq => address ⟨bs, eq⟩
      have none_ : ImpactScalarPrimitives.select ctx.modulus (.bool Bool.true) x
          (.bytes 32 (List.replicate 32 0)) = none := by
        cases x <;> simp [ImpactScalarPrimitives.select, ImpactScalarPrimitives.canonical, guard]
      rw [octets_other other]
      split
      · rename_i same; exact absurd rfl (other _)
      · rw [none_]; rfl

private theorem key_octets (t : Term) :
    ConfidentialTokenMintImpactExecution.key ctx host t = octets (evaluate ctx host t) := by
  unfold ConfidentialTokenMintImpactExecution.key octets
  cases evaluate ctx host t with
  | none => rfl
  | some v =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · rfl
    · rename_i other; exact (octets_other fun bs eq => other bs eq).symm

private theorem unselected_key {g : Term} (active : evaluate ctx host g = some (.bool Bool.true))
    (t : Term) : ConfidentialTokenMintImpactExecution.key ctx host (unselected g t) =
      ConfidentialTokenMintImpactExecution.key ctx host t := by
  rw [key_octets, key_octets, unselected_octets active]

theorem unselected_keys {g : Term} (active : evaluate ctx host g = some (.bool Bool.true))
    (ts : List Term) :
    (ts.map (unselected g)).mapM (ConfidentialTokenMintImpactExecution.key ctx host) =
      ts.mapM (ConfidentialTokenMintImpactExecution.key ctx host) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [List.map_cons, List.mapM_cons, List.mapM_cons, unselected_key active, ih]

def plainOperation (g : Term) : Operation → Operation
  | .indexPath slot path keys => .indexPath slot path (keys.map (unselected g))
  | .push strong .bytes32 t => .push strong .bytes32 (unselected g t)
  | .listReset slot keys => .listReset slot (keys.map (unselected g))
  | op => op

def Op.plain (g : Term) : Op → Op
  | .drop slot keys => .drop slot (keys.map (unselected g))
  | .base op => .base (plainOperation g op)

def Item.plain (item : Item) : Item :=
  match item.guard with
  | none => item
  | some g => ⟨some g, item.op.plain g⟩

theorem instantiate_plain {g : Term} (active : evaluate ctx host g = some (.bool Bool.true))
    (op : Operation) :
    instantiate ctx host (plainOperation g op) = instantiate ctx host op := by
  cases op <;> try rfl
  · simp only [plainOperation, instantiate, unselected_keys active]
  · rename_i strong alignment t
    cases alignment <;> try rfl
    have := unselected_octets active t
    have aligned (x : Option Value) :
        x.bind (ConfidentialTokenMintImpactExecution.aligned (some strong) .bytes32) =
          (octets x).map (.pushBytes strong) := by
      cases x with
      | none => rfl
      | some v =>
        by_cases address : ∃ bs, v = .bytes 32 bs
        · obtain ⟨bs, rfl⟩ := address; rfl
        · rw [octets_other fun bs eq => address ⟨bs, eq⟩]
          simp only [Option.bind_some, ConfidentialTokenMintImpactExecution.aligned]
          split <;> first | rfl | contradiction | exact absurd ⟨_, rfl⟩ address
    simp only [plainOperation, instantiate, aligned, this]
  · simp only [plainOperation, instantiate, unselected_keys active]

theorem run_plain (m : Machine) (item : Item) :
    runItem ctx host m item.plain = runItem ctx host m item := by
  obtain ⟨guard, op⟩ := item
  cases guard with
  | none => rfl
  | some g =>
    unfold Item.plain runItem
    dsimp only
    split <;> try rfl
    rename_i active eq
    cases active <;> try rfl
    simp only [ite_true]
    cases op with
    | drop slot keys => simp only [Op.plain, runOp, unselected_keys eq]
    | base op => simp only [Op.plain, runOp, instantiate_plain eq]

/-- The plan with its guarded keys reduced runs exactly as the emitted plan does. -/
theorem runItems_plain (items : List Item) (m : Machine) :
    runItems ctx host (items.map Item.plain) m = runItems ctx host items m := by
  unfold runItems
  rw [List.foldlM_map]
  congr 1
  funext m item
  exact run_plain m item

/-! ### Names that a plan reads -/

def Op.refs : Op → List String
  | .drop _ keys => keys.flatMap ConfidentialTokenNative.refs
  | .base op => match op with
    | .indexPath _ _ keys | .listReset _ keys => keys.flatMap ConfidentialTokenNative.refs
    | .push _ _ t | .popeq _ t => ConfidentialTokenNative.refs t
    | .pushFields _ _ ts | .popeqFields _ ts => ts.flatMap ConfidentialTokenNative.refs
    | .listPushFront _ keys _ ts => (keys ++ ts).flatMap ConfidentialTokenNative.refs
    | _ => []

def Item.refs (item : Item) : List String :=
  item.guard.toList.flatMap ConfidentialTokenNative.refs ++ item.op.refs

def Test.refs : Test → List String
  | .term t => ConfidentialTokenNative.refs t
  | .distinct a b => ConfidentialTokenNative.refs a ++ ConfidentialTokenNative.refs b

/-- Two hosts agree on the terms over these names. -/
def Alike (ctx ctx' : EvalContext) (names : List String) (env host : EvalEnv) : Prop :=
  ∀ t, (∀ n ∈ refs t, n ∈ names) → evaluate ctx env t = evaluate ctx' host t

theorem alike_names {names : List String} {env host : EvalEnv}
    (same : ∀ n ∈ names, env.lookup n = host.lookup n) : Alike ctx ctx names env host :=
  fun _ known => evaluate_congr fun n inside => same n (known n inside)

private theorem keys_alike {ctx' : EvalContext} {names : List String} {env host : EvalEnv}
    (alike : Alike ctx ctx' names env host) {ts : List Term}
    (known : ∀ n ∈ ts.flatMap refs, n ∈ names) :
    ts.mapM (ConfidentialTokenMintImpactExecution.key ctx env) =
      ts.mapM (ConfidentialTokenMintImpactExecution.key ctx' host) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons, List.forall_mem_append] at known
    rw [List.mapM_cons, List.mapM_cons, ih known.2]
    unfold ConfidentialTokenMintImpactExecution.key
    rw [alike t known.1]

private theorem fields_alike {ctx' : EvalContext} {names : List String} {env host : EvalEnv}
    (alike : Alike ctx ctx' names env host) {ts : List Term}
    (known : ∀ n ∈ ts.flatMap refs, n ∈ names)
    (kind : ConfidentialTokenMintImpactPlan.RecordKind) :
    ConfidentialTokenMintImpactExecution.fields ctx env kind ts =
      ConfidentialTokenMintImpactExecution.fields ctx' host kind ts := by
  unfold ConfidentialTokenMintImpactExecution.fields
  congr 1
  funext _
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons, List.forall_mem_append] at known
    rw [List.mapM_cons, List.mapM_cons, ih known.2, alike t known.1]

theorem runItems_alike {ctx' : EvalContext} {names : List String} {env host : EvalEnv}
    (alike : Alike ctx ctx' names env host) {items : List Item}
    (known : ∀ item ∈ items, ∀ n ∈ item.refs, n ∈ names) (m : Machine) :
    runItems ctx env items m = runItems ctx' host items m := by
  have op_ {o : Op} (known : ∀ n ∈ o.refs, n ∈ names) (m : Machine) :
      runOp ctx env m o = runOp ctx' host m o := by
    cases o with
    | drop slot keys =>
      dsimp only [runOp]
      rw [keys_alike alike known]
    | base op =>
      suffices instantiate ctx env op = instantiate ctx' host op by
        dsimp only [runOp]
        rw [this]
      cases op <;> try rfl
      case indexPath => dsimp only [instantiate]; rw [keys_alike alike known]
      case listReset => dsimp only [instantiate]; rw [keys_alike alike known]
      case push => dsimp only [instantiate]; rw [alike _ known]
      case popeq => dsimp only [instantiate]; rw [alike _ known]
      case pushFields => dsimp only [instantiate]; rw [fields_alike alike known]
      case popeqFields => dsimp only [instantiate]; rw [fields_alike alike known]
      case listPushFront =>
        simp only [Op.refs, List.flatMap_append, List.forall_mem_append] at known
        dsimp only [instantiate]
        rw [keys_alike alike known.1, fields_alike alike known.2]
  induction items generalizing m with
  | nil => rfl
  | cons item items ih =>
    obtain ⟨here, others⟩ := List.forall_mem_cons.mp known
    obtain ⟨guard, o⟩ := item
    unfold Item.refs at here
    rw [List.forall_mem_append] at here
    have one : runItem ctx env m ⟨guard, o⟩ = runItem ctx' host m ⟨guard, o⟩ := by
      cases guard with
      | none => exact op_ here.2 m
      | some g =>
        simp only [runItem, op_ here.2 m,
          alike g (by simpa using here.1)]
    unfold runItems at ih ⊢
    rw [List.foldlM_cons, List.foldlM_cons, one]
    congr 1
    funext next
    exact ih others next

theorem passes_alike {ctx' : EvalContext} {names : List String} {env host : EvalEnv}
    (alike : Alike ctx ctx' names env host) {t : Test} (known : ∀ n ∈ t.refs, n ∈ names) :
    t.passes ctx env = t.passes ctx' host := by
  cases t with
  | term t => dsimp only [Test.passes]; rw [alike t known]
  | distinct a b =>
    unfold Test.refs at known
    rw [List.forall_mem_append] at known
    dsimp only [Test.passes]
    rw [alike a known.1, alike b known.2]

theorem runItems_append (a b : List Item) (m : Machine) :
    runItems ctx host (a ++ b) m = (runItems ctx host a m).bind (runItems ctx host b) := by
  unfold runItems
  rw [List.foldlM_append]
  rfl

end OpenZeppelinPort.ConfidentialTokenNative
