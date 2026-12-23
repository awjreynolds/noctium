import proofs.ConfidentialTokenBurnFromRelation
import proofs.ConfidentialTokenMintCreditCompleteness

/-! Instruction rows for the token circuits that read a ledger record only when
it is present. Every row except the conditional public input keeps the burnFrom
decoder and its meaning. The definitions name no operation and no wire. -/
namespace OpenZeppelinPort.ConfidentialTokenNative

open Noctium Verification NativeRelation NativeRelationJson
open ConfidentialTokenMintRelation (Row Kind Context Atom defineWire readWire)
open ConfidentialTokenMintNativeMeaning (Witness ValidPoint ValidDigest littleEndian preimage)
open ConfidentialTokenMintCreditCompleteness (high low)
open Lean (Json)

inductive Step where
  | base (row : ConfidentialTokenBurnFrom.Relation.Step)
  | guardedInput (guard dst : String)
  deriving Repr, DecidableEq

abbrev row (r : Row) : Step := .base (.shared r)
abbrev instr (i : Instruction) : Step := row (.scalar i)

def decodeStep (returns : List String) (ctx : Context) (raw : Json) :
    Except String (Step × Context) := do
  let guarded := match raw.getObjVal? "guard" with
    | .ok guard => !guard.isNull
    | .error _ => Bool.false
  if (← stringField raw "op") == "public_input" && guarded then
    exactFields raw ["op", "guard", "type", "output"]
    ensure ((← stringField raw "type") == "Scalar<BLS12-381>") "unsupported guarded input type"
    let guard ← readWire ctx .field (← stringField raw "guard")
    let dst ← stringField raw "output"
    return (.guardedInput guard dst, ← defineWire ctx .field dst)
  let (step, next) ← ConfidentialTokenBurnFrom.Relation.decodeStep returns ctx raw
  return (.base step, next)

def decodeSteps (returns : List String) (ctx : Context) : List Json → Except String (List Step)
  | [] => throw "missing return row"
  | raw :: rest => do
    let (step, next) ← decodeStep returns ctx raw
    match step with
    | .base (.shared (.scalar (.output _))) =>
      ensure rest.isEmpty "row after return"
      return [step]
    | _ => return step :: (← decodeSteps returns next rest)

/-- Validate the complete root, the header, wire kinds and the terminal return.
The caller supplies the two wires that carry the returned address. -/
def decode (returns : List String) (json : Json) : Except String (List Step) := do
  let fields ← json.getObj?
  let body ← arrayField json "instructions"
  let header ← NativeRelationJson.decode (.obj (fields.insert "instructions" (.arr #[])))
  ensure (header.outputArity == 2 && returns.length == 2 && header.communicationsCommitment)
    "wrong token call header"
  decodeSteps returns [] body.toList

def decodeBytes (returns : List String) (bytes : ArtifactBytes.Bytes) :
    Except String (List Step) :=
  (ArtifactBytes.parseWithLimit (96 * 1024) bytes).bind (decode returns)

/-- The circuit ignores the guard of a conditional input. The guard only decides
whether the transcript supplies a value, so the row itself constrains nothing. -/
def Holds (ctx : EvalContext) (hash : Hash) (w : Witness) : Step → Prop
  | .base r => ConfidentialTokenBurnFrom.Relation.Holds ctx hash w r
  | .guardedInput .. => True

def inputNames (visibility : Visibility) (steps : List Step) : List (Option String × String) :=
  steps.filterMap fun step => match step, visibility with
    | .base (.shared (.scalar (.input found dst))), _ =>
      if found = visibility then some (none, dst) else none
    | .guardedInput guard dst, .«public» => some (some guard, dst)
    | _, _ => none

/-- Transcript values in row order. An input with an inactive guard takes none. -/
def consumed (w : Assignment) (names : List (Option String × String)) : List Scalar :=
  names.filterMap fun (guard, dst) =>
    if guard.all (fun g => w g = one) then some (w dst) else none

structure Satisfies (ctx : EvalContext) (hash : Hash) (steps : List Step) (w : Witness)
    (streams : InputStreams) : Prop where
  modulus : ctx.modulus = Field.modulus
  constraints : ∀ step ∈ steps, Holds ctx hash w step
  publicInputs : streams.publicValues = consumed w.native (inputNames .«public» steps)
  privateInputs : streams.privateValues = consumed w.native (inputNames .«private» steps)

/-! ### Functional rows

A row's outputs are a function of its operands. Curve and hash outputs come from
the evaluation oracles. A failing oracle gives a fixed value here, and the row's
own constraint then has to be justified separately. -/

inductive Lane where
  | native (v : Scalar)
  | point (v : Nat × Nat)
  | exponent (v : Fin Jubjub.scalarOrder)
  | digest (v : List Nat)

def Has (w : Witness) : String × Lane → Prop
  | (n, .native v) => w.native n = v
  | (n, .point v) => w.point n = v
  | (n, .exponent v) => w.exponent n = v
  | (n, .digest v) => w.digest n = v

def orOrigin (r : Except String (Nat × Nat)) : Nat × Nat := r.toOption.getD (0, 0)

def outputs (ctx : EvalContext) (w : Witness) : Step → List (String × Lane)
  | .base (.pointNeg src dst) => [(dst, .point (orOrigin (ctx.jubjub.neg (w.point src))))]
  | .base (.pointTest a b dst) =>
    [(dst, .native (bit (decide (w.point a = w.point b))))]
  | .base (.toBytes src dst) => [(dst, .digest (littleEndian (w.native src).val 32))]
  | .base (.shared r) => match r with
    | .scalar (.add a b dst) =>
      [(dst, .native (scalar ((a.read w.native).val + (b.read w.native).val)))]
    | .scalar (.mul a b dst) =>
      [(dst, .native (scalar ((a.read w.native).val * (b.read w.native).val)))]
    | .scalar (.neg a dst) =>
      [(dst, .native (scalar (Field.modulus - (a.read w.native).val)))]
    | .scalar (.testEq a b dst) =>
      [(dst, .native (bit (decide (a.read w.native = b.read w.native))))]
    | .scalar (.select c a b dst) =>
      [(dst, .native (if c.read w.native = one then a.read w.native else b.read w.native))]
    | .fromCoordinates x y dst =>
      [(dst, .point ((x.read w.native).val, (y.read w.native).val))]
    | .intoCoordinates p x y =>
      [(x, .native (scalar (w.point p).1)), (y, .native (scalar (w.point p).2))]
    | .scalarFromNative v dst =>
      [(dst, .exponent ⟨(v.read w.native).val % Jubjub.scalarOrder, Nat.mod_lt _ (by decide)⟩)]
    | .mulGenerator k dst =>
      [(dst, .point (orOrigin (ctx.jubjub.mulGenerator (w.exponent k).val)))]
    | .pointMul p k dst =>
      [(dst, .point (orOrigin (ctx.jubjub.mul (w.point p) (w.exponent k).val)))]
    | .pointAdd a b dst =>
      [(dst, .point (orOrigin (ctx.jubjub.add (w.point a) (w.point b))))]
    | .persistentHash alignment inputs dst =>
      [(dst, .digest (((preimage alignment (inputs.map (·.read w.native))).bind
        fun bytes => (ctx.persistentHash32 bytes).toOption).getD []))]
    | .bytesIntoNatives bytes lo hi =>
      [(lo, .native (scalar (low (w.digest bytes)))),
       (hi, .native (scalar (high (w.digest bytes))))]
    | .encode k dst => [(dst, .native (scalar (w.exponent k).val))]
    | _ => []
  | .guardedInput .. => []

def Defines (ctx : EvalContext) (w : Witness) (step : Step) : Prop :=
  ∀ item ∈ outputs ctx w step, Has w item

private theorem pair_eta {p : Nat × Nat} {a b : Nat} (h : (a, b) = p) : p.1 = a ∧ p.2 = b := by
  cases h; exact ⟨rfl, rfl⟩

theorem scalar_val (x : Scalar) : scalar x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {step : Step}

theorem scalarOrder_lt : Jubjub.scalarOrder < Field.modulus := by decide

theorem value_littleEndian (n width : Nat) (small : n < 256 ^ width) :
    littleEndianValue (littleEndian n width) = n := by
  induction width generalizing n with
  | zero => simp [littleEndian, littleEndianValue] at small ⊢; omega
  | succ k ih =>
    rw [littleEndian, littleEndianValue, ih _ (by rw [Nat.pow_succ] at small; omega)]
    omega

theorem digest_limbs {bs : List Nat} {lo hi : Scalar} (small : lo.val < 2 ^ 248)
    (eq : bs = littleEndian lo.val 31 ++ [hi.val]) :
    lo = scalar (low bs) ∧ hi = scalar (high bs) := by
  have len : (littleEndian lo.val 31).length = 31 := by simp [littleEndian]
  subst eq
  constructor
  · rw [low, List.take_left' len, value_littleEndian _ _ small, scalar_val]
  · rw [high, List.getElem?_append_right (by omega), len]
    simp [scalar_val]

theorem defines_of_holds (h : Holds ctx hash w step) : Defines ctx w step := by
  intro item mem
  unfold Holds ConfidentialTokenBurnFrom.Relation.Holds
    ConfidentialTokenMintNativeMeaning.Holds at h
  unfold outputs at mem
  split at mem <;> (try split at mem) <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem <;>
    (try subst mem) <;> (try rcases mem with rfl | rfl) <;>
    simp only [Instruction.Holds, ValidPoint] at h <;>
    simp_all [Has, orOrigin, Except.toOption]
  case h_7.inl | h_7.inr => rw [← h.2]; exact (scalar_val _).symm
  case h_8 => exact Fin.ext h
  case h_12 =>
    obtain ⟨bytes, eq, digest, _⟩ := h
    simp [eq, digest]
  case h_13.inl | h_13.inr =>
    first
      | exact (digest_limbs h.2.1 rfl).1
      | exact (digest_limbs h.2.1 rfl).2
  case h_14 => rw [← h, scalar_val]

/-- Rows whose constraint is only the defining equation of the output. -/
def total : Step → _root_.Bool
  | .guardedInput .. | .base (.toBytes ..) => Bool.true
  | .base (.shared r) => match r with
    | .scalar (.impact (.immediate guard) _) => guard = zero || guard = one
    | .scalar (.input ..) | .scalar (.output _) | .scalar (.add ..) | .scalar (.mul ..)
    | .scalar (.neg ..) | .scalar (.testEq ..) | .scalarFromNative .. | .encode .. => Bool.true
    | _ => Bool.false
  | _ => Bool.false

theorem holds_of_defines (easy : total step = Bool.true) (h : Defines ctx w step) :
    Holds ctx hash w step := by
  unfold total at easy
  split at easy <;> (try split at easy) <;> (try contradiction) <;>
    simp_all [Holds, ConfidentialTokenBurnFrom.Relation.Holds,
      ConfidentialTokenMintNativeMeaning.Holds, Instruction.Holds, Defines, outputs, Has,
      Operand.read]
  exact scalar_no_wrap _ (Nat.lt_trans (Fin.isLt _) scalarOrder_lt)

/-! ### Building a witness

`exec` computes every functional row once, in row order. `ordered` checks that
each operand is defined before use and that no wire is defined twice. -/

private def names (args : List Operand) : List String :=
  args.filterMap fun a => match a with
    | .reference n => some n
    | .immediate _ => none

def operands : Step → List String
  | .base (.pointNeg src _) | .base (.toBytes src _) => [src]
  | .base (.pointTest a b _) => [a, b]
  | .base (.shared r) => match r with
    | .scalar (.add a b _) | .scalar (.mul a b _) | .scalar (.testEq a b _)
    | .fromCoordinates a b _ => names [a, b]
    | .scalar (.neg a _) | .scalarFromNative a _ => names [a]
    | .scalar (.select c a b _) => names [c, a, b]
    | .intoCoordinates p .. => [p]
    | .mulGenerator k _ | .encode k _ | .bytesIntoNatives k .. => [k]
    | .pointMul p k _ => [p, k]
    | .pointAdd a b _ => [a, b]
    | .persistentHash _ inputs _ => names inputs
    | _ => []
  | .guardedInput .. => []

def outNames : Step → List String
  | .base (.pointNeg _ dst) | .base (.toBytes _ dst) | .base (.pointTest _ _ dst) => [dst]
  | .base (.shared r) => match r with
    | .scalar (.add _ _ dst) | .scalar (.mul _ _ dst) | .scalar (.testEq _ _ dst)
    | .scalar (.neg _ dst) | .scalar (.select _ _ _ dst) => [dst]
    | .fromCoordinates _ _ dst | .scalarFromNative _ dst | .mulGenerator _ dst
    | .pointMul _ _ dst | .pointAdd _ _ dst | .persistentHash _ _ dst | .encode _ dst => [dst]
    | .intoCoordinates _ x y | .bytesIntoNatives _ x y => [x, y]
    | _ => []
  | .guardedInput .. => []

def inName : Step → List String
  | .guardedInput _ dst | .base (.shared (.scalar (.input _ dst))) => [dst]
  | _ => []

def ordered : List String → List Step → _root_.Bool
  | _, [] => Bool.true
  | seen, step :: rest =>
    (operands step).all (seen.contains ·) && decide (outNames step).Nodup &&
      (outNames step ++ inName step).all (!seen.contains ·) &&
      ordered (outNames step ++ inName step ++ seen) rest

def put (w : Witness) : String × Lane → Witness
  | (n, .native v) => { w with native := fun m => if m = n then v else w.native m }
  | (n, .point v) => { w with point := fun m => if m = n then v else w.point m }
  | (n, .exponent v) => { w with exponent := fun m => if m = n then v else w.exponent m }
  | (n, .digest v) => { w with digest := fun m => if m = n then v else w.digest m }

def apply (ctx : EvalContext) (w : Witness) (step : Step) : Witness :=
  (outputs ctx w step).foldl put w

def exec (ctx : EvalContext) (steps : List Step) (w : Witness) : Witness :=
  steps.foldl (apply ctx) w

structure Agree (w w' : Witness) (n : String) : Prop where
  native : w.native n = w'.native n
  point : w.point n = w'.point n
  exponent : w.exponent n = w'.exponent n
  digest : w.digest n = w'.digest n

variable {w' : Witness} {n : String} {seen : List String} {steps : List Step}

theorem Agree.trans {w'' : Witness} (a : Agree w w' n) (b : Agree w' w'' n) : Agree w w'' n :=
  ⟨a.native.trans b.native, a.point.trans b.point, a.exponent.trans b.exponent,
    a.digest.trans b.digest⟩

private theorem has_congr {item : String × Lane} (a : Agree w w' item.1) (h : Has w item) :
    Has w' item := by
  obtain ⟨n, lane⟩ := item
  cases lane <;> simp_all [Has, a.native, a.point, a.exponent, a.digest]

private theorem read_congr {args : List Operand} (h : ∀ n ∈ names args, Agree w w' n)
    {a : Operand} (mem : a ∈ args) : a.read w.native = a.read w'.native := by
  cases a with
  | immediate _ => rfl
  | reference n => exact (h n (List.mem_filterMap.mpr ⟨_, mem, rfl⟩)).native

private theorem outputs_congr (h : ∀ n ∈ operands step, Agree w w' n) :
    outputs ctx w step = outputs ctx w' step := by
  have whole {args : List Operand} (h : ∀ n ∈ names args, Agree w w' n) :
      args.map (·.read w.native) = args.map (·.read w'.native) :=
    List.map_congr_left fun _ mem => read_congr h mem
  have head {a : String} {rest : List String} (h : ∀ n ∈ a :: rest, Agree w w' n) :=
    List.forall_mem_cons.mp h
  rcases step with (row | _ | _ | _) | _
  rotate_left
  · simp only [outputs, (head h).1.point]
  · simp only [outputs, (head h).1.point, (head (head h).2).1.point]
  · simp only [outputs, (head h).1.native]
  · rfl
  cases row <;> (try rename_i i; cases i) <;> try rfl
  all_goals simp only [outputs]
  all_goals first
    | (simp only [whole h]; done)
    | (have eq := whole h
       simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at eq
       simp only [eq]; done)
    | (simp only [(head h).1.digest]; done)
    | (simp only [(head h).1.point]; done)
    | (simp only [(head h).1.exponent]; done)
    | (simp only [(head h).1.point, (head (head h).2).1.point]; done)
    | (simp only [(head h).1.point, (head (head h).2).1.exponent]; done)

private theorem outputs_names : (outputs ctx w step).map Prod.fst = outNames step := by
  unfold outputs outNames
  split <;> (try split) <;> simp_all

private theorem put_frame {item : String × Lane} (ne : n ≠ item.1) : Agree w (put w item) n := by
  obtain ⟨m, lane⟩ := item
  cases lane <;> constructor <;> simp_all [put]

private theorem puts_frame (items : List (String × Lane)) (w : Witness)
    (fresh : n ∉ items.map Prod.fst) : Agree w (items.foldl put w) n := by
  induction items generalizing w with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons item rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at fresh
    exact (put_frame fresh.1).trans (ih _ fresh.2)

private theorem puts_has (items : List (String × Lane)) (w : Witness)
    (nodup : (items.map Prod.fst).Nodup) : ∀ item ∈ items, Has (items.foldl put w) item := by
  induction items generalizing w with
  | nil => simp
  | cons item rest ih =>
    rw [List.map_cons, List.nodup_cons] at nodup
    refine List.forall_mem_cons.mpr ⟨?_, ih _ nodup.2⟩
    refine has_congr (puts_frame rest _ nodup.1) ?_
    obtain ⟨m, lane⟩ := item
    cases lane <;> simp [Has, put]

theorem exec_frame (w : Witness) (fresh : ∀ step ∈ steps, n ∉ outNames step) :
    Agree w (exec ctx steps w) n := by
  induction steps generalizing w with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons step rest ih =>
    obtain ⟨here, later⟩ := List.forall_mem_cons.mp fresh
    exact (puts_frame _ w (outputs_names (ctx := ctx) ▸ here)).trans (ih _ later)

private theorem ordered_fresh (ok : ordered seen steps = Bool.true) (mem : n ∈ seen) :
    ∀ step ∈ steps, n ∉ outNames step := by
  induction steps generalizing seen with
  | nil => simp
  | cons step rest ih =>
    simp only [ordered, Bool.and_eq_true, List.all_eq_true] at ok
    refine List.forall_mem_cons.mpr ⟨fun h => ?_, ih ok.2 (List.mem_append_right _ mem)⟩
    have := ok.1.2 n (List.mem_append_left _ h)
    simp_all

theorem exec_defines (ok : ordered seen steps = Bool.true) (w : Witness) :
    ∀ step ∈ steps, Defines ctx (exec ctx steps w) step := by
  induction steps generalizing seen w with
  | nil => simp
  | cons step rest ih =>
    have order := ok
    simp only [ordered, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    refine List.forall_mem_cons.mpr ⟨?_, ih ok.2 _⟩
    have after : ∀ n ∈ outNames step ++ inName step ++ seen,
        Agree (apply ctx w step) (exec ctx (step :: rest) w) n :=
      fun n mem => exec_frame _ (ordered_fresh ok.2 mem)
    have same : outputs ctx (exec ctx (step :: rest) w) step = outputs ctx w step := by
      refine (outputs_congr fun n mem => ?_).symm
      exact exec_frame _ (ordered_fresh order (by simpa using ok.1.1.1 n mem))
    intro item mem
    rw [same] at mem
    have name : item.1 ∈ outNames step := outputs_names (ctx := ctx) ▸ List.mem_map_of_mem mem
    exact has_congr (after _ (by simp [name]))
      (puts_has _ w (outputs_names (ctx := ctx) ▸ ok.1.1.2) item mem)

end OpenZeppelinPort.ConfidentialTokenNative
