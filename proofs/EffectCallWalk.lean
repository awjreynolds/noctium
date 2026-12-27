import proofs.EffectCallGate

/-! The effects of an entrypoint in order, each under its optional activity condition. -/
namespace Noctium.EffectCall

open Verification Verification.NativeRelation
open OpenZeppelinPort.ConfidentialTokenNative
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness ValidDigest)

/-! ### The source run with its reads -/

abbrev Conditional := Effect × Option (Expr .bool)

abbrev advance (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (item : Conditional) :
    Except String (EvalEnv × LedgerState) :=
  (evaluator% runGuardedEffectStep) ctx env state item.1 item.2


/-- The transcript values of a read. An inactive read takes none. -/
def Seen.tape (e : Seen) : List Scalar :=
  if e.active then encode .«public» e.ty e.value else []

def seen (effect : Effect) (active : _root_.Bool) (after : EvalEnv) : List Seen :=
  match readType effect with
  | some (name, ty) => match (after.lookup name).bind (·.as ty) with
    | some v => [⟨name, ty, v, active⟩]
    | none => []
  | none => []

/-- The values that a record read bound, in field order. -/
def seenAll (fields : List (String × Ty)) (active : _root_.Bool) (after : EvalEnv) : List Seen :=
  fields.flatMap fun (name, ty) => match (after.lookup name).bind (·.as ty) with
    | some v => [⟨name, ty, v, active⟩]
    | none => []

def activeIn (ctx : EvalContext) (env : EvalEnv) : Option (Expr .bool) → _root_.Bool
  | none => Bool.true
  | some c => result (c.eval ctx env) == some Bool.true

/-- The transcript name of the read that shows an absent key, after `count` reads. -/
def absence (count : Nat) : String := s!"_noctium_absence_{count}"

/-- What an absent key leaves in the transcript. -/
def missing (hidden : String) : Seen := ⟨hidden, .bool, Bool.false, Bool.true⟩

/-- The number of reads that the compiler counts for an effect. A record is one read. -/
def reads : Effect → Nat
  | .requireAbsent .. => 1
  | effect => if (readType effect).isSome || (bindsAll effect).isSome then 1 else 0

/-- What an effect reads after `count` earlier public values. -/
def noted (count : Nat) (effect : Effect) (active : _root_.Bool) (after : EvalEnv) : List Seen :=
  match effect with
  | .requireAbsent .. => [missing (absence count)]
  | effect => match bindsAll effect with
    | some fields => seenAll fields active after
    | none => seen effect active after

/-- Run the effects in order and record what each reads. The count only names hidden reads. -/
def observeFrom (ctx : EvalContext) : Nat → List Conditional → EvalEnv → LedgerState →
    Except String (EvalEnv × LedgerState × List Seen)
  | _, [], env, state => .ok (env, state, [])
  | count, item :: rest, env, state => do
    let (after, next) ← advance ctx env state item
    let (last, final, log) ← observeFrom ctx (count + reads item.1) rest after next
    return (last, final, noted count item.1 (activeIn ctx env item.2) after ++ log)

abbrev observe (ctx : EvalContext) := observeFrom ctx 0

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Step}
  {decls : List StateDecl} {Γ : Symbols} {env : EvalEnv} {state : LedgerState}
  {below : List (_root_.Bool × Node)} {xs : List Node}

theorem observe_cons {count : Nat} {item : Conditional} {rest : List Conditional}
    {last : EvalEnv} {final : LedgerState} {log : List Seen} :
    observeFrom ctx count (item :: rest) env state = .ok (last, final, log) ↔
      ∃ after next later, advance ctx env state item = .ok (after, next) ∧
        observeFrom ctx (count + reads item.1) rest after next = .ok (last, final, later) ∧
        log = noted count item.1 (activeIn ctx env item.2) after ++ later := by
  rw [observeFrom]
  constructor
  · intro ran
    cases one : advance ctx env state item with
    | error _ => rw [one] at ran; cases ran
    | ok frame =>
      rw [one] at ran
      simp only [bind, Except.bind] at ran
      cases two : observeFrom ctx (count + reads item.1) rest frame.1 frame.2 with
      | error _ => rw [two] at ran; cases ran
      | ok run =>
        rw [two] at ran
        cases ran
        exact ⟨frame.1, frame.2, run.2.2, rfl, two, rfl⟩
  · rintro ⟨after, next, later, one, two, rfl⟩
    rw [one]
    simp only [bind, Except.bind, two]
    rfl

/-- The count changes no value that the run records. -/
theorem observe_shift {count : Nat} (other : Nat) {items : List Conditional} {last : EvalEnv}
    {final : LedgerState} {log : List Seen}
    (ran : observeFrom ctx count items env state = .ok (last, final, log)) :
    ∃ again, observeFrom ctx other items env state = .ok (last, final, again) ∧
      again.flatMap Seen.tape = log.flatMap Seen.tape := by
  induction items generalizing count other env state log with
  | nil => cases ran; exact ⟨[], rfl, rfl⟩
  | cons item items ih =>
    obtain ⟨after, next, later, first, more, rfl⟩ := observe_cons.mp ran
    obtain ⟨again, more, same⟩ := ih (other + reads item.1) more
    refine ⟨_, observe_cons.mpr ⟨after, next, again, first, more, rfl⟩, ?_⟩
    rw [List.flatMap_append, List.flatMap_append, same]
    congr 1
    unfold noted
    split
    · rfl
    · split <;> rfl

/-! ### Compilation -/

/-- The rows and instructions of one effect under its condition. -/
structure Slice where
  gets : Option Read := none
  guard : Option String := none
  items : List Guarded := []
  rows : List Step := []
  bits : List Operand := []
  /-- Later expressions cannot name a hidden read. -/
  hidden : _root_.Bool := Bool.false
  /-- The fields of a record read. An effect has these or a single read. -/
  many : List Read := []

def Read.symbol (r : Read) : String × (Ty × Rep) := (r.name, (r.ty, r.rep))
def Read.field (r : Read) : String × Ty := (r.name, r.ty)

def Slice.binds (s : Slice) : Symbols :=
  if s.hidden then [] else match s.gets with
    | some r => [r.symbol]
    | none => s.many.map Read.symbol

/-- The transcript wires of the fields of a record read. -/
def fieldNames (guard : Option String) (fields : List (String × Ty)) :
    List (Option String × String) :=
  fields.flatMap fun (name, ty) => (readWires name ty).map (guard, ·)

/-- The transcript wires of the read, with the wire that decides whether it is present. -/
def Slice.names (s : Slice) : List (Option String × String) := match s.gets with
  | none => fieldNames s.guard (s.many.map Read.field)
  | some r => (readWires r.name r.ty).map (s.guard, ·)

/-- The types of a read that uses one wire. -/
def single : Ty → _root_.Bool
  | .native | .bool | .uint _ => Bool.true
  | _ => Bool.false

/-- The rows that force the wire of an inactive read to zero. -/
def silence (steps : List Step) (g : Operand) (x : String) : Option (List Step) := do
  let s ← wire steps fun d => instr (.select g (.reference x) (.immediate zero) d)
  let t ← wire steps fun d => instr (.testEq (.reference x) (.reference s) d)
  guard (instr (.assert (.reference t)) ∈ steps)
  return [instr (.assert (.reference t))]

/-- The read that later expressions use, with its rows. An inactive read of one wire must be
zero. The two limbs of a Bytes32 read are free, and later expressions use selections of them. -/
def quiet (steps : List Step) (g : Operand) : Option Read → Option (Option Read × List Step)
  | none => some (none, [])
  | some r => if single r.ty then (silence steps g ("%input_" ++ r.name)).map (some r, ·) else do
    let .bytes hi lo := r.rep | none
    let a ← wire steps fun d => instr (.select g hi (.immediate zero) d)
    let b ← wire steps fun d => instr (.select g lo (.immediate zero) d)
    return (some { r with rep := .bytes (.reference a) (.reference b) }, [])

def quietAll (steps : List Step) (g : Operand) : List Read → Option (List Read × List Step)
  | [] => some ([], [])
  | r :: rs => do
    let (some got, z) ← quiet steps g (some r) | none
    let (more, rest) ← quietAll steps g rs
    return (got :: more, z ++ rest)

def readRows (r : Option Read) : List Step := (r.map (·.rows)).getD []
def readBits (r : Option Read) : List Operand := (r.map (·.bits)).getD []

/-- The selections of a Boolean operand under a condition. Each holds a bit. -/
def flags (steps : List Step) (g : Operand) (syms : List Sym) : List Operand :=
  steps.filterMap fun
    | .base (.shared (.scalar (.select c yes no d))) =>
      if c = g ∧ no = .immediate zero ∧ (∃ s ∈ syms, ∃ p ∈ s.fields, p.flag ∧ p.wire = yes) then
        some (.reference d)
      else none
    | _ => none

/-- The rows and flags that also accept while the effect is inactive. -/
def harmless (used : Cells) (idle : List Step × List Operand) : Cells :=
  { used with
    rows := used.rows.filter (idle.1.contains ·)
    bits := used.bits.filter (idle.2.contains ·) }

private theorem harmless_used {k : Cells} {i : List Step × List Operand} :
    (∀ step ∈ (harmless k i).rows, step ∈ k.rows) ∧ ∀ a ∈ (harmless k i).bits, a ∈ k.bits :=
  ⟨fun _ inside => (List.mem_filter.mp inside).1, fun _ inside => (List.mem_filter.mp inside).1⟩

private theorem harmless_idle {k : Cells} {i : List Step × List Operand} :
    (∀ step ∈ (harmless k i).rows, step ∈ i.1) ∧ ∀ a ∈ (harmless k i).bits, a ∈ i.2 :=
  ⟨fun _ inside => List.contains_iff_mem.mp (List.mem_filter.mp inside).2,
    fun _ inside => List.contains_iff_mem.mp (List.mem_filter.mp inside).2⟩

/-- A conditional effect uses the copies of its operands that the compiler guards. A row that can
fail while the effect is inactive is left out. `accounts` refuses the circuit unless another part
of the source accounts for it. -/
def compileItem (steps : List Step) (decls : List StateDecl) (Γ : Symbols) :
    Conditional → Option Slice
  | (effect, none) => do
    let p ← compileEffect steps decls Γ effect
    return ⟨p.gets, none, p.syms.map (.immediate one, ·), p.used.rows ++ readRows p.gets,
      p.used.bits ++ readBits p.gets, Bool.false, []⟩
  | (effect, some condition) => do
    let f ← locate steps fuel Γ condition
    let .field (.reference g) := f.rep | none
    let p ← compileEffect steps decls Γ (gateAll condition effect)
    let safe := harmless p.used (idle steps Γ condition effect)
    let (got, z) ← quiet steps (.reference g) p.gets
    return ⟨got, some g, p.syms.map (.reference g, ·),
      (f.rows ++ safe.rows) ++ (readRows p.gets ++ z),
      ((.reference g :: f.bits ++ safe.bits) ++ flags steps (.reference g) p.syms) ++
        readBits p.gets, Bool.false, []⟩

/-- The source binds the first of two values with one name, so each field needs a new name. -/
def unused (Γ : Symbols) (gets : List Read) : _root_.Bool :=
  (∀ r ∈ gets, Γ.lookup r.name = none) ∧ (gets.map (·.name)).Nodup

/-- A record read, compiled as `compileItem` compiles a single read. -/
def compileFields (steps : List Step) (decls : List StateDecl) (Γ : Symbols) :
    Conditional → Option Slice
  | (effect, none) => do
    let b ← compileGather steps decls Γ effect
    guard (unused Γ b.gets)
    return ⟨none, none, b.syms.map (.immediate one, ·), b.used.rows ++ b.gets.flatMap (·.rows),
      b.used.bits ++ b.gets.flatMap (·.bits), Bool.false, b.gets⟩
  | (effect, some condition) => do
    let f ← locate steps fuel Γ condition
    let .field (.reference g) := f.rep | none
    let b ← compileGather steps decls Γ (gateAll condition effect)
    guard (unused Γ b.gets)
    let safe := harmless b.used (idle steps Γ condition effect)
    let (got, z) ← quietAll steps (.reference g) b.gets
    return ⟨none, some g, b.syms.map (.reference g, ·),
      (f.rows ++ safe.rows) ++ (b.gets.flatMap (·.rows) ++ z),
      ((.reference g :: f.bits ++ safe.bits) ++ flags steps (.reference g) b.syms) ++
        b.gets.flatMap (·.bits), Bool.false, got⟩

/-- The circuit publishes the literal zero and forces the hidden read to zero. -/
def closed (a : Operand) : Sym → Sym
  | .popeq cached c => .popeq cached (if c = bitSym a then ⟨[scalar 1], [lit 0]⟩ else c)
  | s => s

/-- An absent key is a membership read that must find nothing. Later expressions cannot name the
read. -/
def compileAbsent (steps : List Step) (decls : List StateDecl) (Γ : Symbols)
    (hidden name : String) {keyTy : Ty} (key : Expr keyTy) : Option Slice := do
  let (_, d, _) ← slotOf decls name
  let .map _ ty := d.kind | none
  let p ← compileEffect steps decls Γ (.readMember name hidden keyTy ty key)
  let r ← p.gets
  let a ← Rep.operand r.rep
  let q ← compileEffect steps decls ((r.name, (r.ty, r.rep)) :: Γ)
    (.require (.eq (.ref hidden : Expr .bool) (.bool Bool.false)))
  return ⟨some r, none, (p.syms.map (closed a)).map (.immediate one, ·),
    (p.used.rows ++ r.rows) ++ q.used.rows, (p.used.bits ++ r.bits) ++ q.used.bits, Bool.true, []⟩

/-- The compiler refuses a conditional requirement of an absent key. -/
def compileNext (steps : List Step) (decls : List StateDecl) (Γ : Symbols) (count : Nat) :
    Conditional → Option Slice
  | (.requireAbsent name _ key, none) => compileAbsent steps decls Γ (absence count) name key
  | item => if (bindsAll item.1).isSome then compileFields steps decls Γ item
    else compileItem steps decls Γ item

def compileItems (steps : List Step) (decls : List StateDecl) :
    Nat → Symbols → List Conditional → Option (Symbols × List Slice)
  | _, Γ, [] => some (Γ, [])
  | count, Γ, item :: rest => do
    let s ← compileNext steps decls Γ count item
    let (final, ss) ← compileItems steps decls (count + reads item.1) (s.binds ++ Γ) rest
    return (final, s :: ss)

/-! ### Facts about compiled effects -/

theorem seen_gate (c : Expr .bool) {effect : Effect} :
    seen (gateAll c effect) = seen effect := by
  funext active after
  simp only [seen, gateAll_reads]

private def Reads (steps : List Step) (p : Option Piece) (want : Option (String × Ty)) : Prop :=
  ∀ q, p = some q → match q.gets with
    | none => want = none
    | some r => want = some (r.name, r.ty) ∧ readOf steps r.name r.ty = some r

private theorem reads_bind {α : Type} {o : Option α} {f : α → Option Piece}
    {want : Option (String × Ty)} (each : ∀ a, Reads steps (f a) want) :
    Reads steps (o >>= f) want := by
  intro q found
  obtain ⟨a, _, found⟩ := Option.bind_eq_some_iff.mp found
  exact each a q found

private theorem reads_got {name : String} {ty : Ty} {f : Read → Option Piece}
    (each : ∀ r q, f r = some q → q.gets = some r) :
    Reads steps (readOf steps name ty >>= f) (some (name, ty)) := by
  intro q found
  obtain ⟨r, got, found⟩ := Option.bind_eq_some_iff.mp found
  have named : r.name = name ∧ r.ty = ty := by
    obtain ⟨_, _, got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨_, _, got⟩ := Option.bind_eq_some_iff.mp got
    cases got
    exact ⟨rfl, rfl⟩
  rw [each r q found]
  obtain ⟨_, _, _, _, _⟩ := r
  obtain ⟨rfl, rfl⟩ := named
  exact ⟨rfl, got⟩

private theorem reads_operand {r : Read} {used : Cells} {syms : Operand → List Sym} (q : Piece)
    (found : (do let a ← Rep.operand r.rep; return ⟨some r, used, syms a⟩ : Option Piece) =
      some q) : q.gets = some r := by
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  cases found
  rfl

private theorem reads_scalar {name dst : String} {r : Reach} {used : Cells} {ty : Ty} :
    Reads steps (loadScalar steps decls name dst r used ty) (some (dst, ty)) :=
  reads_bind fun _ => reads_bind fun _ => reads_got fun _ q found => by
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    rfl

private theorem reads_member {name dst : String} {r : Reach} {used : Cells} :
    Reads steps (loadMember steps decls name dst r used) (some (dst, .bool)) :=
  reads_bind fun _ => reads_bind fun _ => reads_bind fun _ => reads_got fun _ => reads_operand

private theorem reads_store {name : String} {r : Reach} {used more : Cells}
    {admits : Shape → _root_.Bool} {value : List Sym} :
    Reads steps (store? decls name r used admits value more) none :=
  reads_bind fun _ => reads_bind fun _ => reads_bind fun _ q found => by cases found; rfl

private theorem reads_revise {name : String} {used more : Cells} {admits : Shape → _root_.Bool}
    {body : Nat → List Sym} :
    Reads steps (revise decls name used more admits body) none :=
  reads_bind fun _ => reads_bind fun _ q found => by cases found; rfl

/-- The effects that the check compiles. -/
def supported : Effect → _root_.Bool
  | .readCell .. | .readMap .. | .readPath .. | .readMember .. | .memberPath .. | .mapSize ..
  | .mapIsEmpty .. | .counterRead .. | .counterLessThan .. | .counterBound .. | .counterAdjust .. | .writeCell ..
  | .writeMap .. | .insertPath .. | .writePath .. | .setInsert .. | .emptyMapPath ..
  | .counterReset .. | .removePath .. | .emitEvent .. | .require .. | .readRecordMap ..
  | .memberRecordMap .. | .memberRecordSet .. | .writeRecordMap .. | .writeRecordMapComposite ..
  | .writeCompositePath .. | .setInsertRecord .. | .removeRecordMap .. | .removeRecordSet ..
  | .listLength .. | .listPushFront .. | .listPopFront .. | .listReset ..
  | .blockTimeCompare .. | .readContractAddress .. =>
    Bool.true
  | _ => Bool.false

theorem compiled_supported {effect : Effect} {p : Piece}
    (compiled : compileEffect steps decls Γ effect = some p) : supported effect = Bool.true := by
  cases effect
  case readCell | readMap | readPath | readMember | memberPath | mapSize | mapIsEmpty |
      counterRead | «counterLessThan» | counterBound | «counterAdjust» | writeCell | writeMap | insertPath |
      writePath | setInsert | emptyMapPath | counterReset | removePath | «emitEvent» |
      «require» | readRecordMap | memberRecordMap | memberRecordSet | writeRecordMap |
      writeRecordMapComposite | writeCompositePath | setInsertRecord | removeRecordMap |
      removeRecordSet | listLength | listPushFront | listPopFront | listReset |
      blockTimeCompare | readContractAddress => rfl
  all_goals exact absurd (show none = some p from compiled) nofun

theorem gateAll_supported {c : Expr .bool} {effect : Effect}
    (sup : supported (gateAll c effect) = Bool.true) : supported effect = Bool.true := by
  cases effect <;> exact sup

theorem compiled_read {effect : Effect} {p : Piece}
    (compiled : compileEffect steps decls Γ effect = some p) :
    match p.gets with
      | none => readType effect = none
      | some r => readType effect = some (r.name, r.ty) ∧ readOf steps r.name r.ty = some r := by
  revert p
  change Reads steps _ _
  cases effect
  case readCell => exact reads_scalar
  case readMap | readPath | readRecordMap => exact reads_bind fun _ => reads_scalar
  case readMember => exact reads_bind fun _ => reads_bind fun _ => reads_bind fun _ => reads_member
  case memberPath | memberRecordMap | memberRecordSet =>
    exact reads_bind fun _ => reads_member
  case mapSize | mapIsEmpty | counterRead | listLength =>
    exact reads_bind fun _ => reads_bind fun _ => reads_bind fun _ =>
      reads_got fun _ => reads_operand
  case «counterLessThan» =>
    exact reads_bind fun _ => reads_bind fun _ => reads_bind fun _ => reads_bind fun _ =>
      reads_got fun _ => reads_operand
  case counterBound | «counterAdjust» =>
    exact reads_bind fun _ => reads_bind fun _ => reads_revise
  case listPushFront =>
    exact reads_bind fun _ => reads_bind fun _ => reads_bind fun _ => reads_revise
  case listPopFront => exact reads_bind fun _ => reads_revise
  case blockTimeCompare => exact reads_bind fun _ => reads_got fun _ => reads_operand
  case readContractAddress =>
    refine reads_got fun _ q found => ?_
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    rfl
  case writeCell => exact reads_bind fun _ => reads_store
  case writeMap | insertPath | writePath | writeRecordMap | writeRecordMapComposite |
      writeCompositePath =>
    exact reads_bind fun _ => reads_bind fun _ => reads_store
  case setInsert | emptyMapPath | counterReset | setInsertRecord | listReset =>
    exact reads_bind fun _ => reads_store
  case removePath | removeRecordMap | removeRecordSet =>
    exact reads_bind fun _ => reads_bind fun _ => reads_bind fun _ => reads_bind fun _ q found =>
      by cases found; rfl
  case «emitEvent» =>
    refine reads_bind fun used q found => ?_
    split at found <;> cases found
    rfl
  case «require» =>
    exact reads_bind fun _ => reads_bind fun _ => reads_bind fun _ q found => by cases found; rfl
  all_goals
    intro q found
    cases found

/-- The transcript admits a value only when it reads back. -/
theorem admitted_back {ty : Ty} {v : ty.Denote} (kind : hosted ty = Bool.true)
    (good : (evaluator% canonical) ctx ty v = Bool.true) : (Value.pack ty v).as ty = some v := by
  unfold hosted at kind
  split at kind <;> try contradiction
  case h_4 =>
    simp only [canonical_eq, Bool.and_eq_true, beq_iff_eq] at good
    simp [Value.pack, Value.as, good.1, good.2]
  all_goals simp [Value.pack, Value.as]

private theorem size_typed {name : String} {ks : List Value} {v : Value} :
    (evaluator% mapSizeAt) state name ks = .ok v →
      ∃ n, n ≤ 2 ^ 64 - 1 ∧ v = .uint (2 ^ 64 - 1) n := by
  unfold_evaluator mapSizeAt
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  repeat' split
  all_goals intro ran
  all_goals cases ran
  all_goals exact ⟨_, by omega, rfl⟩

private theorem counter_typed {root : LedgerValue} {ks : List Value} {n : Nat} :
    (evaluator% counterValueAt) ctx root ks = .ok n →
      (evaluator% canonical) ctx (.uint (2 ^ 64 - 1)) n = Bool.true := by
  unfold_evaluator counterValueAt
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  repeat' split
  all_goals intro ran
  all_goals cases ran
  simp_all

/-- An active read binds one canonical value of its type. -/
theorem act_typed {effect : Effect} {name : String} {ty : Ty}
    (sup : supported effect = Bool.true) (want : readType effect = some (name, ty))
    (modulus : ctx.modulus = Field.modulus) {out : EvalEnv × LedgerState} :
    result (act ctx env state effect) = some out →
      ∃ v, (evaluator% canonical) ctx ty v = Bool.true ∧
        out.1 = (name, Value.pack ty v) :: env := by
  cases effect
  case readCell | readMap | readPath =>
    cases want
    unfold act
    unfold_evaluator runGuardedActiveEffect
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]
    repeat' split
    all_goals intro ran
    all_goals cases ran
    all_goals exact ⟨_, by simp_all, rfl⟩
  case readRecordMap =>
    cases want
    rw [act_entry rfl]
    unfold runEffectWithEnv
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    repeat' split
    all_goals intro ran
    all_goals cases ran
    all_goals exact ⟨_, by simp_all, rfl⟩
  case memberRecordMap | memberRecordSet =>
    cases want
    rw [act_entry rfl]
    unfold runEffectWithEnv
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    repeat' split
    all_goals intro ran
    all_goals cases ran
    all_goals exact ⟨_, by simp [canonical_eq], rfl⟩
  case readMember | memberPath | mapIsEmpty =>
    cases want
    unfold act
    unfold_evaluator runGuardedActiveEffect
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]
    repeat' split
    all_goals intro ran
    all_goals cases ran
    all_goals exact ⟨_, by simp [canonical_eq], rfl⟩
  case mapSize =>
    cases want
    unfold act
    unfold_evaluator runGuardedActiveEffect
    simp only [bind, Except.bind, pure, Except.pure]
    repeat' split
    all_goals intro ran
    all_goals cases ran
    rename_i sized
    obtain ⟨n, most, rfl⟩ := size_typed sized
    have fits : n < Field.modulus := Nat.lt_of_le_of_lt most (show 2 ^ 64 - 1 < _ by decide)
    have wide : 2 ^ 64 - 1 ≤ ScalarPolicy.maxUint := by decide
    exact ⟨n, by simp [canonical_eq, modulus, most, fits, wide], rfl⟩
  case blockTimeCompare =>
    cases want
    unfold act
    unfold_evaluator runGuardedActiveEffect
    unfold_evaluator blockTimeResult
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]
    repeat' split
    all_goals intro ran
    all_goals cases ran
    rename_i bound_
    repeat' split at bound_
    all_goals cases bound_
    all_goals exact ⟨_, by simp [canonical_eq], rfl⟩
  case readContractAddress =>
    cases want
    rw [act_readContractAddress]
    intro ran
    obtain ⟨bytes, held, ran⟩ := Option.map_eq_some_iff.mp ran
    cases ran
    obtain ⟨_, _, valid⟩ := Option.bind_eq_some_iff.mp held
    rw [Option.ite_none_right_eq_some] at valid
    obtain ⟨⟨long, small⟩, valid⟩ := valid
    cases valid
    refine ⟨bytes, ?_, rfl⟩
    simp only [canonical_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
    exact ⟨long, fun b inside => Nat.le_of_lt_succ (small b inside)⟩
  case listLength =>
    cases want
    unfold act
    unfold_evaluator runGuardedActiveEffect
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]
    repeat' split
    all_goals intro ran
    all_goals cases ran
    rename_i entries _ long
    have most : entries.length ≤ 2 ^ 64 - 1 := Nat.le_of_not_gt long
    have fits : entries.length < Field.modulus :=
      Nat.lt_of_le_of_lt most (show 2 ^ 64 - 1 < _ by decide)
    have wide : 2 ^ 64 - 1 ≤ ScalarPolicy.maxUint := by decide
    exact ⟨entries.length, by simp [canonical_eq, modulus, most, fits, wide], rfl⟩
  case counterRead =>
    cases want
    unfold act
    unfold_evaluator runGuardedActiveEffect
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]
    repeat' split
    all_goals intro ran
    all_goals cases ran
    exact ⟨_, counter_typed ‹_›, rfl⟩
  case «counterLessThan» =>
    cases want
    unfold act
    unfold_evaluator runGuardedActiveEffect
    unfold_evaluator counterLessThanValue
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]
    repeat' split
    all_goals intro ran
    all_goals cases ran
    rename_i bound_
    repeat' split at bound_
    all_goals cases bound_
    exact ⟨_, by simp [canonical_eq], rfl⟩
  all_goals cases want

/-! ### Activity conditions -/

theorem advance_none (effect : Effect) :
    advance ctx env state (effect, none) = act ctx env state effect := by
  change (act ctx env state effect).bind (fun p => .ok (p.1, p.2)) = _
  cases act ctx env state effect <;> rfl

theorem advance_on {effect : Effect} (sup : supported effect = Bool.true) {c : Expr .bool}
    (value : c.eval ctx env = .ok Bool.true) :
    advance ctx env state (effect, some c) = act ctx env state effect := by
  have back (r : Except String (EvalEnv × LedgerState)) :
      (r.bind fun p => Except.ok (p.1, p.2)) = r := by cases r <;> rfl
  unfold supported at sup
  split at sup <;> try contradiction
  all_goals
    unfold advance
    unfold_evaluator runGuardedEffectStep
    simp only [Option.isSome_some, ite_true, value]
    exact back _

theorem advance_eval {effect : Effect} (sup : supported effect = Bool.true) {c : Expr .bool}
    {out : EvalEnv × LedgerState} (ran : advance ctx env state (effect, some c) = .ok out) :
    ∃ b, c.eval ctx env = .ok b := by
  cases value : c.eval ctx env with
  | ok b => exact ⟨b, rfl⟩
  | error err =>
    have : advance ctx env state (effect, some c) = .error err := by
      unfold supported at sup
      split at sup <;> try contradiction
      all_goals
        unfold advance
        unfold_evaluator runGuardedEffectStep
        simp only [Option.isSome_some, ite_true, value]
        rfl
    rw [this] at ran
    cases ran

/-- An inactive effect binds the default of its read and changes nothing. -/
theorem advance_off {effect : Effect} (sup : supported effect = Bool.true) {c : Expr .bool}
    (value : c.eval ctx env = .ok Bool.false)
    (small : ∀ name ty, readType effect = some (name, ty) → hosted ty = Bool.true) :
    advance ctx env state (effect, some c) = .ok ((match readType effect with
      | some (name, ty) => (name, Value.pack ty (defaultDenote ty)) :: env
      | none => env), state) := by
  unfold supported at sup
  split at sup <;> try contradiction
  all_goals
    unfold advance
    unfold_evaluator runGuardedEffectStep
    simp only [Option.isSome_some, ite_true, value]
    first
    | rfl
    | (have := small _ _ rfl
       unfold hosted at this
       split at this <;> first | rfl | contradiction)

/-! ### One conditional effect -/

private theorem admitted_canonical {ty : Ty} {v : ty.Denote} (kind : hosted ty = Bool.true) :
    Admitted ctx ty v ↔ (evaluator% canonical) ctx ty v = Bool.true := by
  unfold hosted at kind
  split at kind <;> first | contradiction | exact Iff.rfl

theorem read_hosted {name : String} {ty : Ty} {r : Read}
    (found : readOf steps name ty = some r) : hosted ty = Bool.true := by
  obtain ⟨_, kind, _⟩ := Option.bind_eq_some_iff.mp found
  simpa [guard] using kind

theorem seen_new {effect : Effect} {name : String} {ty : Ty} {active : _root_.Bool}
    {v : ty.Denote} (want : readType effect = some (name, ty))
    (back : (Value.pack ty v).as ty = some v) :
    seen effect active ((name, Value.pack ty v) :: env) = [⟨name, ty, v, active⟩] := by
  simp [seen, want, List.lookup_cons_self, back]

/-- What both sides of one conditional effect agree on. -/
structure SliceRan (ctx : EvalContext) (hash : Hash) (w : Witness) (decls : List StateDecl)
    (Γ : Symbols) (s : Slice) (item : Conditional) (env : EvalEnv) (state : LedgerState)
    (below : List (_root_.Bool × Node)) (xs : List Node) (after : EvalEnv) (next : LedgerState)
    (ys : List Node) (log : List Seen) : Prop where
  source : advance ctx env state item = .ok (after, next)
  encoded : encodeState decls next = some ys
  bound : Bound ctx w (s.binds ++ Γ) after
  known : Known (s.binds ++ Γ) after
  rows : ∀ step ∈ s.rows, Holds ctx hash w step
  bits : ∀ a ∈ s.bits, a.read w.native = zero ∨ a.read w.native = one
  fine : ∀ i ∈ s.items, i.1.read w.native = one → i.2.Fine w
  moved : runWhen w s.items (holding below xs state.events) = some (holding below ys next.events)
  tape : consumed w.native s.names = log.flatMap Seen.tape

private theorem bound_new (bound : Bound ctx w Γ env) {r : Read} {u : r.ty.Denote}
    (is : r.rep.Is ctx w r.ty u) :
    Bound ctx w ((r.name, (r.ty, r.rep)) :: Γ) ((r.name, Value.pack r.ty u) :: env) := by
  intro name ty rep found
  rw [List.lookup_cons] at found ⊢
  cases same : name == r.name <;> rw [same] at found
  · exact bound name ty rep found
  · cases found
    exact ⟨u, rfl, is⟩

/-- The transcript wires of a read hold its value when its condition is active. -/
private theorem read_tape {name : String} {ty : Ty} {u : ty.Denote} {g : Option String}
    {active : _root_.Bool} (carries : Carried ctx w name ty u)
    (is : g.all (fun g => w.native g = one) = active) :
    consumed w.native ((readWires name ty).map (g, ·)) = Seen.tape ⟨name, ty, u, active⟩ := by
  unfold consumed Seen.tape
  rw [List.filterMap_map]
  cases active
  · simp [Function.comp_def, is]
  · simp only [Function.comp_def, is, ite_true]
    rw [← carries.wires]
    exact congrFun List.filterMap_eq_map _

/-- An active effect runs on both sides, given its transcript value on the source side. -/
private theorem active_ran (ready : Ready ctx w steps decls Γ env state xs) {effect : Effect}
    {p : Piece} (compiled : compileEffect steps decls Γ effect = some p)
    (scene : contextual effect = Bool.true → Surrounds ctx below)
    (tried : ((∀ step ∈ steps, Holds ctx hash w step) ∧
        ((∀ s ∈ p.syms, s.Fine w) →
          ∃ m, run (p.ops w) (holding below xs state.events) = some m)) ∨
      (Coordinates ctx ∧ ∃ after next, act ctx env state effect = .ok (after, next) ∧
        ∀ e ∈ seen effect Bool.true after, Carried ctx w e.name e.ty e.value)) :
    ∃ new next ys, Ran ctx hash w decls p effect env state below xs new next ys := by
  refine effect_agrees ready scene compiled (tried.imp id ?_)
  rintro ⟨law, after, next, ran, carried⟩
  refine ⟨law, after, next, ran, fun r gets => ?_⟩
  have want := compiled_read compiled
  rw [gets] at want
  obtain ⟨v, canon, named⟩ := act_typed (compiled_supported compiled) want.1
    ready.modulus (result_some.mpr ran)
  have back := admitted_back (read_hosted want.2) canon
  dsimp only at named
  subst named
  exact ⟨v, List.lookup_cons_self,
    carried ⟨r.name, r.ty, v, Bool.true⟩ (by rw [seen_new want.1 back]; exact List.mem_cons_self)⟩

/-- The rows of a conditional read force its wire to zero while the condition is false. -/
private theorem silence_sound (defined : ∀ step ∈ steps, Defines ctx w step) {g : Operand}
    {x : String} {z : List Step} (found : silence steps g x = some z)
    {active : _root_.Bool} (is : g.read w.native = bit active)
    (tried : (∀ step ∈ steps, Holds ctx hash w step) ∨
      (active = Bool.false → w.native x = zero)) :
    (active = Bool.false → w.native x = zero) ∧
      ∀ step ∈ z, Holds ctx hash w step := by
  obtain ⟨s, one_, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨t, two_, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, checked, found⟩ := Option.bind_eq_some_iff.mp found
  cases found
  have asserted : instr (.assert (.reference t)) ∈ steps := by simpa [guard] using checked
  have picked : w.native s = if g.read w.native = one then w.native x
      else zero := defined _ (wire_mem one_) (s, .native _) (List.mem_singleton.mpr rfl)
  have equal : w.native t = bit (decide (w.native x = w.native s)) :=
    defined _ (wire_mem two_) (t, .native _) (List.mem_singleton.mpr rfl)
  have forced : active = Bool.false → w.native x = zero := by
    intro off
    rcases tried with all | given
    · have := all _ asserted
      change w.native t ≠ zero at this
      by_cases same : w.native x = w.native s
      · rw [same, picked, is, off]
        rfl
      · rw [equal, decide_eq_false same] at this
        exact absurd rfl this
    · exact given off
  refine ⟨forced, List.forall_mem_singleton.mpr ?_⟩
  change w.native t ≠ zero
  have same : w.native x = w.native s := by
    rw [picked, is]
    cases active with
    | «true» => rfl
    | «false» => exact forced rfl
  rw [equal, decide_eq_true same]
  exact zero_ne_one.symm

private theorem single_hosted {ty : Ty} (small : single ty = Bool.true) :
    hosted ty = Bool.true := by
  unfold single at small
  split at small <;> first | rfl | cases small

/-- A zero wire carries the default value. -/
private theorem blank {name : String} {ty : Ty} {u : ty.Denote} (small : single ty = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (carries : Carried ctx w name ty u) :
    w.native ("%input_" ++ name) = zero ↔ u = defaultDenote ty := by
  have wires := carries.wires
  have good := (admitted_canonical (single_hosted small)).mp carries.admitted
  have fits : (0 : Nat) < Field.modulus := by decide
  unfold single at small
  split at small <;> try contradiction
  · simp only [canonical_eq, modulus, decide_eq_true_eq] at good
    simp only [readWires, encode, List.map_cons, List.map_nil, List.cons.injEq, and_true] at wires
    rw [wires]
    exact ⟨fun h => scalar_inj good fits h, fun h => by rw [h]; rfl⟩
  · simp only [readWires, encode, List.map_cons, List.map_nil, List.cons.injEq, and_true] at wires
    rw [wires]
    cases u
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · exact ⟨fun h => absurd h zero_ne_one.symm, nofun⟩
  · simp only [canonical_eq, modulus, Bool.and_eq_true, decide_eq_true_eq] at good
    simp only [readWires, encode, List.map_cons, List.map_nil, List.cons.injEq, and_true] at wires
    rw [wires]
    exact ⟨fun h => scalar_inj good.2 fits h, fun h => by rw [h]; rfl⟩

theorem default_back {ty : Ty} (kind : hosted ty = Bool.true) :
    (Value.pack ty (defaultDenote ty)).as ty = some (defaultDenote ty) := by
  unfold hosted at kind
  split at kind <;> first | contradiction | simp [Value.pack, Value.as, defaultDenote]

/-- A conditional read keeps its name and type. -/
theorem quiet_same {g : Operand} {r : Read} {got : Option Read} {z : List Step}
    (found : quiet steps g (some r) = some (got, z)) : ∃ rep, got = some { r with rep := rep } := by
  unfold quiet at found
  split at found <;> cases ‹some r = _›
  split at found
  · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp found
    cases eq
    exact ⟨_, rfl⟩
  · split at found <;> try contradiction
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    exact ⟨_, rfl⟩

private theorem select_read (defined : ∀ step ∈ steps, Defines ctx w step) {g a : Operand}
    {d : String} (found : wire steps (fun d => instr (.select g a (.immediate zero) d)) = some d) :
    w.native d = if g.read w.native = one then a.read w.native else zero :=
  defined _ (wire_mem found) (d, .native _) (List.mem_singleton.mpr rfl)

private theorem bytes_is {hi lo a b : Operand} {ty : Ty} {v : ty.Denote}
    (is : (Rep.bytes hi lo).Is ctx w ty v) : ty = .bytes 32 ∧
      (a.read w.native = hi.read w.native → b.read w.native = lo.read w.native →
        (Rep.bytes a b).Is ctx w ty v) := by
  unfold Rep.Is at is
  split at is <;> try contradiction
  cases ‹Rep.bytes hi lo = _›
  exact ⟨rfl, fun left right => ⟨is.1, left.trans is.2.1, right.trans is.2.2⟩⟩

/-- An active read holds its value on the wires that later expressions use. -/
private theorem quiet_on (defined : ∀ step ∈ steps, Defines ctx w step) {g : Operand}
    (on : g.read w.native = one) {r : Read} {got : Option Read} {z : List Step}
    (found : quiet steps g (some r) = some (got, z)) {u : r.ty.Denote}
    (is : r.rep.Is ctx w r.ty u) : ∃ rep, got = some { r with rep := rep } ∧
      rep.Is ctx w r.ty u ∧ ∀ step ∈ z, Holds ctx hash w step := by
  unfold quiet at found
  split at found <;> cases ‹some r = _›
  split at found
  · obtain ⟨_, zeroed, eq⟩ := Option.map_eq_some_iff.mp found
    cases eq
    exact ⟨_, rfl, is, (silence_sound (active := Bool.true) defined zeroed on (.inr nofun)).2⟩
  · split at found <;> try contradiction
    rename_i hi lo shape
    obtain ⟨a, one_, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨b, two, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    refine ⟨_, rfl, ?_, List.forall_mem_nil _⟩
    rw [shape] at is
    have left := (select_read defined one_).trans (ite_eq_left on)
    have right := (select_read defined two).trans (ite_eq_left on)
    exact (bytes_is is).2 left right

private theorem bytes_default {a b : Operand} {ty : Ty} (kind : ty = .bytes 32)
    (left : a.read w.native = zero) (right : b.read w.native = zero) :
    (Rep.bytes a b).Is ctx w ty (defaultDenote ty) := by
  subst kind
  exact ⟨⟨rfl, by simp [defaultDenote]⟩, left, right⟩

/-- An inactive read holds the default value on the wires that later expressions use, and its
rows accept whatever its transcript wires hold. -/
private theorem quiet_off (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) {g : Operand} (off : g.read w.native = zero)
    {r : Read} {got : Option Read} {z : List Step} (located : readOf steps r.name r.ty = some r)
    (found : quiet steps g (some r) = some (got, z))
    (given : (∀ step ∈ steps, Holds ctx hash w step) ∨
      Carried ctx w r.name r.ty (defaultDenote r.ty)) :
    ∃ rep u, got = some { r with rep := rep } ∧ r.Has ctx hash w u ∧
      rep.Is ctx w r.ty (defaultDenote r.ty) ∧ ∀ step ∈ z, Holds ctx hash w step := by
  obtain ⟨_, _, _, _, kind, u, has⟩ := readOf_sound (hash := hash) modulus defined located
    (given.imp id fun carries => ⟨_, carries⟩)
  unfold quiet at found
  split at found <;> cases ‹some r = _›
  split at found
  · rename_i small
    obtain ⟨_, zeroed, eq⟩ := Option.map_eq_some_iff.mp found
    cases eq
    have quieted := silence_sound (hash := hash) (active := Bool.false) defined zeroed off
      (given.imp id fun carries _ => (blank small modulus carries).mpr rfl)
    cases (blank small modulus has.carries).mp (quieted.1 rfl)
    exact ⟨_, _, rfl, has, has.is, quieted.2⟩
  · split at found <;> try contradiction
    rename_i hi lo shape
    obtain ⟨a, one_, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨b, two, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    refine ⟨_, u, rfl, has, ?_, List.forall_mem_nil _⟩
    have is := has.is
    rw [shape] at is
    have inactive : ¬ g.read w.native = one := off ▸ zero_ne_one
    have left := (select_read defined one_).trans (ite_eq_right inactive)
    have right := (select_read defined two).trans (ite_eq_right inactive)
    exact bytes_default (bytes_is (a := hi) (b := lo) is).1 left right


theorem guarded_fine {g : Operand} {syms : List Sym} (fine : ∀ s ∈ syms, s.Fine w) :
    ∀ i ∈ syms.map (g, ·), i.1.read w.native = one → i.2.Fine w := by
  intro i inside _
  obtain ⟨s, there, rfl⟩ := List.mem_map.mp inside
  exact fine s there

/-- A selection of a Boolean operand is a bit on both sides of the condition. -/
private theorem flags_sound (defined : ∀ step ∈ steps, Defines ctx w step) {g : Operand}
    {syms : List Sym} (fine : g.read w.native = one → ∀ s ∈ syms, s.Fine w) :
    ∀ a ∈ flags steps g syms, a.read w.native = zero ∨ a.read w.native = one := by
  intro a inside
  obtain ⟨step, there, found⟩ := List.mem_filterMap.mp inside
  split at found <;> try contradiction
  rename_i c yes no d
  rw [Option.ite_none_right_eq_some] at found
  obtain ⟨⟨rfl, rfl, s, one_, p, two, flag, rfl⟩, found⟩ := found
  cases found
  have value : w.native d = if c.read w.native = one then p.wire.read w.native else zero :=
    defined _ there (d, .native _) (List.mem_singleton.mpr rfl)
  change w.native d = zero ∨ w.native d = one
  rw [value]
  split
  · exact (fine ‹_› s one_).1 p two flag
  · exact .inl rfl

private theorem plain_agrees (ready : Ready ctx w steps decls Γ env state xs) {effect : Effect}
    {s : Slice} (compiled : compileItem steps decls Γ (effect, none) = some s)
    (scene : contextual effect = Bool.true → Surrounds ctx below)
    (tried : ((∀ step ∈ steps, Holds ctx hash w step) ∧
        ((∀ i ∈ s.items, i.1.read w.native = one → i.2.Fine w) →
          ∃ m, runWhen w s.items (holding below xs state.events) = some m)) ∨
      (Coordinates ctx ∧ ∃ after next, advance ctx env state (effect, none) = .ok (after, next) ∧
        ∀ e ∈ seen effect Bool.true after, Carried ctx w e.name e.ty e.value)) :
    ∃ after next ys, SliceRan ctx hash w decls Γ s (effect, none) env state below xs after next
      ys (seen effect Bool.true after) := by
  obtain ⟨p, piece, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  have always : (Operand.immediate one).read w.native = one := rfl
  rw [advance_none] at tried
  obtain ⟨new, next, ys, ran⟩ := active_ran ready piece scene (tried.imp_left fun h =>
    ⟨h.1, fun fine =>
      let ⟨m, went⟩ := h.2 (guarded_fine fine)
      ⟨m, by rwa [runWhen_guard, ite_eq_left always] at went⟩⟩)
  have want := compiled_read piece
  have fresh := ran.fresh
  have fine := guarded_fine (g := .immediate one) ran.fine
  have moved : runWhen w (p.syms.map (Operand.immediate one, ·)) (holding below xs state.events) =
      some (holding below ys next.events) := by
    rw [runWhen_guard, ite_eq_left always]
    exact ran.moved
  have source := (advance_none (env := env) (state := state) effect).trans ran.source
  obtain ⟨gets, used, syms⟩ := p
  cases gets with
  | none =>
    cases show new = [] from fresh
    exact ⟨env, next, ys, source, ran.encoded, ready.bound, ready.known,
      by simpa [readRows] using ran.rows, by simpa [readBits] using ran.bits, fine, moved, by
        simp [seen, show readType effect = none from want, Slice.names, fieldNames, consumed]⟩
  | some r =>
    obtain ⟨u, rfl, has⟩ := fresh
    have kind := read_hosted want.2
    have back := admitted_back kind ((admitted_canonical kind).mp has.carries.admitted)
    refine ⟨_, next, ys, source, ran.encoded, bound_new ready.bound has.is, ready.known.cons,
      List.forall_mem_append.mpr ⟨ran.rows, has.rows⟩,
      List.forall_mem_append.mpr ⟨ran.bits, has.bits⟩, fine, moved, ?_⟩
    change consumed w.native ((readWires r.name r.ty).map (none, ·)) =
      (seen effect Bool.true ((r.name, Value.pack r.ty u) :: env)).flatMap Seen.tape
    rw [seen_new want.1 back, List.flatMap_singleton]
    exact read_tape has.carries rfl

private theorem guarded_agrees (ready : Ready ctx w steps decls Γ env state xs) {effect : Effect}
    {c : Expr .bool} {s : Slice} (compiled : compileItem steps decls Γ (effect, some c) = some s)
    (scene : contextual effect = Bool.true → Surrounds ctx below)
    (tried : ((∀ step ∈ steps, Holds ctx hash w step) ∧
        ((∀ i ∈ s.items, i.1.read w.native = one → i.2.Fine w) →
          ∃ m, runWhen w s.items (holding below xs state.events) = some m)) ∨
      (Coordinates ctx ∧ ∃ after next, advance ctx env state (effect, some c) = .ok (after, next) ∧
        ∀ e ∈ seen effect (activeIn ctx env (some c)) after,
          Carried ctx w e.name e.ty e.value)) :
    ∃ after next ys, SliceRan ctx hash w decls Γ s (effect, some c) env state below xs after next
      ys (seen effect (activeIn ctx env (some c)) after) := by
  obtain ⟨⟨rep, rows, bits⟩, located, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  dsimp only at compiled
  split at compiled <;> try contradiction
  rename_i g
  obtain ⟨p, piece, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨⟨got, z⟩, zeroed, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  have sup := gateAll_supported (compiled_supported piece)
  obtain ⟨b, value, is, ok⟩ := locate_sound (hash := hash) ready.modulus ready.defined located
    ready.bound (tried.imp And.left fun ⟨law, _, _, ran, _⟩ => ⟨law, advance_eval sup ran⟩)
  have is : w.native g = bit b := is
  have active : activeIn ctx env (some c) = b := by
    change (result (c.eval ctx env) == some Bool.true) = b
    rw [value]
    cases b <;> rfl
  have present : (some g).all (fun g => w.native g = one) = b := by
    rw [Option.all_some, is]
    cases b
    · exact decide_eq_false zero_ne_one
    · exact decide_eq_true rfl
  have flag : ∀ a ∈ Operand.reference g :: bits,
      a.read w.native = zero ∨ a.read w.native = one := by
    refine List.forall_mem_cons.mpr ⟨?_, ok.bits⟩
    change w.native g = zero ∨ w.native g = one
    rw [is]
    cases b
    · exact .inl rfl
    · exact .inr rfl
  have want := compiled_read piece
  rw [gateAll_reads] at want
  rw [active] at tried
  cases b with
  | «true» =>
    have on : Operand.read w.native (.reference g) = one := is
    have same := gateAll_act (env := env) (state := state) ready.modulus value effect
    rw [advance_on sup value, ← same, ← seen_gate c] at tried
    obtain ⟨new, next, ys, ran⟩ := active_ran ready piece
      (gateAll_contextual c effect ▸ scene) (tried.imp_left fun h =>
      ⟨h.1, fun fine =>
        let ⟨m, went⟩ := h.2 (guarded_fine fine)
        ⟨m, by rwa [runWhen_guard, ite_eq_left on] at went⟩⟩)
    have source := (advance_on sup value).trans (same.symm.trans ran.source)
    have fine := guarded_fine (g := .reference g) ran.fine
    have moved : runWhen w (p.syms.map (Operand.reference g, ·))
        (holding below xs state.events) = some (holding below ys next.events) := by
      rw [runWhen_guard, ite_eq_left on]
      exact ran.moved
    have kept := harmless_used (k := p.used) (i := idle steps Γ c effect)
    have rows := List.forall_mem_append.mpr
      ⟨ok.rows, fun step inside => ran.rows step (kept.1 step inside)⟩
    have flags := List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr
      ⟨flag, fun a inside => ran.bits a (kept.2 a inside)⟩,
      flags_sound (g := .reference g) ready.defined fun _ => ran.fine⟩
    have fresh := ran.fresh
    obtain ⟨gets, used, syms⟩ := p
    cases gets with
    | none =>
      cases show new = [] from fresh
      cases zeroed
      exact ⟨env, next, ys, source, ran.encoded, ready.bound, ready.known,
        by simpa [readRows] using rows, by simpa [readBits] using flags, fine, moved, by
          simp [seen, show readType effect = none from want, Slice.names, fieldNames, consumed]⟩
    | some r =>
      obtain ⟨u, rfl, has⟩ := fresh
      have kind := read_hosted want.2
      have back := admitted_back kind ((admitted_canonical kind).mp has.carries.admitted)
      obtain ⟨rep, rfl, is', quieted⟩ := quiet_on (hash := hash) ready.defined on zeroed has.is
      refine ⟨_, next, ys, source, ran.encoded,
        bound_new (r := { r with rep := rep }) ready.bound is', ready.known.cons,
        List.forall_mem_append.mpr ⟨rows, List.forall_mem_append.mpr ⟨has.rows, quieted⟩⟩,
        List.forall_mem_append.mpr ⟨flags, has.bits⟩, fine, moved, ?_⟩
      change consumed w.native ((readWires r.name r.ty).map (some g, ·)) =
        (seen effect (activeIn ctx env (some c))
          ((r.name, Value.pack r.ty u) :: env)).flatMap Seen.tape
      rw [seen_new want.1 back, List.flatMap_singleton, active]
      exact read_tape has.carries present
  | «false» =>
    have zeroed_ : Operand.read w.native (.reference g) = zero := is
    have off : ¬ Operand.read w.native (.reference g) = one := zeroed_ ▸ zero_ne_one
    have fine : ∀ i ∈ p.syms.map (Operand.reference g, ·), i.1.read w.native = one →
        i.2.Fine w := by
      intro i inside on
      obtain ⟨s, there, rfl⟩ := List.mem_map.mp inside
      exact absurd on off
    have moved : runWhen w (p.syms.map (Operand.reference g, ·))
        (holding below xs state.events) = some (holding below xs state.events) := by
      rw [runWhen_guard, ite_eq_right off]
    have idled := idle_sound (hash := hash) ready.modulus ready.defined
      (tried.imp And.left And.left) value ready.bound effect
    have kept := harmless_idle (k := p.used) (i := idle steps Γ c effect)
    have rows := List.forall_mem_append.mpr
      ⟨ok.rows, fun step inside => idled.1 step (kept.1 step inside)⟩
    have flags := List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr
      ⟨flag, fun a inside => idled.2 a (kept.2 a inside)⟩,
      flags_sound (g := .reference g) (syms := p.syms) ready.defined fun on => absurd on off⟩
    obtain ⟨gets, used, syms⟩ := p
    cases gets with
    | none =>
      have want : readType effect = none := want
      cases zeroed
      have source := advance_off (env := env) (state := state) sup value (by simp [want])
      rw [want] at source
      exact ⟨env, state, xs, source, ready.encoded, ready.bound, ready.known,
        by simpa [readRows] using rows, by simpa [readBits] using flags, fine, moved, by
          simp [seen, want, Slice.names, fieldNames, consumed]⟩
    | some r =>
      obtain ⟨want, located⟩ := want
      have kind := read_hosted located
      have source := advance_off (env := env) (state := state) sup value (by
        intro name ty eq
        cases want.symm.trans eq
        exact kind)
      rw [want] at source
      dsimp only at source
      have back := default_back kind
      obtain ⟨rep, u, rfl, has, is', quieted⟩ := quiet_off (hash := hash) ready.modulus
        ready.defined zeroed_ located zeroed (by
          refine tried.imp And.left ?_
          rintro ⟨_, after, next, ran, carried⟩
          cases Except.ok.inj (ran.symm.trans source)
          exact carried ⟨r.name, r.ty, _, Bool.false⟩ (by
            rw [seen_new want back]; exact List.mem_cons_self))
      refine ⟨_, state, xs, source, ready.encoded,
        bound_new (r := { r with rep := rep }) ready.bound is', ready.known.cons,
        List.forall_mem_append.mpr ⟨rows, List.forall_mem_append.mpr ⟨has.rows, quieted⟩⟩,
        List.forall_mem_append.mpr ⟨flags, has.bits⟩, fine, moved, ?_⟩
      change consumed w.native ((readWires r.name r.ty).map (some g, ·)) =
        (seen effect (activeIn ctx env (some c))
          ((r.name, Value.pack r.ty (defaultDenote r.ty)) :: env)).flatMap Seen.tape
      rw [seen_new want back, List.flatMap_singleton, active]
      unfold consumed Seen.tape
      rw [List.filterMap_map]
      simp [Function.comp_def, present]

theorem item_agrees (ready : Ready ctx w steps decls Γ env state xs) {item : Conditional}
    {s : Slice} (compiled : compileItem steps decls Γ item = some s)
    (scene : contextual item.1 = Bool.true → Surrounds ctx below)
    (tried : ((∀ step ∈ steps, Holds ctx hash w step) ∧
        ((∀ i ∈ s.items, i.1.read w.native = one → i.2.Fine w) →
          ∃ m, runWhen w s.items (holding below xs state.events) = some m)) ∨
      (Coordinates ctx ∧ ∃ after next, advance ctx env state item = .ok (after, next) ∧
        ∀ e ∈ seen item.1 (activeIn ctx env item.2) after,
          Carried ctx w e.name e.ty e.value)) :
    ∃ after next ys, SliceRan ctx hash w decls Γ s item env state below xs after next ys
      (seen item.1 (activeIn ctx env item.2) after) := by
  obtain ⟨effect, condition⟩ := item
  cases condition with
  | none => exact plain_agrees ready compiled scene tried
  | some c => exact guarded_agrees ready compiled scene tried

theorem closed_op {a : Operand} (off : a.read w.native = zero) (s : Sym) :
    (closed a s).op w = s.op w := by
  cases s <;> try rfl
  rename_i cached c
  simp only [closed]
  split
  · rename_i same
    subst same
    simp [Sym.op, SymCell.read, bitSym, Part.read, off]
    rfl
  · rfl

theorem closed_fine {a : Operand} {s : Sym} (fine : s.Fine w) : (closed a s).Fine w := by
  cases s <;> try exact fine
  rename_i cached c
  simp only [closed]
  split
  · exact popeq_fine (by simp [lit, Part.Fine])
  · exact fine

theorem closed_run {a : Operand} (off : a.read w.native = zero) (syms : List Sym) (m : Machine) :
    runWhen w ((syms.map (closed a)).map (.immediate one, ·)) m = run (syms.map (·.op w)) m := by
  rw [runWhen_guard, ite_eq_left (show (Operand.immediate one).read w.native = one from rfl),
    List.map_map]
  congr 1
  exact List.map_congr_left fun s _ => closed_op off s

theorem require_syms {e : Expr .bool} {q : Piece}
    (compiled : compileEffect steps decls Γ (.require e) = some q) : q.syms = [] := by
  obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  rfl

/-- The hidden read has one transcript wire and no name for later expressions. -/
theorem absent_slice {hidden name : String} {keyTy : Ty} {key : Expr keyTy} {s : Slice}
    (compiled : compileAbsent steps decls Γ hidden name key = some s) :
    s.binds = [] ∧ s.names = (readWires hidden .bool).map (none, ·) := by
  obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  dsimp only at compiled
  split at compiled <;> try contradiction
  obtain ⟨p, piece, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨r, gets, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  have want := compiled_read piece
  rw [gets] at want
  obtain ⟨name, _, _, _, _⟩ := r
  cases want.1
  exact ⟨rfl, rfl⟩

/-- An absent key on both sides. The hidden read binds nothing. -/
theorem absent_agrees (ready : Ready ctx w steps decls Γ env state xs) {hidden : String}
    {keyTy : Ty} {key : Expr keyTy} {s : Slice}
    (compiled : compileAbsent steps decls Γ hidden name key = some s)
    (tried : ((∀ step ∈ steps, Holds ctx hash w step) ∧
        ((∀ i ∈ s.items, i.1.read w.native = one → i.2.Fine w) →
          ∃ m, runWhen w s.items (holding below xs state.events) = some m)) ∨
      (Coordinates ctx ∧ (∃ after, act ctx env state (.requireAbsent name keyTy key) = .ok after) ∧
        Carried ctx w hidden .bool Bool.false)) :
    act ctx env state (.requireAbsent name keyTy key) = .ok (env, state) ∧
      (∀ step ∈ s.rows, Holds ctx hash w step) ∧
      (∀ a ∈ s.bits, a.read w.native = zero ∨ a.read w.native = one) ∧
      (∀ i ∈ s.items, i.1.read w.native = one → i.2.Fine w) ∧
      runWhen w s.items (holding below xs state.events) = some (holding below xs state.events) ∧
      consumed w.native s.names = (missing hidden).tape := by
  obtain ⟨⟨_, d, _⟩, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  dsimp only at compiled
  split at compiled <;> try contradiction
  rename_i ty _
  obtain ⟨p, piece, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨r, gets, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨a, operand, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨q, needs, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  have want := compiled_read piece
  rw [gets] at want
  obtain ⟨want, located⟩ := want
  obtain ⟨label, _, rep, rows, bits⟩ := r
  cases want
  obtain ⟨_, _, _, same, kind, u, has⟩ := readOf_sound (hash := hash) ready.modulus ready.defined
    located (tried.imp And.left fun ⟨_, _, carries⟩ => ⟨_, carries⟩)
  cases same
  cases operand_some operand
  have at_ : a.read w.native = bit u := has.is
  have onward : Ready ctx w steps decls ((label, (.bool, .field a)) :: Γ)
      ((label, .bool u) :: env) state xs :=
    { ready with bound := bound_new ready.bound has.is, known := ready.known.cons }
  have value : (Expr.eq (.ref label : Expr .bool) (.bool Bool.false)).eval ctx
      ((label, .bool u) :: env) = .ok (u == Bool.false) := by
    have look : (Expr.ref label : Expr .bool).eval ctx ((label, .bool u) :: env) = .ok u := by
      simp [Expr.eval, Value.as, canonical_eq, pure, Except.pure]
    simp only [Expr.eval, bind, Except.bind] at look ⊢
    simp only [look]
    cases u <;> rfl
  have needed := act_require (state := state) value
  obtain ⟨_, _, _, demand⟩ := active_ran (hash := hash) (below := below) onward needs nofun (by
    refine tried.imp (fun h => ⟨h.1, fun _ => ⟨holding below xs state.events, ?_⟩⟩)
      fun ⟨law, _, carries⟩ => ⟨law, (label, .bool u) :: env, state, result_some.mp ?_, ?_⟩
    · rw [Piece.ops, require_syms needs]; rfl
    · rw [needed, carries_unique ready.modulus kind has.carries carries]
      rfl
    · simp [seen, readType])
  have none_ : u = Bool.false := by
    have ran := result_some.mpr demand.source
    rw [needed] at ran
    cases u
    · rfl
    · cases ran
  subst none_
  have off : a.read w.native = zero := at_
  obtain ⟨b, member_, absent_⟩ := absent_member (hash := hash) ready piece
    (tried.imp And.left fun ⟨law, ⟨_, ran⟩, _⟩ => ⟨law, ran_requireAbsent ran⟩)
  obtain ⟨new, next, ys, ran⟩ := active_ran (hash := hash) (below := below) ready piece nofun (by
    refine tried.imp (fun ⟨all, run_⟩ => ⟨all, fun fine => ?_⟩) fun ⟨law, ⟨_, went⟩, carries⟩ => ?_
    · obtain ⟨m, went⟩ := run_ (guarded_fine (List.forall_mem_map.mpr fun s inside =>
        closed_fine (fine s inside)))
      exact ⟨m, (closed_run off ..).symm.trans went⟩
    · have went := result_some.mpr went
      rw [absent_] at went
      cases b
      · exact ⟨law, _, _, member_, by simpa [seen, readType, Value.as] using carries⟩
      · cases went)
  have fresh := ran.fresh
  rw [gets] at fresh
  obtain ⟨v, rfl, has'⟩ := fresh
  cases carries_unique ready.modulus kind has'.carries has.carries
  cases Except.ok.inj (member_.symm.trans ran.source)
  cases Option.some.inj (ready.encoded.symm.trans ran.encoded)
  refine ⟨result_some.mp absent_, ?_, ?_, ?_, (closed_run off ..).trans ran.moved, ?_⟩
  · exact List.forall_mem_append.mpr
      ⟨List.forall_mem_append.mpr ⟨ran.rows, has.rows⟩, demand.rows⟩
  · exact List.forall_mem_append.mpr
      ⟨List.forall_mem_append.mpr ⟨ran.bits, has.bits⟩, demand.bits⟩
  · exact guarded_fine (List.forall_mem_map.mpr fun s inside => closed_fine (ran.fine s inside))
  · exact read_tape has.carries rfl

/-! ### Record reads -/

theorem fields_on {effect : Effect} (binds : bindsAll effect = some fields) {c : Expr .bool}
    (value : c.eval ctx env = .ok Bool.true) :
    advance ctx env state (effect, some c) = act ctx env state effect := by
  have back (r : Except String (EvalEnv × LedgerState)) :
      (r.bind fun p => Except.ok (p.1, p.2)) = r := by cases r <;> rfl
  unfold bindsAll at binds
  split at binds <;> try contradiction
  all_goals
    unfold advance
    unfold_evaluator runGuardedEffectStep
    simp only [Option.isSome_some, ite_true, value]
    exact back _

theorem fields_eval {effect : Effect} (binds : bindsAll effect = some fields) {c : Expr .bool}
    {out : EvalEnv × LedgerState} (ran : advance ctx env state (effect, some c) = .ok out) :
    ∃ b, c.eval ctx env = .ok b := by
  cases value : c.eval ctx env with
  | ok b => exact ⟨b, rfl⟩
  | error err =>
    have : advance ctx env state (effect, some c) = .error err := by
      unfold bindsAll at binds
      split at binds <;> try contradiction
      all_goals
        unfold advance
        unfold_evaluator runGuardedEffectStep
        simp only [Option.isSome_some, ite_true, value]
        rfl
    rw [this] at ran
    cases ran

/-- What an inactive record read binds. -/
def blanks (fields : List (String × Ty)) : List Seen :=
  fields.map fun (name, ty) => ⟨name, ty, defaultDenote ty, Bool.false⟩

private theorem blanks_bound (kinds : ∀ field ∈ fields, hosted field.2 = Bool.true) :
    (evaluator% defaultBindings) fields = .ok ((blanks fields).map Seen.entry) := by
  unfold_evaluator defaultBindings
  induction fields with
  | nil => rfl
  | cons field rest ih =>
    obtain ⟨name, ty⟩ := field
    obtain ⟨kind, kinds⟩ := List.forall_mem_cons.mp kinds
    replace kind : hosted ty = Bool.true := kind
    have here : defaultValue ty = .ok (Value.pack ty (defaultDenote ty)) := by
      unfold hosted at kind
      split at kind <;> first | rfl | contradiction
    rw [List.mapM_cons, ih kinds]
    dsimp only
    rw [here]
    rfl

theorem fields_off {effect : Effect} (binds : bindsAll effect = some fields) {c : Expr .bool}
    (value : c.eval ctx env = .ok Bool.false)
    (kinds : ∀ field ∈ fields, hosted field.2 = Bool.true) :
    advance ctx env state (effect, some c) =
      .ok (env ++ (blanks fields).map Seen.entry, state) := by
  have blank_ := blanks_bound kinds
  unfold bindsAll at binds
  split at binds <;> cases binds
  all_goals
    unfold advance
    unfold_evaluator runGuardedEffectStep
    simp only [Option.isSome_some, ite_true, value, blank_]
    rfl

/-- The located reads have the names and types of the fields. -/
theorem gather_reads {effect : Effect} {b : Bundle}
    (compiled : compileGather steps decls Γ effect = some b) :
    bindsAll effect = some (b.gets.map Read.field) ∧
      ∀ r ∈ b.gets, readOf steps r.name r.ty = some r := by
  have all {fields : List (String × Ty)} {gets : List Read} {whole : SymCell}
      (found : readAll steps fields = some (gets, whole)) : fields = gets.map Read.field ∧
        ∀ r ∈ gets, readOf steps r.name r.ty = some r := by
    induction fields generalizing gets whole with
    | nil => cases found; exact ⟨rfl, nofun⟩
    | cons field rest ih =>
      obtain ⟨r, one, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨⟨rs, d⟩, others, found⟩ := Option.bind_eq_some_iff.mp found
      cases found
      obtain ⟨names, reads⟩ := ih others
      have named : r.field = field := by
        obtain ⟨_, _, one⟩ := Option.bind_eq_some_iff.mp one
        obtain ⟨_, _, one⟩ := Option.bind_eq_some_iff.mp one
        cases one
        rfl
      subst named
      exact ⟨by rw [List.map_cons, ← names], List.forall_mem_cons.mpr ⟨one, reads⟩⟩
  have record {name : String} {used : Cells} {type : Types.CompositeType}
      {fields : List (String × Ty)} (found : gatherRecord steps decls name used type fields =
        some b) : fields = b.gets.map Read.field ∧
          ∀ r ∈ b.gets, readOf steps r.name r.ty = some r := by
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
    dsimp only at found
    split at found <;> try contradiction
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, reads, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    exact all reads
  cases effect
  case readCompositePath | readRecordMapComposite =>
    obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    exact ⟨congrArg some (record compiled).1, (record compiled).2⟩
  case listHead =>
    obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨_, reads, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    exact ⟨congrArg some (all reads).1, (all reads).2⟩
  all_goals cases compiled

/-- New fields are found behind the earlier bindings. -/
theorem seenAll_log {log : List Seen} {active : _root_.Bool}
    (fresh : ∀ e ∈ log, env.lookup e.name = none) (distinct : (log.map (·.name)).Nodup)
    (back : ∀ e ∈ log, e.packed.as e.ty = some e.value) :
    seenAll (log.map Seen.field) active (env ++ log.map Seen.entry) =
      log.map fun e => { e with active } := by
  induction log generalizing env with
  | nil => rfl
  | cons e log ih =>
    obtain ⟨first, fresh⟩ := List.forall_mem_cons.mp fresh
    obtain ⟨here, back⟩ := List.forall_mem_cons.mp back
    rw [List.map_cons, List.nodup_cons] at distinct
    have rest := ih (env := env ++ [e.entry]) (fun o inside => by
      rw [List.lookup_append, fresh o inside, List.lookup_cons, beq_eq_false_iff_ne.mpr]
      · rfl
      · intro eq
        have eq : o.name = e.name := eq
        exact distinct.1 (eq ▸ List.mem_map_of_mem (f := (·.name)) inside)) distinct.2 back
    rw [List.append_assoc, List.singleton_append] at rest
    unfold seenAll at rest ⊢
    rw [List.map_cons, List.map_cons, List.map_cons, List.flatMap_cons, rest]
    have at_ : (env ++ e.entry :: log.map Seen.entry).lookup e.name = some e.packed := by
      rw [List.lookup_append, first]
      exact List.lookup_cons_self
    simp only [Seen.field, at_, Option.bind_some, here, List.singleton_append]

/-- The wires that later expressions use hold the values of a record read. -/
inductive Shown (ctx : EvalContext) (w : Witness) : List Read → List Seen → Prop
  | nil : Shown ctx w [] []
  | cons {r : Read} {rs : List Read} {log : List Seen} {u : r.ty.Denote} {active : _root_.Bool}
      (is : r.rep.Is ctx w r.ty u) (more : Shown ctx w rs log) :
      Shown ctx w (r :: rs) (⟨r.name, r.ty, u, active⟩ :: log)

private theorem held_shown {gets : List Read} {log : List Seen}
    (held : Held ctx hash w gets log) : Shown ctx w gets log := by
  induction held with
  | nil => exact .nil
  | cons _ has _ ih => exact .cons has.is ih

/-- Fields with located reads have known names. -/
theorem fields_known (known : Known Γ env) {gets : List Read} {log : List Seen}
    (names : log.map Seen.field = gets.map Read.field) :
    Known (gets.map Read.symbol ++ Γ) (env ++ log.map Seen.entry) := by
  have same : (log.map Seen.entry).map Prod.fst = (gets.map Read.symbol).map Prod.fst := by
    have := congrArg (List.map Prod.fst) names
    simpa [List.map_map, Function.comp_def, Seen.field, Seen.entry, Read.field, Read.symbol]
      using this
  intro n none_
  rw [List.lookup_append] at none_ ⊢
  obtain ⟨one, two⟩ := Option.or_eq_none_iff.mp none_
  exact Option.or_eq_none_iff.mpr
    ⟨known n two, lookup_missing.mpr (same ▸ lookup_missing.mp one)⟩

private theorem shown_fields {gets : List Read} {log : List Seen}
    (shown : Shown ctx w gets log) : log.map Seen.field = gets.map Read.field := by
  induction shown with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons, List.map_cons, ih]; rfl

private theorem fields_bound (ready : Bound ctx w Γ env) (known : Known Γ env)
    {gets : List Read} {log : List Seen} (shown : Shown ctx w gets log)
    (fresh : ∀ r ∈ gets, Γ.lookup r.name = none) :
    Bound ctx w (gets.map Read.symbol ++ Γ) (env ++ log.map Seen.entry) ∧
      Known (gets.map Read.symbol ++ Γ) (env ++ log.map Seen.entry) := by
  have there {n : String} {ty : Ty} {rep : Rep}
      (found : (gets.map Read.symbol).lookup n = some (ty, rep)) :
      env.lookup n = none ∧ ∃ v, (log.map Seen.entry).lookup n = some (Value.pack ty v) ∧
        rep.Is ctx w ty v := by
    induction shown with
    | nil => cases found
    | cons is _ ih =>
      rename_i r _ _ u _ _
      obtain ⟨first, rest⟩ := List.forall_mem_cons.mp fresh
      simp only [List.map_cons, List.lookup_cons, Read.symbol, Seen.entry] at found ⊢
      cases same : n == r.name <;> simp only [same] at found ⊢
      · exact ih rest found
      · cases found
        cases beq_iff_eq.mp same
        exact ⟨known _ first, u, rfl, is⟩
  refine ⟨?_, fields_known known (shown_fields shown)⟩
  intro n ty rep found
  rw [List.lookup_append] at found ⊢
  cases first : (gets.map Read.symbol).lookup n with
  | some s =>
    rw [first] at found
    cases found
    obtain ⟨none_, v, at_, is⟩ := there first
    exact ⟨v, by rw [none_, at_]; rfl, is⟩
  | none =>
    rw [first] at found
    obtain ⟨v, at_, is⟩ := ready n ty rep found
    exact ⟨v, by rw [at_]; rfl, is⟩

private theorem held_facts {gets : List Read} {log : List Seen}
    (held : Held ctx hash w gets log) : log.map Seen.field = gets.map Read.field ∧
      (∀ step ∈ gets.flatMap (·.rows), Holds ctx hash w step) ∧
      (∀ a ∈ gets.flatMap (·.bits), a.read w.native = zero ∨ a.read w.native = one) ∧
      ∀ e ∈ log, Carried ctx w e.name e.ty e.value ∧ hosted e.ty = Bool.true := by
  induction held with
  | nil => exact ⟨rfl, nofun, nofun, nofun⟩
  | cons kind has _ ih =>
    obtain ⟨names, rows, bits, all⟩ := ih
    refine ⟨by rw [List.map_cons, names]; rfl, ?_, ?_,
      List.forall_mem_cons.mpr ⟨⟨has.carries, kind⟩, all⟩⟩
    · rw [List.flatMap_cons]
      exact List.forall_mem_append.mpr ⟨has.rows, rows⟩
    · rw [List.flatMap_cons]
      exact List.forall_mem_append.mpr ⟨has.bits, bits⟩

/-- The transcript wires of the fields hold the logged values when the condition is active. -/
private theorem fields_tape {log : List Seen} {g : Option String} {active : _root_.Bool}
    (carried : active = Bool.true → ∀ e ∈ log, Carried ctx w e.name e.ty e.value)
    (same : ∀ e ∈ log, e.active = active) (is : g.all (fun g => w.native g = one) = active) :
    consumed w.native (fieldNames g (log.map Seen.field)) = log.flatMap Seen.tape := by
  induction log with
  | nil => rfl
  | cons e log ih =>
    obtain ⟨here, same⟩ := List.forall_mem_cons.mp same
    have rest := ih (fun on o inside => carried on o (List.mem_cons_of_mem _ inside)) same
    unfold fieldNames at rest ⊢
    unfold consumed at rest ⊢
    rw [List.map_cons, List.flatMap_cons, List.filterMap_append, rest, List.flatMap_cons]
    congr 1
    obtain ⟨name, ty, u, on⟩ := e
    cases here
    cases on with
    | «true» => exact read_tape (carried rfl _ List.mem_cons_self) is
    | «false» =>
      dsimp only [Seen.field]
      rw [List.filterMap_map]
      simp [Function.comp_def, is, Seen.tape]

private theorem quietAll_on (defined : ∀ step ∈ steps, Defines ctx w step) {g : Operand}
    (on : g.read w.native = one) {gets got : List Read} {z : List Step} {log : List Seen}
    (found : quietAll steps g gets = some (got, z)) (held : Held ctx hash w gets log) :
    got.map Read.field = gets.map Read.field ∧ Shown ctx w got log ∧
      ∀ step ∈ z, Holds ctx hash w step := by
  induction held generalizing got z with
  | nil => cases found; exact ⟨rfl, .nil, nofun⟩
  | cons _ has _ ih =>
    rename_i r _ _ _ _ _ _
    obtain ⟨⟨one_, a⟩, first, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨rep, rfl, is, rows⟩ := quiet_on (hash := hash) defined on first has.is
    obtain ⟨⟨more, b⟩, others, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    obtain ⟨names, shown, rest⟩ := ih others
    exact ⟨by rw [List.map_cons, names]; rfl, .cons (r := { r with rep := rep }) is shown,
      List.forall_mem_append.mpr ⟨rows, rest⟩⟩

/-- Inactive fields hold their defaults, and their rows accept. -/
private theorem quietAll_off (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) {g : Operand} (off : g.read w.native = zero)
    {gets got : List Read} {z : List Step}
    (located : ∀ r ∈ gets, readOf steps r.name r.ty = some r)
    (found : quietAll steps g gets = some (got, z))
    (given : (∀ step ∈ steps, Holds ctx hash w step) ∨
      ∀ r ∈ gets, Carried ctx w r.name r.ty (defaultDenote r.ty)) :
    got.map Read.field = gets.map Read.field ∧
      Shown ctx w got (blanks (gets.map Read.field)) ∧
      (∀ step ∈ gets.flatMap (·.rows), Holds ctx hash w step) ∧
      (∀ a ∈ gets.flatMap (·.bits), a.read w.native = zero ∨ a.read w.native = one) ∧
      ∀ step ∈ z, Holds ctx hash w step := by
  induction gets generalizing got z with
  | nil => cases found; exact ⟨rfl, .nil, nofun, nofun, nofun⟩
  | cons r gets ih =>
    obtain ⟨here, located⟩ := List.forall_mem_cons.mp located
    obtain ⟨⟨one_, a⟩, first, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨rep, u, rfl, has, is, quieted⟩ := quiet_off (hash := hash) modulus defined off here
      first (given.imp id fun all => all _ List.mem_cons_self)
    obtain ⟨⟨more, b⟩, others, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    obtain ⟨names, shown, rows, bits, rest⟩ := ih located others
      (given.imp id fun all o inside => all o (List.mem_cons_of_mem _ inside))
    refine ⟨by rw [List.map_cons, names]; rfl, .cons (r := { r with rep := rep }) is shown,
      ?_, ?_, List.forall_mem_append.mpr ⟨quieted, rest⟩⟩
    · rw [List.flatMap_cons]
      exact List.forall_mem_append.mpr ⟨has.rows, rows⟩
    · rw [List.flatMap_cons]
      exact List.forall_mem_append.mpr ⟨has.bits, bits⟩

/-- Fields with new names are read back from the environment that a record read leaves. -/
theorem seenAll_new (known : Known Γ env) {gets : List Read}
    (new : unused Γ gets = Bool.true) {log : List Seen} {active : _root_.Bool}
    (names : log.map Seen.field = gets.map Read.field)
    (back : ∀ e ∈ log, e.packed.as e.ty = some e.value) (same : ∀ e ∈ log, e.active = active) :
    seenAll (gets.map Read.field) active (env ++ log.map Seen.entry) = log := by
  simp only [unused, decide_eq_true_eq] at new
  have named : log.map (·.name) = gets.map (·.name) := by
    have := congrArg (List.map Prod.fst) names
    simpa [List.map_map, Function.comp_def, Seen.field, Read.field] using this
  rw [← names, seenAll_log (fun e inside => ?_) (named ▸ new.2) back]
  · refine (List.map_congr_left fun e inside => ?_).trans (List.map_id _)
    obtain ⟨_, _, _, _⟩ := e
    cases same _ inside
    rfl
  · have : e.name ∈ gets.map (·.name) := named ▸ List.mem_map_of_mem (f := (·.name)) inside
    obtain ⟨r, there, eq⟩ := List.mem_map.mp this
    exact eq ▸ known _ (new.1 r there)

/-- A wire-level or a source-level run of one item, as the walk supplies it. -/
def ItemTried (ctx : EvalContext) (hash : Hash) (w : Witness) (steps : List Step) (s : Slice)
    (item : Conditional) (env : EvalEnv) (state : LedgerState) (m : Machine)
    (log : EvalEnv → List Seen) : Prop :=
  ((∀ step ∈ steps, Holds ctx hash w step) ∧
      ((∀ i ∈ s.items, i.1.read w.native = one → i.2.Fine w) →
        ∃ last, runWhen w s.items m = some last)) ∨
    (Coordinates ctx ∧ ∃ after next, advance ctx env state item = .ok (after, next) ∧
      ∀ e ∈ log after, Carried ctx w e.name e.ty e.value)

theorem log_back {gets : List Read} {log : List Seen}
    (located : ∀ r ∈ gets, readOf steps r.name r.ty = some r)
    (names : log.map Seen.field = gets.map Read.field)
    (canon : ∀ e ∈ log, (evaluator% canonical) ctx e.ty e.value = Bool.true) :
    ∀ e ∈ log, e.packed.as e.ty = some e.value := by
  intro e inside
  have : e.field ∈ gets.map Read.field := names ▸ List.mem_map_of_mem inside
  obtain ⟨r, there, same⟩ := List.mem_map.mp this
  have kind := read_hosted (located r there)
  have same : r.ty = e.ty := congrArg Prod.snd same
  exact admitted_back (same ▸ kind) (canon e inside)

/-- An active record read runs on both sides, given its transcript values on the source side. -/
private theorem active_fields (ready : Ready ctx w steps decls Γ env state xs) {effect : Effect}
    {b : Bundle} (compiled : compileGather steps decls Γ effect = some b)
    (new : unused Γ b.gets = Bool.true)
    (tried : ((∀ step ∈ steps, Holds ctx hash w step) ∧
        ((∀ s ∈ b.syms, s.Fine w) →
          ∃ m, run (b.syms.map (·.op w)) (holding below xs state.events) = some m)) ∨
      (Coordinates ctx ∧ ∃ after next, act ctx env state effect = .ok (after, next) ∧
        ∀ e ∈ seenAll (b.gets.map Read.field) Bool.true after, Carried ctx w e.name e.ty e.value)) :
    ∃ log, Gathered ctx hash w b effect env state (holding below xs state.events) log ∧
      log.map Seen.field = b.gets.map Read.field ∧
      seenAll (b.gets.map Read.field) Bool.true (env ++ log.map Seen.entry) = log := by
  obtain ⟨binds, located⟩ := gather_reads compiled
  obtain ⟨log, ran⟩ := gather_agrees (hash := hash) (below := below) ready compiled (by
    refine tried.imp id ?_
    rintro ⟨law, after, next, ran, carried⟩
    obtain ⟨log, eq, names, all⟩ := act_fields binds ran
    dsimp only at eq
    subst eq
    rw [seenAll_new ready.known new names
      (log_back located names fun e inside => (all e inside).2)
      fun e inside => (all e inside).1] at carried
    exact ⟨law, log, next, ran, by rw [binds, names], carried⟩)
  have facts := held_facts ran.held
  refine ⟨log, ran, facts.1, seenAll_new ready.known new facts.1
    (log_back (ctx := ctx) located facts.1 fun e inside => ?_) ran.active⟩
  have good := facts.2.2.2 e inside
  exact (admitted_canonical good.2).mp good.1.admitted

/-- One record read, with or without a condition, runs on both sides or on neither. -/
private theorem fields_agrees (ready : Ready ctx w steps decls Γ env state xs)
    {item : Conditional} {s : Slice} (binds : bindsAll item.1 = some fields)
    (compiled : compileFields steps decls Γ item = some s)
    (tried : ItemTried ctx hash w steps s item env state (holding below xs state.events)
      (seenAll fields (activeIn ctx env item.2))) :
    ∃ after next ys, SliceRan ctx hash w decls Γ s item env state below xs after next ys
      (seenAll fields (activeIn ctx env item.2) after) := by
  obtain ⟨effect, condition⟩ := item
  cases condition with
  | none =>
    obtain ⟨b, piece, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨_, new, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    have new : unused Γ b.gets = Bool.true := by simpa [guard] using new
    cases binds.symm.trans (gather_reads piece).1
    have always : (Operand.immediate one).read w.native = one := rfl
    unfold ItemTried at tried
    rw [advance_none] at tried
    obtain ⟨log, ran, names, logged⟩ := active_fields (hash := hash) (below := below) ready piece
      new (tried.imp_left fun h => ⟨h.1, fun fine =>
        let ⟨m, went⟩ := h.2 (guarded_fine fine)
        ⟨m, by rwa [runWhen_guard, ite_eq_left always] at went⟩⟩)
    obtain ⟨_, rows, bits, carried⟩ := held_facts ran.held
    have both := fields_bound ready.bound ready.known (held_shown ran.held) (by
      simp only [unused, decide_eq_true_eq] at new; exact new.1)
    refine ⟨_, state, xs, (advance_none effect).trans ran.source, ready.encoded, both.1, both.2,
      List.forall_mem_append.mpr ⟨ran.rows, rows⟩, List.forall_mem_append.mpr ⟨ran.bits, bits⟩,
      guarded_fine ran.fine, ?_, ?_⟩
    · rw [runWhen_guard, ite_eq_left always]
      exact ran.moved
    · change consumed w.native (fieldNames none (b.gets.map Read.field)) =
        (seenAll _ Bool.true _).flatMap Seen.tape
      rw [logged, ← names]
      exact fields_tape (fun _ e inside => (carried e inside).1) ran.active rfl
  | some c =>
    obtain ⟨⟨rep, rows, bits⟩, located, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    dsimp only at compiled
    split at compiled <;> try contradiction
    rename_i g
    obtain ⟨b, piece, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨_, new, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨⟨got, z⟩, zeroed, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    have new : unused Γ b.gets = Bool.true := by simpa [guard] using new
    obtain ⟨reads, sources⟩ := gather_reads piece
    rw [gateAll_binds] at reads
    cases binds.symm.trans reads
    unfold ItemTried at tried
    obtain ⟨v, value, is, ok⟩ := locate_sound (hash := hash) ready.modulus ready.defined located
      ready.bound (tried.imp And.left fun ⟨law, _, _, ran, _⟩ => ⟨law, fields_eval binds ran⟩)
    have is : w.native g = bit v := is
    have active : activeIn ctx env (some c) = v := by
      change (result (c.eval ctx env) == some Bool.true) = v
      rw [value]
      cases v <;> rfl
    have present : (some g).all (fun g => w.native g = one) = v := by
      rw [Option.all_some, is]
      cases v
      · exact decide_eq_false zero_ne_one
      · exact decide_eq_true rfl
    have flag : ∀ a ∈ Operand.reference g :: bits,
        a.read w.native = zero ∨ a.read w.native = one := by
      refine List.forall_mem_cons.mpr ⟨?_, ok.bits⟩
      change w.native g = zero ∨ w.native g = one
      rw [is]
      cases v
      · exact .inl rfl
      · exact .inr rfl
    have fresh : ∀ r ∈ got, got.map Read.field = b.gets.map Read.field →
        Γ.lookup r.name = none := by
      intro r inside same
      have : r.field ∈ b.gets.map Read.field := same ▸ List.mem_map_of_mem inside
      obtain ⟨o, there, eq⟩ := List.mem_map.mp this
      simp only [unused, decide_eq_true_eq] at new
      have := new.1 o there
      rwa [show o.name = r.name from congrArg Prod.fst eq] at this
    dsimp only at tried ⊢
    rw [active] at tried ⊢
    cases v with
    | «true» =>
      have on : Operand.read w.native (.reference g) = one := is
      have same := gateAll_act (env := env) (state := state) ready.modulus value effect
      rw [fields_on binds value, ← same] at tried
      obtain ⟨log, ran, names, logged⟩ := active_fields (hash := hash) (below := below) ready
        piece new (tried.imp_left fun h => ⟨h.1, fun fine =>
          let ⟨m, went⟩ := h.2 (guarded_fine fine)
          ⟨m, by rwa [runWhen_guard, ite_eq_left on] at went⟩⟩)
      obtain ⟨_, rowsR, bitsR, carried⟩ := held_facts ran.held
      obtain ⟨kept, shown, rowsZ⟩ := quietAll_on ready.defined on zeroed ran.held
      have both := fields_bound ready.bound ready.known shown fun r inside => fresh r inside kept
      refine ⟨_, state, xs, (fields_on binds value).trans (same.symm.trans ran.source),
        ready.encoded, both.1, both.2, ?_, ?_, guarded_fine ran.fine, ?_, ?_⟩
      · exact List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr
          ⟨ok.rows, fun step inside => ran.rows step (harmless_used.1 step inside)⟩,
          List.forall_mem_append.mpr ⟨rowsR, rowsZ⟩⟩
      · exact List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr
          ⟨List.forall_mem_append.mpr
              ⟨flag, fun a inside => ran.bits a (harmless_used.2 a inside)⟩,
            flags_sound (g := .reference g) ready.defined fun _ => ran.fine⟩, bitsR⟩
      · rw [runWhen_guard, ite_eq_left on]
        exact ran.moved
      · change consumed w.native (fieldNames (some g) (got.map Read.field)) = _
        rw [logged, kept, ← names]
        exact fields_tape (fun _ e inside => (carried e inside).1) ran.active present
    | «false» =>
      have zeroed_ : Operand.read w.native (.reference g) = zero := is
      have off : ¬ Operand.read w.native (.reference g) = one := zeroed_ ▸ zero_ne_one
      have kinds : ∀ field ∈ b.gets.map Read.field, hosted field.2 = Bool.true := by
        intro field inside
        obtain ⟨r, there, rfl⟩ := List.mem_map.mp inside
        exact read_hosted (sources r there)
      have source := fields_off (env := env) (state := state) binds value kinds
      have named : (blanks (b.gets.map Read.field)).map Seen.field = b.gets.map Read.field := by
        simp [blanks, List.map_map, Function.comp_def, Seen.field]
      have logged : seenAll (b.gets.map Read.field) Bool.false
          (env ++ (blanks (b.gets.map Read.field)).map Seen.entry) =
            blanks (b.gets.map Read.field) := by
        refine seenAll_new ready.known new named (fun e inside => ?_) fun e inside => ?_
        · obtain ⟨field, there, rfl⟩ := List.mem_map.mp inside
          exact default_back (kinds field there)
        · obtain ⟨field, there, rfl⟩ := List.mem_map.mp inside
          rfl
      obtain ⟨kept, shown, rowsR, bitsR, rowsZ⟩ := quietAll_off (hash := hash) ready.modulus
        ready.defined zeroed_ sources zeroed (by
          refine tried.imp And.left ?_
          rintro ⟨_, after, next, ran, carried⟩ r inside
          cases Except.ok.inj (ran.symm.trans source)
          rw [logged] at carried
          exact carried ⟨r.name, r.ty, defaultDenote r.ty, Bool.false⟩
            (List.mem_map.mpr ⟨r.field, List.mem_map_of_mem inside, rfl⟩))
      have both := fields_bound ready.bound ready.known shown fun r inside => fresh r inside kept
      have idled := idle_sound (hash := hash) ready.modulus ready.defined
        (tried.imp And.left And.left) value ready.bound effect
      refine ⟨_, state, xs, source, ready.encoded, both.1, both.2, ?_, ?_, ?_, ?_, ?_⟩
      · exact List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr
          ⟨ok.rows, fun step inside => idled.1 step (harmless_idle.1 step inside)⟩,
          List.forall_mem_append.mpr ⟨rowsR, rowsZ⟩⟩
      · exact List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr
          ⟨List.forall_mem_append.mpr ⟨flag, fun a inside => idled.2 a (harmless_idle.2 a inside)⟩,
            flags_sound (g := .reference g) (syms := b.syms) ready.defined
              fun on => absurd on off⟩, bitsR⟩
      · intro i inside on
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside
        exact absurd on off
      · rw [runWhen_guard, ite_eq_right off]
      · change consumed w.native (fieldNames (some g) (got.map Read.field)) = _
        have tape := fields_tape (w := w) (ctx := ctx) (active := Bool.false)
          (log := blanks (b.gets.map Read.field)) nofun (fun e inside => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside; rfl) present
        rw [named] at tape
        rw [logged, kept]
        exact tape

theorem noted_seen {count : Nat} {effect : Effect} (sup : supported effect = Bool.true) :
    noted count effect = seen effect := by
  unfold supported at sup
  split at sup <;> first | rfl | contradiction

/-- What a compiled record read exposes to later proofs. -/
theorem fields_slice {item : Conditional} {s : Slice} (binds : bindsAll item.1 = some fields)
    (compiled : compileFields steps decls Γ item = some s) : ∃ gets : List Read,
      fields = gets.map Read.field ∧ (∀ r ∈ gets, readOf steps r.name r.ty = some r) ∧
      unused Γ gets = Bool.true ∧ ∃ got : List Read, got.map Read.field = gets.map Read.field ∧
        s.binds = got.map Read.symbol ∧ s.names = fieldNames s.guard (gets.map Read.field) := by
  have quieted {g : Operand} {gets got : List Read} {z : List Step}
      (found : quietAll steps g gets = some (got, z)) :
      got.map Read.field = gets.map Read.field := by
    induction gets generalizing got z with
    | nil => cases found; rfl
    | cons r gets ih =>
      obtain ⟨⟨one_, a⟩, first, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨rep, rfl⟩ := quiet_same first
      obtain ⟨⟨more, b⟩, others, found⟩ := Option.bind_eq_some_iff.mp found
      cases found
      rw [List.map_cons, List.map_cons, ih others]
      rfl
  obtain ⟨effect, condition⟩ := item
  cases condition with
  | none =>
    obtain ⟨b, piece, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨_, new, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    obtain ⟨reads, sources⟩ := gather_reads piece
    exact ⟨b.gets, Option.some.inj (binds.symm.trans reads), sources, by simpa [guard] using new,
      b.gets, rfl, rfl, rfl⟩
  | some c =>
    obtain ⟨⟨rep, rows, bits⟩, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    dsimp only at compiled
    split at compiled <;> try contradiction
    obtain ⟨b, piece, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨_, new, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨⟨got, z⟩, zeroed, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    obtain ⟨reads, sources⟩ := gather_reads piece
    rw [gateAll_binds] at reads
    exact ⟨b.gets, Option.some.inj (binds.symm.trans reads), sources, by simpa [guard] using new,
      got, quieted zeroed, rfl, by rw [← quieted zeroed]; rfl⟩

theorem noted_fields {count : Nat} {effect : Effect} (binds : bindsAll effect = some fields) :
    noted count effect = seenAll fields := by
  unfold bindsAll at binds
  split at binds <;> cases binds <;> rfl

/-- An item that the check compiles is an absent key, a record read or a supported effect. -/
theorem compileNext_some {count : Nat} {item : Conditional} {s : Slice}
    (compiled : compileNext steps decls Γ count item = some s) :
    (∃ name keyTy key, item = (.requireAbsent name keyTy key, none) ∧
      compileAbsent steps decls Γ (absence count) name key = some s) ∨
    (∃ fields, bindsAll item.1 = some fields ∧ compileFields steps decls Γ item = some s) ∨
    (supported item.1 = Bool.true ∧ compileItem steps decls Γ item = some s) := by
  unfold compileNext at compiled
  split at compiled
  · exact .inl ⟨_, _, _, rfl, compiled⟩
  · split at compiled
    · rename_i binds
      obtain ⟨fields, binds⟩ := Option.isSome_iff_exists.mp binds
      exact .inr (.inl ⟨fields, binds, compiled⟩)
    refine .inr (.inr ⟨?_, compiled⟩)
    obtain ⟨effect, condition⟩ := item
    cases condition with
    | none =>
      obtain ⟨_, piece, _⟩ := Option.bind_eq_some_iff.mp compiled
      exact compiled_supported piece
    | some _ =>
      obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
      dsimp only at compiled
      split at compiled <;> try contradiction
      obtain ⟨_, piece, _⟩ := Option.bind_eq_some_iff.mp compiled
      exact gateAll_supported (compiled_supported piece)

/-- One item runs on both sides, and its transcript wires carry what the source notes. -/
theorem next_agrees (ready : Ready ctx w steps decls Γ env state xs) {count : Nat}
    {item : Conditional} {s : Slice} (compiled : compileNext steps decls Γ count item = some s)
    (scene : contextual item.1 = Bool.true → Surrounds ctx below)
    (tried : ((∀ step ∈ steps, Holds ctx hash w step) ∧
        ((∀ i ∈ s.items, i.1.read w.native = one → i.2.Fine w) →
          ∃ m, runWhen w s.items (holding below xs state.events) = some m)) ∨
      (Coordinates ctx ∧ ∃ after next, advance ctx env state item = .ok (after, next) ∧
        ∀ e ∈ noted count item.1 (activeIn ctx env item.2) after,
          Carried ctx w e.name e.ty e.value)) :
    ∃ after next ys, SliceRan ctx hash w decls Γ s item env state below xs after next ys
      (noted count item.1 (activeIn ctx env item.2) after) := by
  rcases compileNext_some compiled with
    ⟨name, keyTy, key, rfl, compiled⟩ | ⟨fields, binds, compiled⟩ | ⟨sup, compiled⟩
  · have hides := (absent_slice compiled).1
    rw [advance_none] at tried
    obtain ⟨source, rows, bits, fine, moved, tape⟩ := absent_agrees (hash := hash)
      (below := below) ready compiled (tried.imp_right fun ⟨law, after, next, ran, carried⟩ =>
        ⟨law, ⟨_, ran⟩, carried _ (List.mem_singleton.mpr rfl)⟩)
    exact ⟨env, state, xs, (advance_none _).trans source, ready.encoded, hides ▸ ready.bound,
      hides ▸ ready.known, rows, bits, fine, moved, by simpa [noted] using tape⟩
  · rw [noted_fields binds] at tried ⊢
    exact fields_agrees ready binds compiled tried
  · rw [noted_seen sup] at tried
    obtain ⟨after, next, ys, ran⟩ := item_agrees ready compiled scene tried
    exact ⟨after, next, ys, by rw [noted_seen sup]; exact ran⟩

/-! ### All effects -/

/-- What both sides of a run agree on. -/
structure WalkRan (ctx : EvalContext) (hash : Hash) (w : Witness) (decls : List StateDecl)
    (final : Symbols) (slices : List Slice) (count : Nat) (items : List Conditional) (env : EvalEnv)
    (state : LedgerState) (below : List (_root_.Bool × Node)) (xs : List Node) (last : EvalEnv)
    (next : LedgerState) (log : List Seen) (ys : List Node) : Prop where
  source : observeFrom ctx count items env state = .ok (last, next, log)
  encoded : encodeState decls next = some ys
  bound : Bound ctx w final last
  rows : ∀ step ∈ slices.flatMap (·.rows), Holds ctx hash w step
  bits : ∀ a ∈ slices.flatMap (·.bits), a.read w.native = zero ∨ a.read w.native = one
  fine : ∀ i ∈ slices.flatMap (·.items), i.1.read w.native = one → i.2.Fine w
  moved : runWhen w (slices.flatMap (·.items)) (holding below xs state.events) =
    some (holding below ys next.events)
  tape : consumed w.native (slices.flatMap Slice.names) = log.flatMap Seen.tape

private theorem consumed_append (w : Assignment) (a b : List (Option String × String)) :
    consumed w (a ++ b) = consumed w a ++ consumed w b := List.filterMap_append ..

theorem tied_split {a b : List Guarded} {rows : List (Operand × List Operand)}
    (same : tied steps (a ++ b) rows = Bool.true) : ∃ front back, rows = front ++ back ∧
      tied steps a front = Bool.true ∧ tied steps b back = Bool.true := by
  induction a generalizing rows with
  | nil => exact ⟨[], rows, rfl, rfl, same⟩
  | cons item a ih =>
    obtain ⟨g, s⟩ := item
    cases rows with
    | nil => cases same
    | cons row rows =>
      obtain ⟨h, fields⟩ := row
      rw [List.cons_append, tied, Bool.and_eq_true] at same
      obtain ⟨front, back, rfl, one_, two⟩ := ih same.2
      exact ⟨_ :: front, back, rfl, by rw [tied, same.1, one_]; rfl, two⟩

/-- The effects of a call run on both sides or on neither. -/
theorem walk_agrees (ready : Ready ctx w steps decls Γ env state xs) {count : Nat}
    {items : List Conditional} {final : Symbols} {slices : List Slice}
    (compiled : compileItems steps decls count Γ items = some (final, slices))
    (scene : ∀ item ∈ items, contextual item.1 = Bool.true → Surrounds ctx below)
    (tried : ((∀ step ∈ steps, Holds ctx hash w step) ∧ ∃ rows m,
        tied steps (slices.flatMap (·.items)) rows = Bool.true ∧
          execute (rows.filterMap (readRow w)) (holding below xs state.events) = some m) ∨
      (Coordinates ctx ∧ ∃ last next log,
        observeFrom ctx count items env state = .ok (last, next, log) ∧
        ∀ e ∈ log, Carried ctx w e.name e.ty e.value)) :
    ∃ last next log ys, WalkRan ctx hash w decls final slices count items env state below xs last
      next log ys := by
  induction items generalizing count Γ env state xs slices with
  | nil =>
    cases compiled
    exact ⟨env, state, [], xs, rfl, ready.encoded, ready.bound, by simp, by simp, by simp, rfl, rfl⟩
  | cons item items ih =>
    obtain ⟨s, one_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨⟨_, ss⟩, rest, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    obtain ⟨after, next, ys, here⟩ := next_agrees (hash := hash) (below := below) ready one_
        (scene item List.mem_cons_self) (by
      rcases tried with ⟨all, rows, m, same, ran⟩ | ⟨law, _, _, _, ran, carried⟩
      · obtain ⟨a, b, rfl, first, _⟩ := tied_split same
        rw [List.filterMap_append, execute_append] at ran
        obtain ⟨m, ran, _⟩ := Option.bind_eq_some_iff.mp ran
        exact .inl ⟨all, fun fine => ⟨m, by rwa [tied_runs ready.defined first fine] at ran⟩⟩
      · obtain ⟨after, next, later, first, _, rfl⟩ := observe_cons.mp ran
        exact .inr ⟨law, after, next, first,
          fun e inside => carried e (List.mem_append_left _ inside)⟩)
    have onward : Ready ctx w steps decls (s.binds ++ Γ) after next ys :=
      { ready with bound := here.bound, encoded := here.encoded, known := here.known }
    obtain ⟨last, done, log, zs, more⟩ := ih onward rest
        (fun i inside => scene i (List.mem_cons_of_mem _ inside)) (by
      rcases tried with ⟨all, rows, m, same, ran⟩ | ⟨law, _, _, _, ran, carried⟩
      · obtain ⟨a, b, rfl, first, last⟩ := tied_split same
        rw [List.filterMap_append, execute_append, tied_runs ready.defined first here.fine,
          here.moved, Option.bind_some] at ran
        exact .inl ⟨all, b, m, last, ran⟩
      · obtain ⟨_, _, later, first, more, rfl⟩ := observe_cons.mp ran
        cases Except.ok.inj (first.symm.trans here.source)
        exact .inr ⟨law, _, _, later, more,
          fun e inside => carried e (List.mem_append_right _ inside)⟩)
    refine ⟨last, done, _, zs, observe_cons.mpr ⟨_, _, _, here.source, more.source, rfl⟩,
      more.encoded, more.bound, ?_, ?_, ?_, ?_, ?_⟩
    · exact List.forall_mem_append.mpr ⟨here.rows, more.rows⟩
    · exact List.forall_mem_append.mpr ⟨here.bits, more.bits⟩
    · exact List.forall_mem_append.mpr ⟨here.fine, more.fine⟩
    · rw [List.flatMap_cons, runWhen_append, here.moved, Option.bind_some, more.moved]
    · rw [List.flatMap_cons, consumed_append, here.tape, more.tape, List.flatMap_append]

end Noctium.EffectCall
