import proofs.EffectCallBooleans
import proofs.EffectCallState

/-! The Impact rows of a circuit as ledger instructions over wires.

`published` is the public transcript of a witness: the fields of each active Impact row.
`tied` compares the rows of a decoded circuit with expected instructions. When it passes,
running the published fields is running the expected instructions. -/
namespace Noctium.EffectCall

open Verification Verification.NativeRelation Verification.NativeRelationJson
open OpenZeppelinPort OpenZeppelinPort.ConfidentialTokenNative
open ConfidentialTokenMintRelation (Context)
open ConfidentialTokenMintNativeMeaning (Witness)
open ConfidentialTokenMintCreditCompleteness (high low)
open Lean (Json)

/-! ### Circuit bytes -/

/-- Decode every row. The only return row is the last one. `flags` names the Bool wires. -/
def decodeRows (arity : Nat) (ctx : Context) (flags : List String) :
    List Json → Except String (List Step)
  | [] => throw "missing return row"
  | raw :: rest => do
    if let some (expanded, next, flags) ← decodeBoolean ctx flags raw then
      return expanded ++ (← decodeRows arity next flags rest)
    let (step, next) ← decodeStep ctx raw
    match step with
    | .base (.shared (.scalar (.output args))) =>
      ensure (rest.isEmpty && args.length == arity) "invalid return row"
      return [step]
    | _ => return step :: (← decodeRows arity next flags rest)

/-- Decode a complete circuit without call-header inputs. The size limit bounds the parser
and does not change what it returns. -/
def unsharedRows (bytes : ArtifactBytes.Bytes) : Except String (List Step) := do
  let json ← ArtifactBytes.parseWithLimit (256 * 1024) bytes
  let fields ← json.getObj?
  let header ← NativeRelationJson.decode (.obj (fields.insert "instructions" (.arr #[])))
  ensure header.communicationsCommitment "missing communications commitment"
  decodeRows header.outputArity [] [] (← arrayField json "instructions").toList

/-- An Impact row by its activity operand and its fields. -/
def impactRow : Step → Option (Operand × List Operand)
  | .base (.shared (.scalar (.impact g inputs))) => some (g, inputs)
  | .base (.shared (.guardedImpact g inputs)) => some (.reference g, inputs)
  | _ => none

def readRow (w : Witness) (r : Operand × List Operand) : Option (List Scalar) :=
  if r.1.read w.native = one then some (r.2.map (·.read w.native)) else none

/-- The fields of every active Impact row, in order. An inactive row is a no-op. -/
def published (w : Witness) (steps : List Step) : List (List Scalar) :=
  (steps.filterMap impactRow).filterMap (readRow w)

/-- The operands of the return row. -/
def returnRow (steps : List Step) : List Operand := steps.flatMap fun
  | .base (.shared (.scalar (.output args))) => args
  | _ => []

private def negatedOrder (steps : List Step) (g : String) : Option String :=
  steps.findSome? fun
    | .base (.shared (.scalar (.testEq (.reference t) b d))) =>
      if d = g ∧ b = .immediate zero then some t else none
    | _ => none

private def sameOrder (steps : List Step) (t : String) : Option String :=
  steps.findSome? fun
    | .base (.shared (.scalar (.lessThan a b k d))) =>
      if d = t ∧ within steps a k ∧ within steps b k then
        wire steps fun n => instr (.lessThan a b k n)
      else none
    | _ => none

private def candidateGuard (steps : List Step) (g : String) : String :=
  (do
    let t ← negatedOrder steps g
    let first ← sameOrder steps t
    wire steps fun d => instr (.testEq (.reference first) (.immediate zero) d)).getD g

private def commonGuard (steps : List Step) (g : String) : String :=
  let first := candidateGuard steps g
  let position := fun name => steps.findIdx fun s => (outNames s).contains name
  if position first < position g then first else g

private def shareGuard (steps : List Step) : Step → Step
  | .base (.shared (.scalar (.select (.reference g) a b d))) =>
    instr (.select (.reference (commonGuard steps g)) a b d)
  | .base (.shared (.guardedImpact g args)) =>
    row (.guardedImpact (commonGuard steps g) args)
  | step => step

def shareGuards (steps : List Step) := steps.map (shareGuard steps)

private theorem commonGuard_value {steps : List Step} {w : Witness} {ctx : EvalContext}
    {hash : Hash} (g : String)
    (ok : (∀ s ∈ steps, Holds ctx hash w s) ∨ ∀ s ∈ shareGuards steps, Holds ctx hash w s) :
    w.native (commonGuard steps g) = w.native g := by
  have fixed {s : Step} (mem : s ∈ steps) (same : shareGuard steps s = s) : Holds ctx hash w s :=
    ok.elim (· s mem) (· s (List.mem_map.mpr ⟨s, mem, same⟩))
  have narrow {a : Operand} {k : Nat} (known : within steps a k = Bool.true) :
      (a.read w.native).val < 2 ^ k := by
    unfold within at known
    split at known
    · exact of_decide_eq_true known
    · obtain ⟨s, mem, known⟩ := List.any_eq_true.mp known
      split at known <;> try contradiction
      simp only [Bool.and_eq_true, decide_eq_true_eq] at known
      obtain ⟨rfl, small⟩ := known
      exact Nat.lt_of_lt_of_le (fixed mem rfl) (Nat.pow_le_pow_right (by decide) small)
  have lt {a b : Operand} {k : Nat} {d : String} (mem : instr (.lessThan a b k d) ∈ steps)
      (left : within steps a k = Bool.true) (right : within steps b k = Bool.true) :
      w.native d = bit (decide ((a.read w.native).val < (b.read w.native).val)) :=
    fixed mem rfl (narrow left) (narrow right)
  have eq {t d : String}
      (mem : instr (.testEq (.reference t) (.immediate zero) d) ∈ steps) :
      w.native d = bit (decide (w.native t = zero)) := fixed mem rfl
  unfold commonGuard
  dsimp only
  split
  case isFalse => rfl
  unfold candidateGuard
  cases h : (do
    let t ← negatedOrder steps g
    let first ← sameOrder steps t
    wire steps fun d => instr (.testEq (.reference first) (.immediate zero) d)) with
  | none => rfl
  | some n =>
    obtain ⟨t, neg, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨first, same, found⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s, mem, neg⟩ := List.exists_of_findSome?_eq_some neg
    split at neg <;> try contradiction
    split at neg <;> cases neg
    rename_i match_
    obtain ⟨rfl, rfl⟩ := match_
    obtain ⟨r, inside, matched⟩ := List.exists_of_findSome?_eq_some same
    split at matched <;> try contradiction
    split at matched <;> try contradiction
    rename_i known
    obtain ⟨rfl, left, right⟩ := known
    change w.native n = _
    rw [eq (wire_mem found), eq mem, lt (wire_mem matched) left right, lt inside left right]

/-- Sharing keeps the constraints, the tests, the transcripts, the instructions and the returned
wires. The constraints of either list are enough; no test of the VM is assumed. -/
theorem shareGuards_rows {steps : List Step} {w : Witness} {ctx : EvalContext} {hash : Hash}
    (ok : (∀ s ∈ steps, Holds ctx hash w s) ∨ ∀ s ∈ shareGuards steps, Holds ctx hash w s) :
    ((∀ s ∈ steps, Holds ctx hash w s) ∧ ∀ s ∈ shareGuards steps, Holds ctx hash w s) ∧
      ((∀ s ∈ shareGuards steps, Tested w s) ↔ ∀ s ∈ steps, Tested w s) ∧
      (∀ v, inputNames v (shareGuards steps) = inputNames v steps) ∧
      published w (shareGuards steps) = published w steps ∧
      returnRow (shareGuards steps) = returnRow steps := by
  have same (s : Step) :
      (Holds ctx hash w (shareGuard steps s) ↔ Holds ctx hash w s) ∧
      (Tested w (shareGuard steps s) ↔ Tested w s) ∧
      (impactRow (shareGuard steps s)).bind (readRow w) = (impactRow s).bind (readRow w) := by
    unfold shareGuard
    split
    · rename_i g a b d
      simp [Holds, ConfidentialTokenBurnFrom.Relation.Holds, ConfidentialTokenMintNativeMeaning.Holds,
        Instruction.Holds, Operand.read, commonGuard_value g ok, Tested, impactRow]
      intro _
      rfl
    · rename_i g args
      simp [Holds, ConfidentialTokenBurnFrom.Relation.Holds, ConfidentialTokenMintNativeMeaning.Holds,
        commonGuard_value g ok, Tested, impactRow, Option.bind_some, readRow, Operand.read]
      rfl
    · exact ⟨Iff.rfl, Iff.rfl, rfl⟩
  have names (v : Visibility) : inputNames v (shareGuards steps) = inputNames v steps := by
    unfold shareGuards inputNames
    rw [List.filterMap_map]
    congr 1
    funext s
    simp only [Function.comp_apply]
    generalize he : shareGuard steps s = r
    unfold shareGuard at he
    split at he <;> subst r <;> rfl
  refine ⟨?_, ?_, names, ?_, ?_⟩
  · have both : (∀ s ∈ shareGuards steps, Holds ctx hash w s) ↔ ∀ s ∈ steps, Holds ctx hash w s :=
      List.forall_mem_map.trans (forall₂_congr fun s _ => (same s).1)
    exact ok.elim (fun h => ⟨h, both.mpr h⟩) fun h => ⟨both.mp h, h⟩
  · exact List.forall_mem_map.trans (forall₂_congr fun s _ => (same s).2.1)
  · unfold shareGuards published
    rw [List.filterMap_filterMap, List.filterMap_filterMap, List.filterMap_map]
    congr 1
    funext s
    exact (same s).2.2
  · unfold shareGuards returnRow
    rw [List.flatMap_map]
    congr 1
    funext s
    generalize he : shareGuard steps s = r
    unfold shareGuard at he
    split at he <;> subst r <;> rfl

theorem shareGuards_exact {steps : List Step} {w : Witness} {ctx : EvalContext}
    {hash : Hash} {streams : InputStreams}
    (ok : Satisfies ctx hash steps w streams ∨ Satisfies ctx hash (shareGuards steps) w streams) :
    Satisfies ctx hash steps w streams ∧ Satisfies ctx hash (shareGuards steps) w streams ∧
      published w (shareGuards steps) = published w steps ∧
      returnRow (shareGuards steps) = returnRow steps := by
  obtain ⟨⟨raw, shared⟩, tests, names, pub, ret⟩ :=
    shareGuards_rows (hash := hash) (ok.imp (·.constraints) (·.constraints))
  rcases ok with h | h
  · exact ⟨h, ⟨h.modulus, shared, tests.mpr h.tested, by rw [names]; exact h.publicInputs,
      by rw [names]; exact h.privateInputs⟩, pub, ret⟩
  · exact ⟨⟨h.modulus, raw, tests.mp h.tested, by rw [← names]; exact h.publicInputs,
      by rw [← names]; exact h.privateInputs⟩, h, pub, ret⟩

def circuitRows (bytes : ArtifactBytes.Bytes) : Except String (List Step) :=
  (unsharedRows bytes).map shareGuards

/-! ### Expected instructions -/

/-- One expected field. The circuit may normalize a Boolean before it publishes it. -/
structure Part where
  wire : Operand
  flag : _root_.Bool := Bool.false
  deriving Repr, DecidableEq

def Part.read (w : Witness) (p : Part) : Scalar := p.wire.read w.native

abbrev lit (n : Nat) : Part := ⟨.immediate (scalar n), Bool.false⟩

/-- A cell over wires. -/
structure SymCell where
  tags : List Scalar
  parts : List Part
  deriving Repr, DecidableEq

def SymCell.read (w : Witness) (c : SymCell) : Cell := ⟨c.tags, c.parts.map (·.read w)⟩

def SymCell.fields (c : SymCell) : List Part :=
  lit c.tags.length :: c.tags.map (fun tag => ⟨.immediate tag, Bool.false⟩) ++ c.parts

inductive Sym where
  | dup | new | member | remove | size | less | same | log | swap | typeOf | pop
  | bump (subtract : _root_.Bool) (amount : Operand)
  | insert (count : Nat)
  /-- Skip this many instructions if the top value is not zero. -/
  | branch (count : Nat)
  | push (storage : _root_.Bool) (c : SymCell)
  /-- The two opcodes for a checked read have one meaning. -/
  | popeq (cached : _root_.Bool) (c : SymCell)
  | index (path : _root_.Bool) (keys : List SymCell)
  /-- Push the three-cell record of an event. -/
  | record (kind : Nat) (payload : SymCell)
  /-- Copy the value this far below the top. -/
  | copy (depth : Nat)
  /-- Push an empty list. -/
  | vacant
  /-- Push a list node that has a head and neither a tail nor a length. -/
  | first (head : SymCell)
  deriving Repr, DecidableEq

def Sym.fields : Sym → List Part
  | .dup => [lit 0x30]
  | .new => [lit 0x05]
  | .member => [lit 0x18]
  | .remove => [lit 0x19]
  | .size => [lit 0x04]
  | .less => [lit 0x01]
  | .same => [lit 0x02]
  | .log => [lit 0x09]
  | .swap => [lit 0x40]
  | .pop => [lit 0x0b]
  | .typeOf => [lit 0x03]
  | .bump subtract amount => [lit (if subtract then 0x0f else 0x0e), ⟨amount, Bool.false⟩]
  | .insert count => [lit (0x90 + count)]
  | .branch count => [lit 0x12, lit count]
  | .push storage c => lit (if storage then 0x11 else 0x10) :: lit 1 :: c.fields
  | .popeq cached c => lit (if cached then 0x0d else 0x0c) :: c.fields
  | .index path keys =>
    lit ((if path then 0x6f else 0x4f) + keys.length) :: keys.flatMap SymCell.fields
  | .record kind payload => lit 0x10 :: lit 0x33 :: lit 1 :: lit 1 :: lit 4 :: lit 1 ::
      lit 1 :: lit 1 :: lit 1 :: lit kind :: lit 1 :: payload.fields
  | .copy depth => [lit (0x30 + depth)]
  | .vacant => [lit 0x11, lit 0x33, lit 0, lit 0, lit 1, lit 1, lit 8, lit 0]
  | .first head => lit 0x11 :: lit 0x33 :: lit 1 :: (head.fields ++ [lit 0, lit 0])

def Sym.op (w : Witness) : Sym → Op
  | .dup => .dup
  | .new => .new
  | .member => .member
  | .remove => .remove
  | .size => .size
  | .less => .less
  | .same => .same
  | .log => .log
  | .swap => .swap
  | .pop => .pop
  | .typeOf => .typeOf
  | .bump subtract amount => .bump subtract (amount.read w.native).val
  | .insert count => .insert count
  | .branch count => .branch count
  | .push storage c => .push storage (.cell (c.read w))
  | .popeq _ c => .popeq (c.read w)
  | .index path keys => .index path (keys.map (·.read w))
  | .record kind payload =>
    .push Bool.false (.array [.cell (atom 4 1), .cell (atom 1 kind), .cell (payload.read w)])
  | .copy depth => .copy depth
  | .vacant => .push Bool.true (.array [.null, .null, .cell (countCell 0)])
  | .first head => .push Bool.true (.array [.cell (head.read w), .null, .null])

def SymCell.good (c : SymCell) : _root_.Bool := c.tags.length < 256 ∧ c.parts.length = widths c.tags

/-- The operand counts fit the opcodes. -/
def Sym.good : Sym → _root_.Bool
  | .insert count => count < 16
  | .branch count => count < 256
  | .copy depth => 0 < depth ∧ depth < 16
  | .push _ c | .popeq _ c | .record _ c | .first c => c.good
  | .index _ keys => 1 ≤ keys.length ∧ keys.length ≤ 16 ∧ keys.all SymCell.good
  | _ => Bool.true

variable {w : Witness} {steps : List Step} {ctx : EvalContext}

private theorem cell_fields (c : SymCell) :
    c.fields.map (·.read w) = (c.read w).fields := by
  have tags : (c.tags.map fun tag => (⟨.immediate tag, Bool.false⟩ : Part)).map (·.read w) =
      c.tags := by
    rw [List.map_map]
    exact List.map_id _
  simp only [SymCell.fields, SymCell.read, Cell.fields, List.map_cons, List.map_append, tags]
  rfl

private theorem cell_fits {c : SymCell} (good : c.good = Bool.true) : (c.read w).Fits := by
  simp only [SymCell.good, decide_eq_true_eq] at good
  simp [Cell.Fits, SymCell.read, good]

private theorem flat_fields (keys : List SymCell) :
    (keys.flatMap SymCell.fields).map (·.read w) =
      (keys.map (·.read w)).flatMap Cell.fields := by
  induction keys with
  | nil => rfl
  | cons c keys ih => simp only [List.flatMap_cons, List.map_append, List.map_cons, cell_fields, ih]

private theorem take_one {c : SymCell} (good : c.good = Bool.true) :
    takeCell (c.read w).fields = some (c.read w, []) := by
  have := takeCell_fields (cell_fits (w := w) good) []
  rwa [List.append_nil] at this

private theorem take_leaf {c : Cell} (fits : c.Fits) (rest : List Scalar) :
    takeLeaf (scalar 1 :: c.fields ++ rest) = some (.cell c, rest) := by
  change (takeCell (c.fields ++ rest)).map _ = _
  rw [takeCell_fields fits]
  rfl

private theorem take_null (rest : List Scalar) :
    takeLeaf (scalar 0 :: rest) = some (.null, rest) := rfl

private theorem take_three (rest : List Scalar) : takeNode (scalar 0x33 :: rest) =
    (takeLeaves 3 rest).map fun r => (Node.array r.1, r.2) := rfl

private theorem code_small {n : Nat} (small : n < 256) (args : List Scalar) :
    decode (scalar n :: args) = decode (⟨n, Nat.lt_trans small (by decide)⟩ :: args) := by
  congr 2
  exact Fin.ext (scalar_small small)

private theorem index_code {path : _root_.Bool} {n : Nat} (one : 1 ≤ n) (most : n ≤ 16)
    (args : List Scalar) : decode (scalar ((if path then 0x6f else 0x4f) + n) :: args) =
      whole (.index path) (takeCells n args) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨
    m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> cases path <;> rfl

private theorem insert_code {n : Nat} (most : n < 16) :
    decode [scalar (0x90 + n)] = some (.insert n) := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
    n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> rfl

private theorem copy_code {n : Nat} (some_ : 0 < n) (most : n < 16) :
    decode [scalar (0x30 + n)] = some (.copy n) := by
  have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
    n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> rfl

/-- The immediate operand of an instruction has 32 bits. -/
def Sym.Small (w : Witness) : Sym → Prop
  | .bump _ amount => (amount.read w.native).val < 2 ^ 32
  | _ => True

/-- The expected fields decode to the expected instruction. -/
theorem decode_sym {s : Sym} (good : s.good = Bool.true) (small : s.Small w) :
    decode (s.fields.map (·.read w)) = some (s.op w) := by
  cases s with
  | dup | new | «member» | «remove» | «size» | less | same | log | swap | typeOf | pop => rfl
  | bump subtract amount => cases subtract <;> exact ite_eq_left small
  | «insert» count =>
    simp only [Sym.good, decide_eq_true_eq] at good
    exact insert_code good
  | branch count =>
    simp only [Sym.good, decide_eq_true_eq] at good
    have small : (scalar count).val < 2 ^ 32 := by rw [scalar_small good]; omega
    change (if (scalar count).val < 2 ^ 32 then some (Op.branch (scalar count).val) else none) = _
    rw [ite_eq_left small, scalar_small good]
    rfl
  | copy depth =>
    simp only [Sym.good, decide_eq_true_eq] at good
    exact copy_code good.1 good.2
  | push storage c =>
    simp only [Sym.fields, List.map_cons, cell_fields]
    have : takeNode (scalar 1 :: (c.read w).fields) = some (.cell (c.read w), []) := by
      change (takeCell (c.read w).fields).map _ = _
      rw [take_one good]
      rfl
    cases storage
    · change whole (Op.push Bool.false) (takeNode (scalar 1 :: (c.read w).fields)) = _
      rw [this]; rfl
    · change whole (Op.push Bool.true) (takeNode (scalar 1 :: (c.read w).fields)) = _
      rw [this]; rfl
  | popeq cached c =>
    simp only [Sym.fields, List.map_cons, cell_fields]
    cases cached <;>
    · change whole Op.popeq (takeCell (c.read w).fields) = _
      rw [take_one good]
      rfl
  | index path keys =>
    simp only [Sym.good, decide_eq_true_eq, List.all_eq_true] at good
    obtain ⟨one, most, good⟩ := good
    simp only [Sym.fields, List.map_cons, flat_fields]
    have cells := takeCells_fields (cs := keys.map (·.read w)) (by
      intro c inside
      obtain ⟨k, there, rfl⟩ := List.mem_map.mp inside
      exact cell_fits (good k there)) []
    rw [List.append_nil, List.length_map] at cells
    refine (index_code one most _).trans ?_
    rw [cells]
    rfl
  | record kind payload =>
    simp only [Sym.fields, List.map_cons, cell_fields]
    have last := take_leaf (cell_fits (w := w) (show payload.good = Bool.true from good)) []
    rw [List.append_nil] at last
    have first := take_leaf (c := atom 4 1) (by decide) (scalar 1 :: (atom 1 kind).fields ++
      scalar 1 :: (payload.read w).fields)
    have second := take_leaf (c := atom 1 kind)
      ⟨show 1 < 256 by decide, show 1 = width (scalar 1) + 0 by decide⟩
      (scalar 1 :: (payload.read w).fields)
    change whole (Op.push Bool.false) (takeNode (scalar 0x33 :: (scalar 1 :: (atom 4 1).fields ++
      (scalar 1 :: (atom 1 kind).fields ++ scalar 1 :: (payload.read w).fields)))) = _
    rw [take_three]
    simp only [takeLeaves, List.cons_append] at first second last ⊢
    simp only [first, second, last, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.map_some, whole, Sym.op]
  | vacant =>
    have count := take_leaf (c := countCell 0) (by decide) []
    change whole (Op.push Bool.true) (takeNode (scalar 0x33 :: scalar 0 :: scalar 0 ::
      (scalar 1 :: (countCell 0).fields ++ []))) = _
    simp only [take_three, takeLeaves, take_null, count, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.map_some, whole, Sym.op]
  | first head =>
    have leaf := take_leaf (cell_fits (w := w) (show head.good = Bool.true from good))
      [scalar 0, scalar 0]
    simp only [Sym.fields, List.map_cons, List.map_append, cell_fields, List.map_nil]
    change whole (Op.push Bool.true) (takeNode (scalar 0x33 :: (scalar 1 ::
      (head.read w).fields ++ [scalar 0, scalar 0]))) = _
    simp only [take_three, takeLeaves, leaf, take_null, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.map_some, whole, Sym.op]

/-! ### The comparison -/

/-- The operand is this wire, or a selection that yields it while the guard is one. -/
def gated (steps : List Step) (g wire a : Operand) : _root_.Bool :=
  wire = a || steps.any fun
    | .base (.shared (.scalar (.select c yes _ d))) => .reference d = a && c = g && yes = wire
    | _ => Bool.false

/-- The row operand carries the expected field while the guard is one. A guarded operand may
pass through a selection, and a Boolean then through a normalization. -/
def carries (steps : List Step) (g : Operand) (p : Part) (a : Operand) : _root_.Bool :=
  gated steps g p.wire a || p.flag && steps.any fun
    | .base (.shared (.scalar (.select c yes no d))) =>
      .reference d = a && yes = .immediate one && no = .immediate zero && gated steps g p.wire c
    | _ => Bool.false

def Part.Fine (w : Witness) (p : Part) : Prop :=
  p.flag = Bool.true → p.read w = zero ∨ p.read w = one

private theorem select_read (defined : ∀ step ∈ steps, Defines ctx w step) {c yes no : Operand}
    {d : String} (inside : .base (.shared (.scalar (.select c yes no d))) ∈ steps) :
    w.native d = if c.read w.native = one then yes.read w.native else no.read w.native :=
  defined _ inside (d, .native _) (List.mem_singleton.mpr rfl)

theorem gated_read (defined : ∀ step ∈ steps, Defines ctx w step) {g wire a : Operand}
    (ok : gated steps g wire a = Bool.true) (active : g.read w.native = one) :
    a.read w.native = wire.read w.native := by
  simp only [gated, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at ok
  rcases ok with rfl | ⟨step, inside, ok⟩
  · rfl
  · split at ok <;> try contradiction
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ok
    exact (select_read defined inside).trans (ite_eq_left active)

theorem carries_read (defined : ∀ step ∈ steps, Defines ctx w step) {g a : Operand} {p : Part}
    (ok : carries steps g p a = Bool.true) (fine : p.Fine w) (active : g.read w.native = one) :
    a.read w.native = p.read w := by
  simp only [carries, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at ok
  rcases ok with ok | ⟨flag, step, inside, ok⟩
  · exact gated_read defined ok active
  · split at ok <;> try contradiction
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, ok⟩ := ok
    refine (select_read defined inside).trans ?_
    rw [gated_read defined ok active]
    rcases fine flag with off | on
    · rw [show p.wire.read w.native = zero from off, ite_eq_right zero_ne_one]
      exact off.symm
    · rw [show p.wire.read w.native = one from on, ite_eq_left rfl]
      exact on.symm

def allCarry (steps : List Step) (g : Operand) : List Part → List Operand → _root_.Bool
  | [], [] => Bool.true
  | p :: ps, a :: as' => carries steps g p a && allCarry steps g ps as'
  | _, _ => Bool.false

/-- An expected instruction with its activity operand. -/
abbrev Guarded := Operand × Sym

def tied (steps : List Step) : List Guarded → List (Operand × List Operand) → _root_.Bool
  | [], [] => Bool.true
  | (g, s) :: rest, (h, fields) :: rows => g = h && s.good && allCarry steps g s.fields fields &&
      tied steps rest rows
  | _, _ => Bool.false

def stepWhen (w : Witness) (m : Machine) (item : Guarded) : Option Machine :=
  if item.1.read w.native = one then step m (item.2.op w) else some m

def runWhen (w : Witness) (items : List Guarded) (m : Machine) : Option Machine :=
  items.foldlM (stepWhen w) m

def Sym.Fine (w : Witness) (s : Sym) : Prop := (∀ p ∈ s.fields, p.Fine w) ∧ s.Small w

private theorem allCarry_read (defined : ∀ step ∈ steps, Defines ctx w step) {g : Operand}
    (active : g.read w.native = one) {ps : List Part} {fields : List Operand}
    (ok : allCarry steps g ps fields = Bool.true) (fine : ∀ p ∈ ps, p.Fine w) :
    fields.map (·.read w.native) = ps.map (·.read w) := by
  induction ps generalizing fields with
  | nil => cases fields <;> first | rfl | contradiction
  | cons p ps ih =>
    cases fields with
    | nil => contradiction
    | cons a fields =>
      obtain ⟨here, others⟩ := List.forall_mem_cons.mp fine
      simp only [allCarry, Bool.and_eq_true] at ok
      rw [List.map_cons, List.map_cons, carries_read defined ok.1 here active, ih ok.2 others]

/-- Tied rows publish instructions that run as expected. A Boolean operand of an active
instruction is a bit. -/
theorem tied_runs (defined : ∀ step ∈ steps, Defines ctx w step) {items : List Guarded}
    {rows : List (Operand × List Operand)} (ok : tied steps items rows = Bool.true)
    (fine : ∀ item ∈ items, item.1.read w.native = one → item.2.Fine w) (m : Machine) :
    execute (rows.filterMap (readRow w)) m = runWhen w items m := by
  induction items generalizing rows m with
  | nil => cases rows <;> first | rfl | contradiction
  | cons item items ih =>
    obtain ⟨g, s⟩ := item
    cases rows with
    | nil => contradiction
    | cons r rows =>
      obtain ⟨h, fields⟩ := r
      simp only [tied, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨rfl, good⟩, same⟩, ok⟩ := ok
      obtain ⟨here, others⟩ := List.forall_mem_cons.mp fine
      have next := ih ok others
      unfold runWhen at next ⊢
      rw [List.foldlM_cons, List.filterMap_cons]
      by_cases active : g.read w.native = one
      · have fired : readRow w (g, fields) = some (s.fields.map (·.read w)) := by
          rw [readRow, ite_eq_left active, allCarry_read defined active same (here active).1]
        rw [fired, stepWhen, ite_eq_left active]
        unfold execute at next ⊢
        rw [List.foldlM_cons, decode_sym good (here active).2, Option.bind_some]
        change (step m (s.op w)).bind _ = (step m (s.op w)).bind _
        congr 1
        funext m
        exact next m
      · rw [show readRow w (g, fields) = none from ite_eq_right active, stepWhen,
          ite_eq_right active]
        exact next m

/-- Instructions under one guard run together or not at all. -/
theorem runWhen_guard (g : Operand) (syms : List Sym) (m : Machine) :
    runWhen w (syms.map (g, ·)) m =
      if g.read w.native = one then run (syms.map (·.op w)) m else some m := by
  induction syms generalizing m with
  | nil => split <;> rfl
  | cons s syms ih =>
    unfold runWhen at ih ⊢
    rw [List.map_cons, List.foldlM_cons, stepWhen]
    by_cases active : g.read w.native = one
    · simp only [active, ite_true] at ih ⊢
      rw [List.map_cons, run_cons]
      change (step m (s.op w)).bind _ = (step m (s.op w)).bind _
      congr 1
      funext m
      exact ih m
    · simp only [active, ite_false] at ih ⊢
      exact ih m

theorem runWhen_append (a b : List Guarded) (m : Machine) :
    runWhen w (a ++ b) m = (runWhen w a m).bind (runWhen w b) := List.foldlM_append ..

/-! ### Located values as cells -/

/-- The ledger cell over the wires of a located value. -/
def cellOf : Ty → Rep → Option SymCell
  | .native, .field a => some ⟨[fieldTag], [⟨a, Bool.false⟩]⟩
  | .uint maximum, .field a => some ⟨[wordTag maximum], [⟨a, Bool.false⟩]⟩
  | .bool, .field a => some ⟨[scalar 1], [⟨a, Bool.true⟩]⟩
  | .bytes 32, .bytes hi lo => some ⟨[scalar 32], [⟨hi, Bool.false⟩, ⟨lo, Bool.false⟩]⟩
  | _, _ => none

theorem cellOf_sound {ty : Ty} {rep : Rep} {c : SymCell}
    {v : ty.Denote} (found : cellOf ty rep = some c) (is : rep.Is ctx w ty v) :
    encodeValue ty (Value.pack ty v) = some (c.read w) ∧ ∀ p ∈ c.parts, p.Fine w := by
  unfold cellOf at found
  split at found <;> cases found
  · rename_i a
    have fits : v < Field.modulus := by
      rw [← show (a.read w.native).val = v from is]; exact Fin.isLt _
    have value : a.read w.native = scalar v := by
      rw [← show (a.read w.native).val = v from is, scalar_val]
    refine ⟨?_, by simp [Part.Fine]⟩
    simp only [Value.pack, encodeValue, fits, ite_true]
    simp [SymCell.read, Part.read, value]
  · rename_i m a
    obtain ⟨at_, most, le⟩ := is
    have value : a.read w.native = scalar v := by rw [← at_, scalar_val]
    refine ⟨?_, by simp [Part.Fine]⟩
    simp only [Value.pack, encodeValue, most, le, and_self, ite_true]
    simp [SymCell.read, Part.read, value]
  · rename_i a
    have value : a.read w.native = bit v := is
    refine ⟨by simp [Value.pack, encodeValue, SymCell.read, Part.read, value], ?_⟩
    simp only [List.mem_singleton, forall_eq, Part.Fine, Part.read, value]
    cases v
    · exact fun _ => .inl rfl
    · exact fun _ => .inr rfl
  · rename_i hi lo
    obtain ⟨valid, top, rest⟩ := is
    refine ⟨?_, by simp [Part.Fine]⟩
    have good : v.length = 32 ∧ ∀ b ∈ v, b < 256 := valid
    simp only [Value.pack, encodeValue]
    rw [ite_eq_left good]
    simp [SymCell.read, Part.read, top, rest]

end Noctium.EffectCall
