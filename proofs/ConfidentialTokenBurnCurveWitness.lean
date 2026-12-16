import proofs.ConfidentialTokenBurnPrivateTape

namespace OpenZeppelinPort.ConfidentialTokenBurn.CurveWitness

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness ValidPoint)
open ConfidentialTokenMintSupply.MintTrace (bind_ok)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step Holds)
open ConfidentialTokenBurnFrom.FullCircuit (pick)
open ConfidentialTokenBurnFrom.NativeOpening (wire)
open PrivateTape (Inputs)
open Reads (Values)

abbrev Exponent := Fin Jubjub.scalarOrder
abbrev Point := Nat × Nat

def exponent (n : Nat) : Exponent :=
  ⟨n % Jubjub.scalarOrder, Nat.mod_lt _ (by decide)⟩

def remaining (i : Inputs) := i.balance.val - i.amount.val
def key (v : Values) : Point := (v.kx.val, v.ky.val)
def firstInput (v : Values) : Point := (v.a.val, v.b.val)
def secondInput (v : Values) : Point := (v.c.val, v.d.val)

structure Curve where
  amount : Point
  mask : Point
  inverse : Point
  first : Point
  shared : Point
  masked : Point
  negative : Point
  second : Point
  oldShared : Point
  oldInverse : Point
  oldPlain : Point
  oldAmount : Point
  nextShared : Point
  nextInverse : Point
  nextPlain : Point
  nextAmount : Point

/-- Debit the entering ciphertext, then open both ciphertexts independently. -/
def compute (ctx : EvalContext) (i : Inputs) (v : Values) (k r : Exponent) : Except String Curve := do
  let amount ← ctx.jubjub.mulGenerator (exponent i.amount.val).val
  let mask ← ctx.jubjub.mulGenerator r.val
  let inverse ← ctx.jubjub.neg mask
  let first ← ctx.jubjub.add (firstInput v) inverse
  let shared ← ctx.jubjub.mul (key v) r.val
  let masked ← ctx.jubjub.add amount shared
  let negative ← ctx.jubjub.neg masked
  let second ← ctx.jubjub.add (secondInput v) negative
  let oldShared ← ctx.jubjub.mul (firstInput v) k.val
  let oldInverse ← ctx.jubjub.neg oldShared
  let oldPlain ← ctx.jubjub.add (secondInput v) oldInverse
  let oldAmount ← ctx.jubjub.mulGenerator (exponent i.balance.val).val
  let nextShared ← ctx.jubjub.mul first k.val
  let nextInverse ← ctx.jubjub.neg nextShared
  let nextPlain ← ctx.jubjub.add second nextInverse
  let nextAmount ← ctx.jubjub.mulGenerator (exponent (remaining i)).val
  return ⟨amount, mask, inverse, first, shared, masked, negative, second,
    oldShared, oldInverse, oldPlain, oldAmount, nextShared, nextInverse, nextPlain, nextAmount⟩

structure Calls (ctx : EvalContext) (i : Inputs) (v : Values) (k r : Exponent) (c : Curve) : Prop where
  amount : ctx.jubjub.mulGenerator (exponent i.amount.val).val = .ok c.amount
  mask : ctx.jubjub.mulGenerator r.val = .ok c.mask
  inverse : ctx.jubjub.neg c.mask = .ok c.inverse
  first : ctx.jubjub.add (firstInput v) c.inverse = .ok c.first
  shared : ctx.jubjub.mul (key v) r.val = .ok c.shared
  masked : ctx.jubjub.add c.amount c.shared = .ok c.masked
  negative : ctx.jubjub.neg c.masked = .ok c.negative
  second : ctx.jubjub.add (secondInput v) c.negative = .ok c.second
  oldShared : ctx.jubjub.mul (firstInput v) k.val = .ok c.oldShared
  oldInverse : ctx.jubjub.neg c.oldShared = .ok c.oldInverse
  oldPlain : ctx.jubjub.add (secondInput v) c.oldInverse = .ok c.oldPlain
  oldAmount : ctx.jubjub.mulGenerator (exponent i.balance.val).val = .ok c.oldAmount
  nextShared : ctx.jubjub.mul c.first k.val = .ok c.nextShared
  nextInverse : ctx.jubjub.neg c.nextShared = .ok c.nextInverse
  nextPlain : ctx.jubjub.add c.second c.nextInverse = .ok c.nextPlain
  nextAmount : ctx.jubjub.mulGenerator (exponent (remaining i)).val = .ok c.nextAmount

variable {ctx : EvalContext} {i : Inputs} {v : Values} {k r : Exponent} {c : Curve} {w : Witness}

set_option maxHeartbeats 1000000 in
theorem calls (ok : compute ctx i v k r = .ok c) : Calls ctx i v k r c := by
  unfold compute at ok
  obtain ⟨_, h140, ok⟩ := bind_ok ok
  obtain ⟨_, h205, ok⟩ := bind_ok ok
  obtain ⟨_, h206, ok⟩ := bind_ok ok
  obtain ⟨_, h207, ok⟩ := bind_ok ok
  obtain ⟨_, h208, ok⟩ := bind_ok ok
  obtain ⟨_, h209, ok⟩ := bind_ok ok
  obtain ⟨_, h210, ok⟩ := bind_ok ok
  obtain ⟨_, h211, ok⟩ := bind_ok ok
  obtain ⟨_, h228, ok⟩ := bind_ok ok
  obtain ⟨_, h229, ok⟩ := bind_ok ok
  obtain ⟨_, h230, ok⟩ := bind_ok ok
  obtain ⟨_, h232, ok⟩ := bind_ok ok
  obtain ⟨_, h212, ok⟩ := bind_ok ok
  obtain ⟨_, h213, ok⟩ := bind_ok ok
  obtain ⟨_, h214, ok⟩ := bind_ok ok
  obtain ⟨_, h216, ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  exact ⟨h140, h205, h206, h207, h208, h209, h210, h211,
    h228, h229, h230, h232, h212, h213, h214, h216⟩

def points (v : Values) (c : Curve) : List (String × Point) :=
  [("%v0", firstInput v),
   ("%v3", secondInput v),
   ("%v140", c.amount),
   ("%v205", c.mask),
   ("%v206", c.inverse),
   ("%v207", c.first),
   ("%v208", c.shared),
   ("%v209", c.masked),
   ("%v210", c.negative),
   ("%v211", c.second),
   ("%v228", c.oldShared),
   ("%v229", c.oldInverse),
   ("%v230", c.oldPlain),
   ("%v232", c.oldAmount),
   ("%v212", c.nextShared),
   ("%v213", c.nextInverse),
   ("%v214", c.nextPlain),
   ("%v216", c.nextAmount)]

def validPoint (ctx : EvalContext) (p : Point) : _root_.Bool :=
  decide (p.1 < Field.modulus ∧ p.2 < Field.modulus) &&
    match ctx.jubjub.pointValid p with
    | .ok () => Bool.true
    | .error _ => Bool.false

theorem valid_iff {p : Point} : validPoint ctx p = Bool.true ↔ ValidPoint ctx p := by
  cases eq : ctx.jubjub.pointValid p <;> simp [validPoint, ValidPoint, eq]

def validate (ctx : EvalContext) (v : Values) (c : Curve) : _root_.Bool :=
  (points v c).all (fun pair => validPoint ctx pair.2) &&
    decide (c.oldPlain = c.oldAmount ∧ c.nextPlain = c.nextAmount)

theorem validated (ok : validate ctx v c = Bool.true) :
    (∀ pair ∈ points v c, ValidPoint ctx pair.2) ∧
    c.oldPlain = c.oldAmount ∧ c.nextPlain = c.nextAmount := by
  simpa only [validate, Bool.and_eq_true, List.all_eq_true, valid_iff, decide_eq_true_eq] using ok

structure Ready (ctx : EvalContext) (i : Inputs) (v : Values) (k r : Exponent) (c : Curve) : Prop where
  first : ctx.jubjub.fromCoordinates v.a.val v.b.val = .ok (firstInput v)
  second : ctx.jubjub.fromCoordinates v.c.val v.d.val = .ok (secondInput v)
  validKey : ValidPoint ctx (key v)
  computed : compute ctx i v k r = .ok c
  validated : validate ctx v c = Bool.true

def values (v : Values) (c : Curve) : List (String × Scalar) :=
  [("%v1", v.a), ("%v2", v.b), ("%v4", v.c), ("%v5", v.d),
   ("%v233", one), ("%v234", one), ("%v235", one), ("%v236", one),
   ("%v239", scalar c.first.1), ("%v240", scalar c.first.2),
   ("%v241", scalar c.second.1), ("%v242", scalar c.second.2)]

def install (i : Inputs) (v : Values) (c : Curve) (base : Witness) : Witness :=
  {base with
    native := fun n => ((values v c).lookup n).getD (base.native n)
    point := fun n => ((points v c).lookup n).getD (base.point n)
    exponent := fun n => if n = "%v139" then exponent i.amount.val
      else if n = "%v231" then exponent i.balance.val
      else if n = "%v215" then exponent (remaining i)
      else base.exponent n}

structure Bound (i : Inputs) (v : Values) (c : Curve) (w : Witness) : Prop where
  wires : ∀ n x, (n,x) ∈ values v c → w.native n = x
  points : ∀ n p, (n,p) ∈ points v c → w.point n = p
  amount : w.exponent "%v139" = exponent i.amount.val
  old : w.exponent "%v231" = exponent i.balance.val
  next : w.exponent "%v215" = exponent (remaining i)

set_option maxHeartbeats 1000000 in
theorem installed (i : Inputs) (v : Values) (c : Curve) (base : Witness) :
    Bound i v c (install i v c base) := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · intro n x h
    simp only [values, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> rfl
  · intro n x h
    simp only [points, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> rfl

structure Linked (i : Inputs) (v : Values) (k r : Exponent) (w : Witness) : Prop where
  a : w.native "%input_balanceC1X" = v.a
  b : w.native "%input_balanceC1Y" = v.b
  c : w.native "%input_balanceC2X" = v.c
  d : w.native "%input_balanceC2Y" = v.d
  kx : w.native "%v237" = v.kx
  ky : w.native "%v238" = v.ky
  key : w.point "%v136" = key v
  sk : w.exponent "%v135" = k
  random : w.exponent "%v204" = r
  amount : (w.native "%input_value").val = i.amount.val
  balance : (w.native "%input_$helper14").val = i.balance.val
  remaining : (w.native "%v138").val = remaining i

def indices := List.range' 204 8 ++ [345,346] ++ List.range' 410 7 ++ List.range' 447 3 ++
  List.range' 436 8 ++ List.range' 417 5 ++ List.range' 444 3

/-- The width rows at 203 and 344 belong to the private and debit slices. -/
def rows : List Step :=
  Balance.inputs ++ Balance.update ++ Balance.coordinates.tail ++
    (NativeOpening.opening "%v0" "%v3" NativeOpening.balance "%v228" "%v229" "%v230"
      "%v231" "%v232" "%v233" "%v234").tail ++
    (NativeOpening.opening "%v207" "%v211" NativeOpening.remainder "%v212" "%v213" "%v214"
      "%v215" "%v216" "%v235" "%v236").tail

private theorem coord (p : Point) (ok : ValidPoint ctx p) :
    ValidPoint ctx p ∧ ((scalar p.1).val, (scalar p.2).val) = p :=
  ⟨ok, by rw [scalar_no_wrap _ ok.1, scalar_no_wrap _ ok.2.1]⟩

private theorem inputRows (ready : Ready ctx i v k r c) (b : Bound i v c w)
    (linked : Linked i v k r w) (hash : Hash) :
    ∀ row ∈ Balance.inputs, Holds ctx hash w row := by
  have valid := (validated ready.validated).1
  simp only [points, List.forall_mem_cons] at valid
  have pts : ∀ p ∈ points v c, w.point p.1 = p.2 := fun p h => b.points p.1 p.2 h
  have fields : ∀ p ∈ values v c, w.native p.1 = p.2 := fun p h => b.wires p.1 p.2 h
  simp only [points, values, List.forall_mem_cons] at pts fields
  simp only [Balance.inputs, Balance.point, List.cons_append, List.nil_append,
    show wire 0 = "%v0" from rfl, show wire (0+1) = "%v1" from rfl,
    show wire (0+2) = "%v2" from rfl, show wire 3 = "%v3" from rfl,
    show wire (3+1) = "%v4" from rfl, show wire (3+2) = "%v5" from rfl,
    List.forall_mem_cons, List.not_mem_nil, false_implies, Holds,
    ConfidentialTokenMintNativeMeaning.Holds, Instruction.Holds, Operand.read,
    pts, fields, linked.a, linked.b, linked.c, linked.d]
  exact ⟨⟨rfl, ready.first, valid.1⟩, ⟨valid.1, rfl⟩, trivial, trivial,
    ⟨rfl, ready.second, valid.2.1⟩, ⟨valid.2.1, rfl⟩, trivial, trivial, fun _ => trivial⟩

set_option maxHeartbeats 1000000 in
theorem constraints (ready : Ready ctx i v k r c) (b : Bound i v c w)
    (linked : Linked i v k r w) (hash : Hash) :
    ∀ row ∈ rows, Holds ctx hash w row := by
  have run := calls ready.computed
  obtain ⟨valid, oldEq, nextEq⟩ := validated ready.validated
  have pts : ∀ p ∈ points v c, w.point p.1 = p.2 := fun p h => b.points p.1 p.2 h
  have fields : ∀ p ∈ values v c, w.native p.1 = p.2 := fun p h => b.wires p.1 p.2 h
  simp only [points, values, List.forall_mem_cons] at pts fields valid
  obtain ⟨v0,v3,v140,v205,v206,v207,v208,v209,v210,v211,v228,v229,v230,v232,
    v212,v213,v214,v216,_⟩ := valid
  simp only [rows, List.forall_mem_append]
  refine ⟨⟨⟨⟨inputRows ready b linked hash, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [Balance.update, List.forall_mem_cons, List.not_mem_nil, false_implies,
      Holds, ConfidentialTokenMintNativeMeaning.Holds, Operand.read, pts,
      linked.amount, linked.key, linked.random, b.amount]
    exact ⟨rfl, ⟨run.amount,v140⟩, ⟨run.mask,v205⟩, ⟨v205,run.inverse,v206⟩,
      ⟨v0,v206,run.first,v207⟩, ⟨ready.validKey,run.shared,v208⟩,
      ⟨v140,v208,run.masked,v209⟩, ⟨v209,run.negative,v210⟩,
      ⟨v3,v210,run.second,v211⟩, fun _ => trivial⟩
  · simp only [Balance.coordinates, List.tail_cons, List.forall_mem_cons, List.not_mem_nil,
      false_implies, Holds, ConfidentialTokenMintNativeMeaning.Holds, pts, fields,
      linked.key, linked.kx, linked.ky]
    exact ⟨⟨ready.validKey, rfl⟩, coord _ v207, coord _ v211, fun _ => trivial⟩
  · simp only [NativeOpening.opening, NativeOpening.balance, List.tail_cons,
      List.forall_mem_cons, List.not_mem_nil, false_implies, Holds,
      ConfidentialTokenMintNativeMeaning.Holds, Instruction.Holds, Operand.read,
      pts, fields, linked.sk, linked.balance, b.old]
    refine ⟨⟨v0, run.oldShared, v228⟩, ⟨v228, run.oldInverse, v229⟩,
      ⟨v3,v229,run.oldPlain,v230⟩, rfl, ⟨run.oldAmount,v232⟩,
      ⟨v230,v232,?_⟩, rfl, Ne.symm zero_ne_one, fun _ => trivial⟩
    simp [oldEq, bit]
  · simp only [NativeOpening.opening, NativeOpening.remainder, List.tail_cons,
      List.forall_mem_cons, List.not_mem_nil, false_implies, Holds,
      ConfidentialTokenMintNativeMeaning.Holds, Instruction.Holds, Operand.read,
      pts, fields, linked.sk, linked.remaining, b.next]
    refine ⟨⟨v207, run.nextShared, v212⟩, ⟨v212, run.nextInverse, v213⟩,
      ⟨v211,v213,run.nextPlain,v214⟩, rfl, ⟨run.nextAmount,v216⟩,
      ⟨v214,v216,?_⟩, rfl, Ne.symm zero_ne_one, fun _ => trivial⟩
    simp [nextEq, bit]

#eval show IO Unit from do
  unless decide (pick NativeProgram.expected indices = rows) && indices.eraseDups.length == 36 do
    throw <| IO.userError "wrong direct burn curve slice"

end OpenZeppelinPort.ConfidentialTokenBurn.CurveWitness
