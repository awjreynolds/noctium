import proofs.ConfidentialTokenBurnFromRandomizers

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.CurveWitness

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness ValidPoint ValidDigest)
open ConfidentialTokenMintCreditCompleteness (maskScalar low high)
open ConfidentialTokenMintSupply.MintTrace (bind_ok)
open Randomizers (Params Hashes)
open RecordInputs (point)

def exponent (n : Nat) : Fin Jubjub.scalarOrder :=
  ⟨n % Jubjub.scalarOrder, Nat.mod_lt _ (by decide)⟩

def remaining (a : Params) := a.input.balance.val - a.input.amount.val

structure Curve where
  oldShared : Nat × Nat
  oldInverse : Nat × Nat
  oldPlain : Nat × Nat
  oldAmount : Nat × Nat
  amount : Nat × Nat
  spenderMask : Nat × Nat
  spenderInverse : Nat × Nat
  spenderFirst : Nat × Nat
  spenderShared : Nat × Nat
  spenderMasked : Nat × Nat
  spenderNegative : Nat × Nat
  spenderSecond : Nat × Nat
  ownerMask : Nat × Nat
  ownerInverse : Nat × Nat
  ownerFirst : Nat × Nat
  ownerShared : Nat × Nat
  ownerMasked : Nat × Nat
  ownerNegative : Nat × Nat
  ownerSecond : Nat × Nat
  ephemeral : Nat × Nat
  shared : Nat × Nat
  nextShared : Nat × Nat
  nextInverse : Nat × Nat
  nextPlain : Nat × Nat
  nextAmount : Nat × Nat

def compute (ctx : EvalContext) (a : Params) (h : Hashes) : Except String Curve := do
  let oldShared ← ctx.jubjub.mul (point a.record.s1) (maskScalar a.digests.opening).val
  let oldInverse ← ctx.jubjub.neg oldShared
  let oldPlain ← ctx.jubjub.add (point a.record.s2) oldInverse
  let oldAmount ← ctx.jubjub.mulGenerator (exponent a.input.balance.val).val
  let amount ← ctx.jubjub.mulGenerator (exponent a.input.amount.val).val
  let spenderMask ← ctx.jubjub.mulGenerator (maskScalar h.spender).val
  let spenderInverse ← ctx.jubjub.neg spenderMask
  let spenderFirst ← ctx.jubjub.add (point a.record.s1) spenderInverse
  let spenderShared ← ctx.jubjub.mul (point a.record.spenderKey) (maskScalar h.spender).val
  let spenderMasked ← ctx.jubjub.add amount spenderShared
  let spenderNegative ← ctx.jubjub.neg spenderMasked
  let spenderSecond ← ctx.jubjub.add (point a.record.s2) spenderNegative
  let ownerMask ← ctx.jubjub.mulGenerator (maskScalar h.owner).val
  let ownerInverse ← ctx.jubjub.neg ownerMask
  let ownerFirst ← ctx.jubjub.add (point a.record.o1) ownerInverse
  let ownerShared ← ctx.jubjub.mul (point a.record.ownerKey) (maskScalar h.owner).val
  let ownerMasked ← ctx.jubjub.add amount ownerShared
  let ownerNegative ← ctx.jubjub.neg ownerMasked
  let ownerSecond ← ctx.jubjub.add (point a.record.o2) ownerNegative
  let ephemeral ← ctx.jubjub.mulGenerator (maskScalar h.memo).val
  let shared ← ctx.jubjub.mul (point a.record.ownerKey) (maskScalar h.memo).val
  let nextShared ← ctx.jubjub.mul spenderFirst (maskScalar a.digests.opening).val
  let nextInverse ← ctx.jubjub.neg nextShared
  let nextPlain ← ctx.jubjub.add spenderSecond nextInverse
  let nextAmount ← ctx.jubjub.mulGenerator (exponent (remaining a)).val
  return ⟨oldShared,
    oldInverse,
    oldPlain,
    oldAmount,
    amount,
    spenderMask,
    spenderInverse,
    spenderFirst,
    spenderShared,
    spenderMasked,
    spenderNegative,
    spenderSecond,
    ownerMask,
    ownerInverse,
    ownerFirst,
    ownerShared,
    ownerMasked,
    ownerNegative,
    ownerSecond,
    ephemeral,
    shared,
    nextShared,
    nextInverse,
    nextPlain,
    nextAmount⟩

structure Calls (ctx : EvalContext) (a : Params) (h : Hashes) (c : Curve) : Prop where
  oldShared : ctx.jubjub.mul (point a.record.s1) (maskScalar a.digests.opening).val = .ok c.oldShared
  oldInverse : ctx.jubjub.neg c.oldShared = .ok c.oldInverse
  oldPlain : ctx.jubjub.add (point a.record.s2) c.oldInverse = .ok c.oldPlain
  oldAmount : ctx.jubjub.mulGenerator (exponent a.input.balance.val).val = .ok c.oldAmount
  amount : ctx.jubjub.mulGenerator (exponent a.input.amount.val).val = .ok c.amount
  spenderMask : ctx.jubjub.mulGenerator (maskScalar h.spender).val = .ok c.spenderMask
  spenderInverse : ctx.jubjub.neg c.spenderMask = .ok c.spenderInverse
  spenderFirst : ctx.jubjub.add (point a.record.s1) c.spenderInverse = .ok c.spenderFirst
  spenderShared : ctx.jubjub.mul (point a.record.spenderKey) (maskScalar h.spender).val = .ok c.spenderShared
  spenderMasked : ctx.jubjub.add c.amount c.spenderShared = .ok c.spenderMasked
  spenderNegative : ctx.jubjub.neg c.spenderMasked = .ok c.spenderNegative
  spenderSecond : ctx.jubjub.add (point a.record.s2) c.spenderNegative = .ok c.spenderSecond
  ownerMask : ctx.jubjub.mulGenerator (maskScalar h.owner).val = .ok c.ownerMask
  ownerInverse : ctx.jubjub.neg c.ownerMask = .ok c.ownerInverse
  ownerFirst : ctx.jubjub.add (point a.record.o1) c.ownerInverse = .ok c.ownerFirst
  ownerShared : ctx.jubjub.mul (point a.record.ownerKey) (maskScalar h.owner).val = .ok c.ownerShared
  ownerMasked : ctx.jubjub.add c.amount c.ownerShared = .ok c.ownerMasked
  ownerNegative : ctx.jubjub.neg c.ownerMasked = .ok c.ownerNegative
  ownerSecond : ctx.jubjub.add (point a.record.o2) c.ownerNegative = .ok c.ownerSecond
  ephemeral : ctx.jubjub.mulGenerator (maskScalar h.memo).val = .ok c.ephemeral
  shared : ctx.jubjub.mul (point a.record.ownerKey) (maskScalar h.memo).val = .ok c.shared
  nextShared : ctx.jubjub.mul c.spenderFirst (maskScalar a.digests.opening).val = .ok c.nextShared
  nextInverse : ctx.jubjub.neg c.nextShared = .ok c.nextInverse
  nextPlain : ctx.jubjub.add c.spenderSecond c.nextInverse = .ok c.nextPlain
  nextAmount : ctx.jubjub.mulGenerator (exponent (remaining a)).val = .ok c.nextAmount

variable {ctx : EvalContext} {a : Params} {h : Hashes} {c : Curve}

set_option maxHeartbeats 1000000 in
theorem calls (ok : compute ctx a h = .ok c) : Calls ctx a h c := by
  unfold compute at ok
  obtain ⟨_, h147, ok⟩ := bind_ok ok
  obtain ⟨_, h148, ok⟩ := bind_ok ok
  obtain ⟨_, h149, ok⟩ := bind_ok ok
  obtain ⟨_, h151, ok⟩ := bind_ok ok
  obtain ⟨_, h157, ok⟩ := bind_ok ok
  obtain ⟨_, h233, ok⟩ := bind_ok ok
  obtain ⟨_, h234, ok⟩ := bind_ok ok
  obtain ⟨_, h235, ok⟩ := bind_ok ok
  obtain ⟨_, h236, ok⟩ := bind_ok ok
  obtain ⟨_, h237, ok⟩ := bind_ok ok
  obtain ⟨_, h238, ok⟩ := bind_ok ok
  obtain ⟨_, h239, ok⟩ := bind_ok ok
  obtain ⟨_, h240, ok⟩ := bind_ok ok
  obtain ⟨_, h241, ok⟩ := bind_ok ok
  obtain ⟨_, h242, ok⟩ := bind_ok ok
  obtain ⟨_, h243, ok⟩ := bind_ok ok
  obtain ⟨_, h244, ok⟩ := bind_ok ok
  obtain ⟨_, h245, ok⟩ := bind_ok ok
  obtain ⟨_, h246, ok⟩ := bind_ok ok
  obtain ⟨_, h247, ok⟩ := bind_ok ok
  obtain ⟨_, h248, ok⟩ := bind_ok ok
  obtain ⟨_, h257, ok⟩ := bind_ok ok
  obtain ⟨_, h258, ok⟩ := bind_ok ok
  obtain ⟨_, h259, ok⟩ := bind_ok ok
  obtain ⟨_, h261, ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  exact ⟨h147, h148, h149, h151, h157, h233, h234, h235, h236, h237, h238, h239, h240, h241, h242, h243, h244, h245, h246, h247, h248, h257, h258, h259, h261⟩

def points (c : Curve) :=
  [("%v147", c.oldShared),
   ("%v148", c.oldInverse),
   ("%v149", c.oldPlain),
   ("%v151", c.oldAmount),
   ("%v157", c.amount),
   ("%v233", c.spenderMask),
   ("%v234", c.spenderInverse),
   ("%v235", c.spenderFirst),
   ("%v236", c.spenderShared),
   ("%v237", c.spenderMasked),
   ("%v238", c.spenderNegative),
   ("%v239", c.spenderSecond),
   ("%v240", c.ownerMask),
   ("%v241", c.ownerInverse),
   ("%v242", c.ownerFirst),
   ("%v243", c.ownerShared),
   ("%v244", c.ownerMasked),
   ("%v245", c.ownerNegative),
   ("%v246", c.ownerSecond),
   ("%v247", c.ephemeral),
   ("%v248", c.shared),
   ("%v257", c.nextShared),
   ("%v258", c.nextInverse),
   ("%v259", c.nextPlain),
   ("%v261", c.nextAmount)]

def validPoint (ctx : EvalContext) (p : Nat × Nat) : _root_.Bool :=
  decide (p.1 < Field.modulus ∧ p.2 < Field.modulus) &&
    match ctx.jubjub.pointValid p with
    | .ok () => Bool.true
    | .error _ => Bool.false

theorem valid_iff {p : Nat × Nat} : validPoint ctx p = Bool.true ↔ ValidPoint ctx p := by
  cases eq : ctx.jubjub.pointValid p <;> simp [validPoint, ValidPoint, eq]

def validate (ctx : EvalContext) (c : Curve) : _root_.Bool :=
  (points c).all (fun pair => validPoint ctx pair.2) &&
    decide (c.oldPlain = c.oldAmount ∧ c.nextPlain = c.nextAmount)

theorem validated (ok : validate ctx c = Bool.true) :
    (∀ pair ∈ points c, ValidPoint ctx pair.2) ∧
    c.oldPlain = c.oldAmount ∧ c.nextPlain = c.nextAmount := by
  simpa only [validate, Bool.and_eq_true, List.all_eq_true, valid_iff, decide_eq_true_eq] using ok

structure Memo where
  first : List Nat
  mask : List Nat

def memo (ctx : EvalContext) (c : Curve) : Except String Memo := do
  let first ← ctx.persistentHash32 (ConfidentialTokenMintNativeMemo.pointBytes c.shared)
  let mask ← ctx.persistentHash32 (first ++ NativeMemo.domain)
  return ⟨first, mask⟩

structure Ready (ctx : EvalContext) (a : Params) (h : Hashes) (c : Curve) (m : Memo) : Prop where
  computed : compute ctx a h = .ok c
  validated : validate ctx c = Bool.true
  hashed : memo ctx c = .ok m
  first : ValidDigest m.first
  mask : ValidDigest m.mask

def values (a : Params) (c : Curve) (m : Memo) : List (String × Scalar) :=
  [("%v152", one),
   ("%v153", one),
   ("%v262", one),
   ("%v263", one),
   ("%v249", scalar c.shared.1),
   ("%v250", scalar c.shared.2),
   ("%v252", scalar (low m.first)),
   ("%v253", scalar (high m.first)),
   ("%v255", scalar (low m.mask)),
   ("%v256", scalar (high m.mask)),
   ("%v266", scalar c.spenderFirst.1),
   ("%v267", scalar c.spenderFirst.2),
   ("%v268", scalar c.spenderSecond.1),
   ("%v269", scalar c.spenderSecond.2),
   ("%v270", scalar c.ownerFirst.1),
   ("%v271", scalar c.ownerFirst.2),
   ("%v272", scalar c.ownerSecond.1),
   ("%v273", scalar c.ownerSecond.2),
   ("%v274", scalar c.ephemeral.1),
   ("%v275", scalar c.ephemeral.2),
   ("%v276", scalar (remaining a + low m.mask))]

def names := ["%v152","%v153","%v262","%v263","%v249","%v250","%v252","%v253","%v255","%v256","%v266","%v267","%v268","%v269","%v270","%v271","%v272","%v273","%v274","%v275","%v276"]

def install (a : Params) (c : Curve) (m : Memo) (base : Witness) : Witness :=
  {native := fun n => ((values a c m).lookup n).getD (base.native n)
   point := fun n => ((points c).lookup n).getD (base.point n)
   exponent := fun n => match n with
     | "%v150" => exponent a.input.balance.val
     | "%v156" => exponent a.input.amount.val
     | "%v260" => exponent (remaining a)
     | _ => base.exponent n
   digest := fun n => match n with
     | "%v251" => m.first
     | "%v254" => m.mask
     | _ => base.digest n}

def build (a : Params) (h : Hashes) (c : Curve) (m : Memo) (base : Witness) :=
  a.build (Randomizers.install h (install a c m base))

structure Bound (a : Params) (c : Curve) (m : Memo) (w : Witness) : Prop where
  fields : ∀ pair ∈ values a c m, w.native pair.1 = pair.2
  coords : ∀ pair ∈ points c, w.point pair.1 = pair.2
  old : w.exponent "%v150" = exponent a.input.balance.val
  amount : w.exponent "%v156" = exponent a.input.amount.val
  next : w.exponent "%v260" = exponent (remaining a)
  first : w.digest "%v251" = m.first
  mask : w.digest "%v254" = m.mask

set_option maxHeartbeats 1500000 in
theorem built (a : Params) (h : Hashes) (c : Curve) (m : Memo) (base : Witness)
    (separate : ∀ n ∈ names, n ∉ PrivateInputs.nativeNames) :
    Bound a c m (build a h c m base) := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · intro pair mem
    have inside : pair.1 ∈ names :=
      (show pair.1 ∈ (values a c m).map Prod.fst from List.mem_map_of_mem mem)
    unfold build Params.build RecordInputs.build CounterSetup.build EpochWitness.build
      CallerWitness.build DebitWitness.build
    rw [PrivateInputs.frame (separate _ inside)]
    simp only [values, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro pair mem
    simp only [points, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end OpenZeppelinPort.ConfidentialTokenBurnFrom.CurveWitness
