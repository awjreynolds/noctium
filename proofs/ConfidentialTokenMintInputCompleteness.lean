import proofs.ConfidentialTokenMintSourceInputs
import proofs.ConfidentialTokenMintNativeCredit
import proofs.ConfidentialTokenMintOracles
import proofs.ConfidentialTokenMintBalanceConstruction

namespace OpenZeppelinPort.ConfidentialTokenMintInputCompleteness

open Noctium Noctium.Verification NativeRelation
open NativeRelationJson (littleEndianValue)
open ConfidentialTokenMintNativeMeaning ConfidentialTokenMintRelation
open ConfidentialTokenMintSupply (uint128Max mintEntry)
open ConfidentialTokenMintSourceInputs (Canonical)

/-- Values in source declaration order, before the ledger read tape. -/
structure Inputs where
  recipient : List Nat
  value : Nat
  pk : Nat × Nat
  previous1 : Nat × Nat
  previous2 : Nat × Nat
  epoch : Nat
  seed : List Nat
  deriving Repr

def Inputs.source (i : Inputs) : EvalEnv :=
  [("recipient", .bytes 32 i.recipient), ("value", .uint uint128Max i.value),
   ("recipientPk", .jubjubPoint i.pk.1 i.pk.2),
   ("previousC1X", .native i.previous1.1), ("previousC1Y", .native i.previous1.2),
   ("previousC2X", .native i.previous2.1), ("previousC2Y", .native i.previous2.2),
   ("epoch", .uint (2 ^ 64 - 1) i.epoch), ("$helper8", .bytes 32 i.seed)]

def Inputs.high (i : Inputs) := i.recipient[31]?.getD 0
def Inputs.low (i : Inputs) := littleEndianValue (i.recipient.take 31)

def Inputs.arguments (i : Inputs) : List Scalar := [scalar i.high, scalar i.low, scalar i.value]

def Inputs.publicValues (i : Inputs) : List Scalar :=
  [i.pk.1, i.pk.2, i.previous1.1, i.previous1.2, i.previous2.1, i.previous2.2, i.epoch].map scalar

/-- Ledger-only fields come from the ledger witness. Neither the arguments
nor the private tape depend on them. -/
def Inputs.streams (i : Inputs) (w : Witness) : InputStreams :=
  ⟨i.publicValues ++ (publicNames.drop 7).map w.native, i.seed.map scalar⟩

def nativeNames : List String :=
  ["%input_recipient_call_chunk_0", "%input_recipient_call_chunk_1", "%input_value",
   "%input_recipientPk_x", "%input_recipientPk_y", "%input_previousC1X", "%input_previousC1Y",
   "%input_previousC2X", "%input_previousC2Y", "%input_epoch",
   "%v1", "%v2", "%v4", "%v5", "%v7", "%v8"] ++ seedNames

def pointNames : List String := ["%v0", "%v3", "%v6", "%v10"]
def exponentNames : List String := ["%v9"]
def digestNames : List String := []

private def fields (i : Inputs) (name : String) : Scalar :=
  if name ∈ seedNames then scalar (i.seed[seedNames.idxOf name]?.getD 0)
  else scalar (match name with
    | "%input_recipient_call_chunk_0" => i.high
    | "%input_recipient_call_chunk_1" => i.low
    | "%input_value" => i.value
    | "%input_recipientPk_x" | "%v1" => i.pk.1
    | "%input_recipientPk_y" | "%v2" => i.pk.2
    | "%input_previousC1X" | "%v4" => i.previous1.1
    | "%input_previousC1Y" | "%v5" => i.previous1.2
    | "%input_previousC2X" | "%v7" => i.previous2.1
    | "%input_previousC2Y" | "%v8" => i.previous2.2
    | _ => i.epoch)

def Inputs.amount (i : Inputs) : Fin Jubjub.scalarOrder :=
  ⟨i.value % Jubjub.scalarOrder, Nat.mod_lt _ (by decide)⟩

/-- Fill exactly the wire lanes produced or consumed by the first 89 rows. -/
def Inputs.install (i : Inputs) (amountPoint : Nat × Nat) (base : Witness) : Witness :=
  { native := fun n => if n ∈ nativeNames then fields i n else base.native n
    point := fun n => if n ∈ pointNames then
      match n with
      | "%v0" => i.pk
      | "%v3" => i.previous1
      | "%v6" => i.previous2
      | _ => amountPoint
      else base.point n
    exponent := fun n => if n ∈ exponentNames then i.amount else base.exponent n
    digest := base.digest }

variable {i : Inputs} {amountPoint : Nat × Nat} {base w : Witness} {ctx : EvalContext}
    {p : MintProgram} {bytes : ArtifactBytes.Bytes}

theorem native_frame {name : String} (outside : name ∉ nativeNames) :
    (i.install amountPoint base).native name = base.native name := ite_eq_right outside

theorem point_frame {name : String} (outside : name ∉ pointNames) :
    (i.install amountPoint base).point name = base.point name := ite_eq_right outside

theorem exponent_frame {name : String} (outside : name ∉ exponentNames) :
    (i.install amountPoint base).exponent name = base.exponent name := ite_eq_right outside

theorem digest_frame (name : String) :
    (i.install amountPoint base).digest name = base.digest name := rfl

structure Bound (i : Inputs) (amountPoint : Nat × Nat) (w : Witness) : Prop where
  high : w.native "%input_recipient_call_chunk_0" = scalar i.high
  low : w.native "%input_recipient_call_chunk_1" = scalar i.low
  value : w.native "%input_value" = scalar i.value
  x : w.native "%input_recipientPk_x" = scalar i.pk.1
  y : w.native "%input_recipientPk_y" = scalar i.pk.2
  c1x : w.native "%input_previousC1X" = scalar i.previous1.1
  c1y : w.native "%input_previousC1Y" = scalar i.previous1.2
  c2x : w.native "%input_previousC2X" = scalar i.previous2.1
  c2y : w.native "%input_previousC2Y" = scalar i.previous2.2
  epoch : w.native "%input_epoch" = scalar i.epoch
  seed : seedNames.map w.native = i.seed.map scalar
  key : w.point "%v0" = i.pk
  keyX : w.native "%v1" = scalar i.pk.1
  keyY : w.native "%v2" = scalar i.pk.2
  first : w.point "%v3" = i.previous1
  firstX : w.native "%v4" = scalar i.previous1.1
  firstY : w.native "%v5" = scalar i.previous1.2
  second : w.point "%v6" = i.previous2
  secondX : w.native "%v7" = scalar i.previous2.1
  secondY : w.native "%v8" = scalar i.previous2.2
  exponent : w.exponent "%v9" = i.amount
  generator : w.point "%v10" = amountPoint

theorem installed (i : Inputs) (amountPoint : Nat × Nat) (base : Witness)
    (size : i.seed.length = 32) : Bound i amountPoint (i.install amountPoint base) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have distinct : seedNames.Nodup := by decide
  have len : seedNames.length = 32 := rfl
  apply List.ext_getElem
  · rw [List.length_map, List.length_map, size, len]
  intro j left right
  simp only [List.length_map] at left right
  rw [List.getElem_map, List.getElem_map]
  have mem : seedNames[j] ∈ seedNames := List.getElem_mem _
  have jbound : j < i.seed.length := by simpa using right
  have seedRow : ∀ n ∈ seedNames, (i.install amountPoint base).native n =
      scalar (i.seed[seedNames.idxOf n]?.getD 0) := by
    intro n hn
    have present : n ∈ nativeNames := List.mem_append_right _ hn
    simp only [Inputs.install, fields, present, hn, ↓reduceIte]
  refine (seedRow _ mem).trans (congrArg scalar ?_)
  refine (congrArg (fun k => i.seed[k]?.getD 0) (distinct.idxOf_getElem j left)).trans ?_
  exact congrArg (fun v => v.getD 0) (List.getElem?_eq_getElem jbound)


structure Bounds (ctx : EvalContext) (i : Inputs) : Prop where
  recipient : ValidDigest i.recipient
  amount : i.value ≤ uint128Max
  key : ValidPoint ctx i.pk
  c1x : i.previous1.1 < Field.modulus
  c1y : i.previous1.2 < Field.modulus
  c2x : i.previous2.1 < Field.modulus
  c2y : i.previous2.2 < Field.modulus
  epoch : i.epoch ≤ 2 ^ 64 - 1
  seed : ValidDigest i.seed

structure Oracles (ctx : EvalContext) (i : Inputs) (amountPoint : Nat × Nat) : Prop where
  first : ValidPoint ctx i.previous1
  second : ValidPoint ctx i.previous2
  generator : ctx.jubjub.mulGenerator i.amount.val = .ok amountPoint
  valid : ValidPoint ctx amountPoint

private theorem pack_le (xs : List Nat) (fits : ∀ b ∈ xs, b < 256) :
    littleEndianValue xs < 256 ^ xs.length ∧
      littleEndian (littleEndianValue xs) xs.length = xs := by
  induction xs with
  | nil => exact ⟨by decide, rfl⟩
  | cons b rest ih =>
    have h := fits b (by simp)
    obtain ⟨bound, round⟩ := ih (fun x mem => fits x (List.mem_cons_of_mem _ mem))
    rw [List.length_cons, Nat.pow_succ, littleEndianValue, littleEndian]
    have lo : (b + 256 * littleEndianValue rest) % 256 = b := by omega
    have hi : (b + 256 * littleEndianValue rest) / 256 = littleEndianValue rest := by omega
    exact ⟨by omega, by rw [lo, hi, round]⟩

/-- A canonical Bytes32 value is exactly two FAB fields in high-first order. -/
theorem packed {bs : List Nat} (valid : ValidDigest bs) :
    littleEndianValue (bs.take 31) < 2 ^ 248 ∧ bs[31]?.getD 0 < 256 ∧
      littleEndian (littleEndianValue (bs.take 31)) 31 ++ [bs[31]?.getD 0] = bs := by
  have size := valid.1
  have pos : 31 < bs.length := by omega
  obtain ⟨bound, eq⟩ := pack_le (bs.take 31) (fun x mem => valid.2 x (List.mem_of_mem_take mem))
  rw [List.length_take_of_le (Nat.le_of_lt pos)] at bound eq
  rw [List.getElem?_eq_getElem pos, Option.getD_some, eq]
  refine ⟨bound, valid.2 _ (List.getElem_mem pos), ?_⟩
  have seq := List.take_append_drop 31 bs
  rw [List.drop_eq_getElem_cons pos, List.drop_eq_nil_of_le (by omega)] at seq
  exact seq

/-- The evaluator and the native relation use the same high-first Bytes32 fields. -/
theorem chunks {bs : List Nat} (v : ValidDigest bs) :
    (mint_semantics_helper% bytesFieldChunk) 32 0 bs = bs[31]?.getD 0 ∧
    (mint_semantics_helper% bytesFieldChunk) 32 1 bs = littleEndianValue (bs.take 31) := by
  obtain ⟨bound, _, packedEq⟩ := packed v
  have size : (littleEndian (littleEndianValue (bs.take 31)) 31).length = 31 := by rfl
  constructor
  · have drop : bs.drop 31 = [bs[31]?.getD 0] :=
      (congrArg (List.drop 31) packedEq.symm).trans (List.drop_left' size)
    change (Id.run do
      let mut result := 0
      for (value, index) in (bs.drop 31 |>.take 1).zipIdx do
        result := result + value * 256 ^ index
      return result) = _
    rw [drop]
    change 0 + bs[31]?.getD 0 * 1 = _
    simp
  · exact ConfidentialTokenMintBalanceConstruction.source_low31 _ _ bound
      ((congrArg (List.take 31) packedEq.symm).trans (List.take_left' size))


private def Has (ctx : EvalContext) (env : EvalEnv) (decl : String × Ty) : Prop :=
  ∃ v, (Expr.ref decl.1 : Expr decl.2).eval ctx env = .ok v

private theorem byte_bounds {env : EvalEnv} {name : String} {bs : List Nat}
    (admitted : Has ctx env (name, .bytes 32))
    (found : env.lookup name = some (.bytes 32 bs)) : ValidDigest bs := by
  obtain ⟨v, ok⟩ := admitted
  simp only [Expr.eval, found, Value.as, beq_self_eq_true, Bool.true_and] at ok
  cases h : (bs.length == 32 && bs.all (· ≤ 255)) with
  | «false» => simp [h] at ok
  | «true» =>
    obtain ⟨len, fits⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨beq_iff_eq.mp len, fun b mem =>
      Nat.lt_succ_of_le (of_decide_eq_true (List.all_eq_true.mp fits _ mem))⟩

private theorem native_bound {env : EvalEnv} {name : String} {n : Nat}
    (modulus : ctx.modulus = Field.modulus) (admitted : Has ctx env (name, .native))
    (found : env.lookup name = some (.native n)) : n < Field.modulus := by
  obtain ⟨v, ok⟩ := admitted
  by_cases h : n < Field.modulus
  · exact h
  · simp [Expr.eval, found, Value.as, canonical_eq, modulus, h] at ok; contradiction

private theorem unsigned_bound {env : EvalEnv} {name : String} {n max : Nat}
    (admitted : Has ctx env (name, .uint max))
    (found : env.lookup name = some (.uint max n)) : n ≤ max := by
  obtain ⟨v, ok⟩ := admitted
  by_cases h : n ≤ max
  · exact h
  · simp [Expr.eval, found, Value.as, canonical_eq, h] at ok; contradiction

private theorem point_bounds {env : EvalEnv} {name : String} {p : Nat × Nat}
    (modulus : ctx.modulus = Field.modulus) (admitted : Has ctx env (name, .jubjubPoint))
    (found : env.lookup name = some (.jubjubPoint p.1 p.2)) : ValidPoint ctx p := by
  obtain ⟨v, ok⟩ := admitted
  simp only [Expr.eval, found, Value.as, canonical_eq, modulus] at ok
  cases valid : ctx.jubjub.pointValid p with
  | error e => simp [valid, show (Except.error e : Except String Unit).isOk = Bool.false from rfl] at ok
               contradiction
  | ok u =>
    cases u
    by_cases hx : p.1 < Field.modulus
    · by_cases hy : p.2 < Field.modulus
      · exact ⟨hx, hy, valid⟩
      · simp [hy] at ok; contradiction
    · simp [hx] at ok; contradiction

/-- Extract ordinary value and size bounds directly from source evaluation. -/
theorem bounds (modulus : ctx.modulus = Field.modulus) (canonical : Canonical ctx i.source) :
    Bounds ctx i := by
  have refs : ∀ decl ∈ ConfidentialTokenMintSourceInputs.schema, Has ctx i.source decl := by
    rw [← ConfidentialTokenMintSourceInputs.actual_inputs]
    intro decl mem
    obtain ⟨input, h, rfl⟩ := List.mem_map.mp mem
    exact canonical.references input h
  simp only [ConfidentialTokenMintSourceInputs.schema, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true] at refs
  obtain ⟨addr, amount, key, c1x, c1y, c2x, c2y, epoch, seed⟩ := refs
  exact ⟨byte_bounds addr rfl, unsigned_bound amount rfl, point_bounds modulus key rfl,
    native_bound modulus c1x rfl, native_bound modulus c1y rfl,
    native_bound modulus c2x rfl, native_bound modulus c2y rfl,
    unsigned_bound epoch rfl, byte_bounds seed rfl⟩


private theorem scalar_preserves {x : Nat} (small : x < Field.modulus) : (scalar x).val = x :=
  Nat.mod_eq_of_lt small

theorem high_bound (b : Bounds ctx i) : i.high < 256 := (packed b.recipient).2.1

theorem low_bound (b : Bounds ctx i) : i.low < 2 ^ 248 := (packed b.recipient).1

theorem high_exact (b : Bounds ctx i) : (scalar i.high).val = i.high :=
  scalar_preserves (Nat.lt_trans (high_bound b) (by decide))

theorem low_exact (b : Bounds ctx i) : (scalar i.low).val = i.low :=
  scalar_preserves (Nat.lt_trans (low_bound b) (by decide))

theorem amount_exact (b : Bounds ctx i) : (scalar i.value).val = i.value :=
  scalar_preserves (Nat.lt_of_le_of_lt b.amount (by decide))

theorem epoch_exact (b : Bounds ctx i) : (scalar i.epoch).val = i.epoch :=
  scalar_preserves (Nat.lt_of_le_of_lt b.epoch (by decide))

theorem recipient_exact (b : Bounds ctx i) (bound : Bound i amountPoint w) :
    ConfidentialTokenMintNativeReads.recipient w.native = i.recipient := by
  rw [ConfidentialTokenMintNativeReads.recipient, bound.low, bound.high, low_exact b, high_exact b]
  exact (packed b.recipient).2.2

theorem seed_exact (b : Bounds ctx i) :
    (i.seed.map scalar).map Fin.val = i.seed := by
  rw [List.map_map]
  exact List.map_congr_left (fun x h => scalar_preserves
    (Nat.lt_trans (b.seed.2 x h) (by decide))) |>.trans (List.map_id i.seed)

theorem source_roundtrip (b : Bounds ctx i) (bound : Bound i amountPoint w) :
    ConfidentialTokenMintSourceInputs.environment w (i.streams w) = i.source := by
  simp only [ConfidentialTokenMintSourceInputs.environment, Inputs.source, Inputs.streams,
    recipient_exact b bound, bound.value, amount_exact b, bound.x, bound.y,
    scalar_preserves b.key.1, scalar_preserves b.key.2.1, bound.c1x, bound.c1y, bound.c2x, bound.c2y,
    scalar_preserves b.c1x, scalar_preserves b.c1y, scalar_preserves b.c2x, scalar_preserves b.c2y,
    bound.epoch, epoch_exact b, seed_exact b]

private theorem seed_rows (b : Bounds ctx i) (bound : Bound i amountPoint w) (hash : Hash) :
    ∀ row ∈ seedRows, Holds ctx hash w row := by
  intro row mem
  obtain ⟨name, used, row⟩ := List.mem_flatMap.mp mem
  have field : w.native name ∈ i.seed.map scalar := by
    rw [← bound.seed]
    exact List.mem_map_of_mem used
  obtain ⟨x, hx, val⟩ := List.mem_map.mp field
  have byte := b.seed.2 x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at row
  rcases row with rfl | rfl
  · trivial
  · change (w.native name).val < 2 ^ 8
    rw [← val, scalar_preserves (Nat.lt_trans byte (by decide))]
    exact byte

open ConfidentialTokenMintNativeSupply (supplyCall supplyProgram)

private theorem value_row (length : p.rows.length = 317)
    (selected : p.selected = supplyProgram.instructions.map Row.scalar) :
    (p.rows.drop 2).take 1 = [.scalar (.bits (.reference "%input_value") 128)] := by
  have first := congrArg (List.take 1) selected
  unfold MintProgram.selected at first
  rw [List.take_append_of_le_length (by simp [length]),
    List.take_append_of_le_length (by simp [length]), List.take_take] at first
  exact first

theorem tapes (header : p.arguments = supplyCall.arguments) (layout : Layout p)
    (bound : Bound i amountPoint w) :
    p.arguments.map w.native = i.arguments ∧
    (inputNames p.rows .public).map w.native = (i.streams w).publicValues ∧
    (inputNames p.rows .private).map w.native = (i.streams w).privateValues := by
  rw [header, layout.2.2.1, layout.2.2.2.1]
  refine ⟨?_, ?_, bound.seed⟩
  · simp only [supplyCall, List.map_cons, List.map_nil, Inputs.arguments,
      bound.high, bound.low, bound.value]
  · rw [← List.take_append_drop 7 publicNames, List.map_append]
    change (publicNames.take 7).map w.native ++ (publicNames.drop 7).map w.native =
      i.publicValues ++ (publicNames.drop 7).map w.native
    congr 1
    simp only [Inputs.publicValues, publicNames, List.take_succ_cons, List.take_zero,
      List.map_cons, List.map_nil, bound.x, bound.y, bound.c1x, bound.c1y, bound.c2x,
      bound.c2y, bound.epoch]

private def pointRows (x y pt ox oy : String) : List Row :=
  [.fromCoordinates (.reference x) (.reference y) pt,
   .intoCoordinates pt ox oy,
   .scalar (.equal (.reference x) (.reference ox)),
   .scalar (.equal (.reference y) (.reference oy))]

private theorem point_rows {x y pt ox oy : String} {q : Nat × Nat} (hash : Hash)
    (laws : ConfidentialTokenMintOracles.Laws ctx)
    (valid : ValidPoint ctx q) (point : w.point pt = q)
    (px : w.native x = scalar q.1) (py : w.native y = scalar q.2)
    (outX : w.native ox = scalar q.1) (outY : w.native oy = scalar q.2) :
    ∀ row ∈ pointRows x y pt ox oy, Holds ctx hash w row := by
  simp only [pointRows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, Holds, Instruction.Holds, Operand.read, point, px, py, outX, outY,
    scalar_preserves valid.1, scalar_preserves valid.2.1, laws.roundtrip valid, valid]

private def pub (name : String) := Row.scalar (.input .public name)

private theorem first_rows (hash : Hash) (laws : ConfidentialTokenMintOracles.Laws ctx)
    (b : Bounds ctx i) (bound : Bound i amountPoint w)
    (layout : ConfidentialTokenMintNativeCredit.CreditLayout p) :
    ∀ row ∈ (p.rows.drop 3).take 12, Holds ctx hash w row := by
  rw [layout.1]
  change ∀ row ∈ [pub "%input_recipientPk_x", pub "%input_recipientPk_y"] ++
    pointRows "%input_recipientPk_x" "%input_recipientPk_y" "%v0" "%v1" "%v2" ++
    [pub "%input_previousC1X", pub "%input_previousC1Y", pub "%input_previousC2X",
      pub "%input_previousC2Y", pub "%input_epoch", .scalar (.bits (.reference "%input_epoch") 64)],
    Holds ctx hash w row
  rw [List.forall_mem_append, List.forall_mem_append]
  refine ⟨⟨?_, point_rows hash laws b.key bound.key bound.x bound.y bound.keyX bound.keyY⟩, ?_⟩
  · simp [pub, Holds, Instruction.Holds]
  · have epoch : i.epoch < 2 ^ 64 := by have := b.epoch; omega
    simp [pub, Holds, Instruction.Holds, Operand.read, bound.epoch, epoch_exact b, epoch]

private theorem prior_rows (hash : Hash) (laws : ConfidentialTokenMintOracles.Laws ctx)
    (b : Bounds ctx i) (oracle : Oracles ctx i amountPoint) (bound : Bound i amountPoint w)
    (layout : ConfidentialTokenMintNativeCredit.CreditLayout p) :
    ∀ row ∈ (p.rows.drop 79).take 10, Holds ctx hash w row := by
  rw [layout.2.1]
  change ∀ row ∈ pointRows "%input_previousC1X" "%input_previousC1Y" "%v3" "%v4" "%v5" ++
    pointRows "%input_previousC2X" "%input_previousC2Y" "%v6" "%v7" "%v8" ++
    [.scalarFromNative (.reference "%input_value") "%v9", .mulGenerator "%v9" "%v10"],
    Holds ctx hash w row
  rw [List.forall_mem_append, List.forall_mem_append]
  refine ⟨⟨point_rows hash laws oracle.first bound.first bound.c1x bound.c1y
      bound.firstX bound.firstY,
    point_rows hash laws oracle.second bound.second bound.c2x bound.c2y
      bound.secondX bound.secondY⟩, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    Holds, Operand.read, bound.value, amount_exact b, bound.exponent, bound.generator]
  exact ⟨rfl, oracle.generator, oracle.valid⟩


/-- All three call fields and the 32 private bytes keep their original values.
The two public points from the previous ciphertext and the recipient key pass
the coordinate checks under the specified oracle laws. -/
theorem complete (creditOk : ConfidentialTokenMintNativeCredit.check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (laws : ConfidentialTokenMintOracles.Laws ctx) (b : Bounds ctx i)
    (oracle : Oracles ctx i amountPoint) (bound : Bound i amountPoint w) (hash : Hash) :
    (∀ row ∈ p.rows.take 89, Holds ctx hash w row) ∧
    p.arguments.map w.native = i.arguments ∧
    (inputNames p.rows .public).map w.native = (i.streams w).publicValues ∧
    (inputNames p.rows .private).map w.native = (i.streams w).privateValues ∧
    ConfidentialTokenMintSourceInputs.environment w (i.streams w) = i.source := by
  obtain ⟨meaning, actual, parsed, credit⟩ := ConfidentialTokenMintNativeCredit.check_sound creditOk
  rw [decoded] at parsed
  cases Except.ok.inj parsed
  obtain ⟨_, actual, parsed, header, length, selected, layout⟩ :=
    ConfidentialTokenMintNativeMeaning.check_sound meaning
  rw [decoded] at parsed
  cases Except.ok.inj parsed
  obtain ⟨args, publicEq, privateEq⟩ := tapes header layout bound
  refine ⟨?_, args, publicEq, privateEq, source_roundtrip b bound⟩
  rw [List.take_add (i := 79) (j := 10), List.forall_mem_append,
    List.take_add (i := 15) (j := 64), List.forall_mem_append,
    List.take_add (i := 3) (j := 12), List.forall_mem_append,
    List.take_add (i := 2) (j := 1), List.forall_mem_append,
    layout.1, value_row length selected, layout.2.1]
  refine ⟨⟨⟨⟨?_, ?_⟩, first_rows hash laws b bound credit⟩, seed_rows b bound hash⟩,
    prior_rows hash laws b oracle bound credit⟩
  · simp only [chunkWidths, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, Holds, Instruction.Holds, Operand.read, bound.high, bound.low, high_exact b, low_exact b]
    exact ⟨high_bound b, low_bound b⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      Holds, Instruction.Holds, Operand.read, bound.value, amount_exact b]
    have amount := b.amount
    unfold uint128Max at amount
    omega

theorem reconstruct (b : Bounds ctx i) (w : Witness) :
    ConfidentialTokenMintSourceInputs.reconstruct i.arguments (i.streams w) = some i.source := by
  have seedSize : (i.seed.map scalar).length = 32 := by rw [List.length_map, b.seed.1]
  have seedFits : (i.seed.map scalar).all (fun x => x.val < 256) = Bool.true := by
    apply List.all_eq_true.mpr
    intro val hv
    obtain ⟨x, mem, rfl⟩ := List.mem_map.mp hv
    have hx := b.seed.2 x mem
    rw [scalar_preserves (Nat.lt_trans hx (by decide))]
    exact decide_eq_true hx
  have limit := And.intro (high_bound b) (And.intro (low_bound b) (And.intro b.amount
    (And.intro b.epoch (And.intro seedSize seedFits))))
  have addr : littleEndian i.low 31 ++ [i.high] = i.recipient := (packed b.recipient).2.2
  simp only [ConfidentialTokenMintSourceInputs.reconstruct, Inputs.arguments, Inputs.streams,
    Inputs.publicValues, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.take_succ_cons, List.take_zero, high_exact b, low_exact b, amount_exact b, epoch_exact b,
    scalar_preserves b.key.1, scalar_preserves b.key.2.1, scalar_preserves b.c1x,
    scalar_preserves b.c1y, scalar_preserves b.c2x, scalar_preserves b.c2y, seed_exact b,
    guard, ite_eq_left limit, addr]
  rfl


private theorem loop_success {xs : List Input} {env : EvalEnv}
    {f : Input → PUnit.{1} → Except String (ForInStep PUnit.{1})} {stop : PUnit.{1}}
    (checked : forIn xs PUnit.unit f = .ok stop)
    (admitted : ∀ input next, f input PUnit.unit = .ok next →
      next = .yield PUnit.unit ∧ ∃ v, (Expr.ref input.name : Expr input.ty).eval ctx env = .ok v) :
    ∀ input ∈ xs, ∃ v, (Expr.ref input.name : Expr input.ty).eval ctx env = .ok v := by
  induction xs with
  | nil => simp
  | cons input rest ih =>
    rw [List.forIn_cons] at checked
    obtain ⟨next, ok, tail⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok checked
    obtain ⟨rfl, value⟩ := admitted input next ok
    rw [List.forall_mem_cons]
    exact ⟨value, ih tail⟩

/-- A successful source run validates the inputs before testing constraints.
The declared order of Inputs.source makes canonicality unconditional on any
extra schema premise. -/
theorem of_run {outputs : EvalEnv} (ok : mintEntry.circuit.run ctx i.source = .ok outputs) :
    Canonical ctx i.source := by
  refine ⟨by with_unfolding_all rfl, by rfl, ?_⟩
  unfold Circuit.run at ok
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain ⟨_, _, ok⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok ok
  obtain ⟨_, validated, _⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok ok
  apply loop_success validated
  intro input next success
  split at success <;> try contradiction
  next raw lookup =>
    split at success <;> try contradiction
    next value typed =>
      split at success <;> try contradiction
      next valid =>
        cases success
        refine ⟨rfl, value, ?_⟩
        rw [Expr.eval, lookup]
        simp only [typed, valid]
        rfl


/-- This prefix extends any assignment on the other lanes. In particular,
a source run supplies the input validation used to construct the witness. -/
theorem constructed {outputs : EvalEnv}
    (creditOk : ConfidentialTokenMintNativeCredit.check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (laws : ConfidentialTokenMintOracles.Laws ctx) (ok : mintEntry.circuit.run ctx i.source = .ok outputs)
    (oracle : Oracles ctx i amountPoint) (base : Witness) (hash : Hash) :
    let chosen := i.install amountPoint base
    (∀ row ∈ p.rows.take 89, Holds ctx hash chosen row) ∧
    p.arguments.map chosen.native = i.arguments ∧
    (inputNames p.rows .public).map chosen.native = (i.streams chosen).publicValues ∧
    (inputNames p.rows .private).map chosen.native = (i.streams chosen).privateValues ∧
    ConfidentialTokenMintSourceInputs.environment chosen (i.streams chosen) = i.source := by
  have b := bounds laws.modulus (of_run ok)
  exact complete creditOk decoded laws b oracle (installed i amountPoint base b.seed.1) hash

end OpenZeppelinPort.ConfidentialTokenMintInputCompleteness
