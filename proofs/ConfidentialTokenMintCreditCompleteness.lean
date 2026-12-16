import proofs.ConfidentialTokenMintSeedCompleteness
import proofs.ConfidentialTokenMintOracles
import proofs.ConfidentialTokenMintInputCompleteness
import proofs.ConfidentialTokenMintSourceConstraints

namespace OpenZeppelinPort.ConfidentialTokenMintCreditCompleteness

open Noctium Noctium.Verification NativeRelation
open NativeRelationJson (littleEndianValue)
open ConfidentialTokenMintSupply ConfidentialTokenMintSupply.MintTrace
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintInputCompleteness (Inputs Bounds Oracles)
open ConfidentialTokenMintOracles (Laws)
open ConfidentialTokenMintBalanceConstruction (source_low31 source_field_bytes extend_append)

structure CreditData where
  epochDigest : List Nat
  balanceDigest : List Nat
  memoDigest : List Nat
  amountPoint : Nat × Nat
  mask : Nat × Nat
  next1 : Nat × Nat
  credited : Nat × Nat
  shared : Nat × Nat
  next2 : Nat × Nat

def low (bs : List Nat) := littleEndianValue (bs.take 31)
def high (bs : List Nat) := bs[31]?.getD 0

def maskScalar (bs : List Nat) : Fin Jubjub.scalarOrder :=
  ⟨low bs % Jubjub.scalarOrder, Nat.mod_lt _ (by decide)⟩

def CreditData.balanceR (d : CreditData) := maskScalar d.balanceDigest
def CreditData.memoR (d : CreditData) := maskScalar d.memoDigest

abbrev balanceDomain := ConfidentialTokenMintNativeSeed.balanceDomain
abbrev memoDomain := ConfidentialTokenMintNativeSeed.memoDomain

structure Ready (i : Inputs) (ctx : EvalContext) (d : CreditData) : Prop where
  steps : ∃ env, extend ctx (creditSteps.take 19) i.source = .ok env ∧
    env.lookup "$helper10" = some (.jubjubPoint i.pk.1 i.pk.2) ∧
    env.lookup "$helper13" = some (.native i.value) ∧
    env.lookup "$helper17" = some (.jubjubScalar d.memoR.val) ∧
    env.lookup "$helper18" = some (.jubjubPoint d.next1.1 d.next1.2) ∧
    env.lookup "$helper19" = some (.jubjubPoint d.next2.1 d.next2.2)
  oracles : Oracles ctx i d.amountPoint
  epoch : ctx.persistentHash32 (littleEndian i.epoch 32) = .ok d.epochDigest
  validEpoch : ValidDigest d.epochDigest
  balance : ctx.persistentHash32 (i.seed ++ balanceDomain ++ i.recipient ++ d.epochDigest) =
    .ok d.balanceDigest
  validBalance : ValidDigest d.balanceDigest
  memo : ctx.persistentHash32 (i.seed ++ memoDomain ++ i.recipient ++ d.epochDigest) =
    .ok d.memoDigest
  validMemo : ValidDigest d.memoDigest
  mask : ctx.jubjub.mulGenerator d.balanceR.val = .ok d.mask
  validMask : ValidPoint ctx d.mask
  first : ctx.jubjub.add i.previous1 d.mask = .ok d.next1
  validFirst : ValidPoint ctx d.next1
  credit : ctx.jubjub.add i.previous2 d.amountPoint = .ok d.credited
  validCredit : ValidPoint ctx d.credited
  shared : ctx.jubjub.mul i.pk d.balanceR.val = .ok d.shared
  validShared : ValidPoint ctx d.shared
  second : ctx.jubjub.add d.credited d.shared = .ok d.next2
  validSecond : ValidPoint ctx d.next2
  balanceNZ : d.balanceR.val ≠ 0
  memoNZ : d.memoR.val ≠ 0
  recipientNZ : ¬ (i.high = 0 ∧ i.low = 0)

def nativeNames : List String :=
  ["%v75", "%v76", "%v79", "%v80", "%v82", "%v83", "%v84", "%v85",
   "%v86", "%v87", "%v88", "%v89", "%v90", "%v91", "%v92", "%v93",
   "%v94", "%v110", "%v111", "%v112", "%v113"]

def pointNames : List String :=
  ["%v95", "%v96", "%v97", "%v98", "%v99"]

def exponentNames : List String :=
  ["%v77", "%v81"]

def digestNames : List String :=
  ["%v74", "%v78"]

def install (i : Inputs) (d : CreditData) (base : Witness) : Witness :=
  { native := fun n => if n ∈ nativeNames then
      match n with
      | "%v75" => scalar (low d.balanceDigest)
      | "%v76" => scalar (high d.balanceDigest)
      | "%v79" => scalar (low d.memoDigest)
      | "%v80" => scalar (high d.memoDigest)
      | "%v82" => scalar d.balanceR.val
      | "%v83" => zero
      | "%v84" => one
      | "%v85" => one
      | "%v86" => scalar d.memoR.val
      | "%v87" => zero
      | "%v88" => one
      | "%v89" => one
      | "%v90" => bit (decide (scalar i.high = zero))
      | "%v91" => bit (decide (scalar i.low = zero))
      | "%v92" => zero
      | "%v93" => one
      | "%v94" => one
      | "%v110" => scalar d.next1.1
      | "%v111" => scalar d.next1.2
      | "%v112" => scalar d.next2.1
      | _ => scalar d.next2.2
      else base.native n
    point := fun n => if n ∈ pointNames then
      match n with
      | "%v95" => d.mask
      | "%v96" => d.next1
      | "%v97" => d.credited
      | "%v98" => d.shared
      | _ => d.next2
      else base.point n
    exponent := fun n => if n ∈ exponentNames then
      match n with
      | "%v77" => d.balanceR
      | _ => d.memoR
      else base.exponent n
    digest := fun n => if n ∈ digestNames then
      match n with
      | "%v74" => d.balanceDigest
      | _ => d.memoDigest
      else base.digest n }

variable {ctx : EvalContext} {i : Inputs} {d : CreditData} {w base : Witness}
    {hash : Hash}

theorem native_frame {name : String} (outside : name ∉ nativeNames) :
    (install i d base).native name = base.native name := ite_eq_right outside

theorem point_frame {name : String} (outside : name ∉ pointNames) :
    (install i d base).point name = base.point name := ite_eq_right outside

theorem exponent_frame {name : String} (outside : name ∉ exponentNames) :
    (install i d base).exponent name = base.exponent name := ite_eq_right outside

theorem digest_frame {name : String} (outside : name ∉ digestNames) :
    (install i d base).digest name = base.digest name := ite_eq_right outside

structure Bound (i : Inputs) (d : CreditData) (w : Witness) : Prop where
  h74 : w.digest "%v74" = d.balanceDigest
  h75 : w.native "%v75" = scalar (low d.balanceDigest)
  h76 : w.native "%v76" = scalar (high d.balanceDigest)
  h77 : w.exponent "%v77" = d.balanceR
  h78 : w.digest "%v78" = d.memoDigest
  h79 : w.native "%v79" = scalar (low d.memoDigest)
  h80 : w.native "%v80" = scalar (high d.memoDigest)
  h81 : w.exponent "%v81" = d.memoR
  h82 : w.native "%v82" = scalar d.balanceR.val
  h83 : w.native "%v83" = zero
  h84 : w.native "%v84" = one
  h85 : w.native "%v85" = one
  h86 : w.native "%v86" = scalar d.memoR.val
  h87 : w.native "%v87" = zero
  h88 : w.native "%v88" = one
  h89 : w.native "%v89" = one
  h90 : w.native "%v90" = bit (decide (scalar i.high = zero))
  h91 : w.native "%v91" = bit (decide (scalar i.low = zero))
  h92 : w.native "%v92" = zero
  h93 : w.native "%v93" = one
  h94 : w.native "%v94" = one
  h95 : w.point "%v95" = d.mask
  h96 : w.point "%v96" = d.next1
  h97 : w.point "%v97" = d.credited
  h98 : w.point "%v98" = d.shared
  h99 : w.point "%v99" = d.next2
  h110 : w.native "%v110" = scalar d.next1.1
  h111 : w.native "%v111" = scalar d.next1.2
  h112 : w.native "%v112" = scalar d.next2.1
  h113 : w.native "%v113" = scalar d.next2.2

theorem installed (i : Inputs) (d : CreditData) (base : Witness) :
    Bound i d (install i d base) := by
  constructor <;> rfl

theorem Bound.congr {w' : Witness} (b : Bound i d w)
    (native : ∀ n ∈ nativeNames, w'.native n = w.native n)
    (point : ∀ n ∈ pointNames, w'.point n = w.point n)
    (exponent : ∀ n ∈ exponentNames, w'.exponent n = w.exponent n)
    (digest : ∀ n ∈ digestNames, w'.digest n = w.digest n) :
    Bound i d w' := by
  constructor
  · exact (digest _ (by decide)).trans b.h74
  · exact (native _ (by decide)).trans b.h75
  · exact (native _ (by decide)).trans b.h76
  · exact (exponent _ (by decide)).trans b.h77
  · exact (digest _ (by decide)).trans b.h78
  · exact (native _ (by decide)).trans b.h79
  · exact (native _ (by decide)).trans b.h80
  · exact (exponent _ (by decide)).trans b.h81
  · exact (native _ (by decide)).trans b.h82
  · exact (native _ (by decide)).trans b.h83
  · exact (native _ (by decide)).trans b.h84
  · exact (native _ (by decide)).trans b.h85
  · exact (native _ (by decide)).trans b.h86
  · exact (native _ (by decide)).trans b.h87
  · exact (native _ (by decide)).trans b.h88
  · exact (native _ (by decide)).trans b.h89
  · exact (native _ (by decide)).trans b.h90
  · exact (native _ (by decide)).trans b.h91
  · exact (native _ (by decide)).trans b.h92
  · exact (native _ (by decide)).trans b.h93
  · exact (native _ (by decide)).trans b.h94
  · exact (point _ (by decide)).trans b.h95
  · exact (point _ (by decide)).trans b.h96
  · exact (point _ (by decide)).trans b.h97
  · exact (point _ (by decide)).trans b.h98
  · exact (point _ (by decide)).trans b.h99
  · exact (native _ (by decide)).trans b.h110
  · exact (native _ (by decide)).trans b.h111
  · exact (native _ (by decide)).trans b.h112
  · exact (native _ (by decide)).trans b.h113

theorem digest_ok {bytes out : List Nat}
    (evaluated : (mint_semantics_helper% evaluatePersistentHash) ctx bytes = .ok out) :
    ctx.persistentHash32 bytes = .ok out ∧ ValidDigest out := by
  change (do
      let result ← ctx.persistentHash32 bytes
      if result.length != 32 || !result.all (· ≤ 255) then
        throw "persistent-hash oracle returned a malformed Bytes32 digest"
      pure result) = (Except.ok out : Except String _) at evaluated
  obtain ⟨result, hash, accepted⟩ := bind_ok evaluated
  dsimp only at accepted
  split at accepted <;> cases accepted
  next good =>
    simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', not_or, Decidable.not_not,
      Bool.not_eq_false] at good
    exact ⟨hash, good.1, fun b mem =>
      Nat.lt_succ_of_le (of_decide_eq_true (List.all_eq_true.mp good.2 b mem))⟩

private theorem point_valid {p q : Nat × Nat} (laws : Laws ctx)
    (h : (do
      if p.1 >= ctx.modulus || p.2 >= ctx.modulus then
        throw "noncanonical Jubjub coordinate"
      ctx.jubjub.pointValid p
      pure p : Except String (Nat × Nat)) = .ok q) : p = q ∧ ValidPoint ctx q := by
  dsimp only at h
  split at h <;> try contradiction
  next good =>
    obtain ⟨u, valid, h⟩ := bind_ok h
    have same : p = q := Except.ok.inj h
    subst q
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le, laws.modulus] at good
    exact ⟨rfl, good.1, good.2, valid⟩

theorem gen_ok {env : EvalEnv} (laws : Laws ctx) {e : Expr .jubjubScalar}
    {p : Nat × Nat} (h : (Expr.jubjubMulGenerator e).eval ctx env = .ok p) :
    ∃ s, e.eval ctx env = .ok s ∧ ctx.jubjub.mulGenerator s = .ok p ∧ ValidPoint ctx p := by
  rw [Expr.eval.eq_26] at h
  obtain ⟨s, hs, h⟩ := bind_ok h
  obtain ⟨q, hq, h⟩ := bind_ok h
  obtain ⟨eq, valid⟩ := point_valid (p := q) (q := p) laws h
  exact ⟨s, hs, eq ▸ hq, valid⟩

theorem pointmul_ok {env : EvalEnv} (laws : Laws ctx) {a : Expr .jubjubPoint}
    {b : Expr .jubjubScalar} {p : Nat × Nat} (h : (a.jubjubMul b).eval ctx env = .ok p) :
    ∃ x y, a.eval ctx env = .ok x ∧ b.eval ctx env = .ok y ∧ ctx.jubjub.mul x y = .ok p ∧ ValidPoint ctx p := by
  rw [Expr.eval.eq_27] at h
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨y, hy, h⟩ := bind_ok h
  obtain ⟨q, hq, h⟩ := bind_ok h
  obtain ⟨eq, valid⟩ := point_valid (p := q) (q := p) laws h
  exact ⟨x, y, hx, hy, eq ▸ hq, valid⟩

theorem sum_ok {env : EvalEnv} (laws : Laws ctx) {a b : Expr .jubjubPoint}
    {p : Nat × Nat} (h : (a.jubjubAdd b).eval ctx env = .ok p) :
    ∃ x y, a.eval ctx env = .ok x ∧ b.eval ctx env = .ok y ∧ ctx.jubjub.add x y = .ok p ∧ ValidPoint ctx p := by
  rw [Expr.eval.eq_28] at h
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨y, hy, h⟩ := bind_ok h
  obtain ⟨q, hq, h⟩ := bind_ok h
  obtain ⟨eq, valid⟩ := point_valid (p := q) (q := p) laws h
  exact ⟨x, y, hx, hy, eq ▸ hq, valid⟩

private theorem source_bytes_ref {ctx : EvalContext} {env : EvalEnv} {name : String}
    {bs actual : List Nat} (h : (Expr.ref name : Expr (.bytes 32)).eval ctx env = .ok actual)
    (lookup : env.lookup name = some (.bytes 32 bs)) : actual = bs := by
  rw [Expr.eval.eq_65, lookup] at h
  simp only [Value.as] at h
  cases valid : (32 == 32 && bs.length == 32 && bs.all (· ≤ 255)) <;>
    simp only [valid, ite_true, ite_false, _root_.Bool.false_eq_true] at h
  · cases h
  split at h <;> cases h
  rfl

private theorem source_epoch_ref {ctx : EvalContext} {env : EvalEnv} {name : String}
    {n actual : Nat} (h : (Expr.ref name : Expr (.uint (2^64-1))).eval ctx env = .ok actual)
    (lookup : env.lookup name = some (.uint (2^64-1) n)) : actual = n := by
  rw [Expr.eval.eq_65, lookup] at h
  simp only [Value.as, beq_self_eq_true, ite_true] at h
  split at h <;> cases h
  rfl

private theorem source_epoch_digest {env : EvalEnv} {count : List Nat} {n : Nat}
    (evaluated : (Expr.persistentHashNative
      (.cast .native (.ref "$helper7" : Expr (.uint (2^64-1))))).eval ctx env = .ok count)
    (epoch : env.lookup "$helper7" = some (.uint (2^64-1) n)) :
    ctx.persistentHash32 (littleEndian n 32) = .ok count ∧ ValidDigest count := by
  rw [Expr.eval.eq_45] at evaluated
  obtain ⟨field, value, result⟩ := bind_ok evaluated
  rw [Expr.eval.eq_72] at value
  simp only [Ty.isBytes, Ty.isJubjub, Ty.isForeign, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte] at value
  obtain ⟨raw, readEpoch, converted⟩ := bind_ok value
  have same := source_epoch_ref readEpoch epoch
  change (if raw < ctx.modulus then Except.ok raw else .error "noncanonical scalar conversion") =
    (.ok field : Except String Nat) at converted
  split at converted <;> cases converted
  have hashed := digest_ok result
  rw [source_field_bytes, same] at hashed
  exact hashed

private theorem source_mask {env : EvalEnv} {domain seedBytes addressBytes epochBytes : List Nat}
    {r : Nat}
    (evaluated : (scalarHash domain).eval ctx env = .ok r)
    (seed : env.lookup "$helper9" = some (.bytes 32 seedBytes))
    (address : env.lookup "$helper0" = some (.bytes 32 addressBytes))
    (epoch : env.lookup "$helper15" = some (.bytes 32 epochBytes)) :
    ∃ bs, ctx.persistentHash32 (seedBytes ++ domain ++ addressBytes ++ epochBytes) = .ok bs ∧
      ValidDigest bs ∧ r = (maskScalar bs).val := by
  obtain ⟨raw, packed, reduced⟩ := scalar_ok evaluated
  rw [Expr.eval.eq_7] at packed
  obtain ⟨bytes, computed, accepted⟩ := bind_ok packed
  rw [Expr.eval.eq_44] at computed
  simp only [List.length_cons, List.length_nil, show
    (decide (4 < 1) || decide (4 > 32)) = Bool.false by decide,
    Bool.false_eq_true, ite_false, List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind] at computed
  obtain ⟨s, supplied, computed⟩ := bind_ok computed
  obtain ⟨tag, literal, computed⟩ := bind_ok computed
  obtain ⟨dest, destination, computed⟩ := bind_ok computed
  obtain ⟨timeDigest, current, computed⟩ := bind_ok computed
  have sameSeed := source_bytes_ref supplied seed
  have sameRecipient := source_bytes_ref destination address
  have sameCount := source_bytes_ref current epoch
  rw [Expr.eval.eq_12] at literal
  split at literal <;> cases literal
  obtain ⟨hashed, valid⟩ := digest_ok computed
  rw [sameSeed, sameRecipient, sameCount, List.nil_append] at hashed
  dsimp only at accepted
  split at accepted <;> cases accepted
  obtain ⟨small, _, packedBytes⟩ := ConfidentialTokenMintInputCompleteness.packed valid
  have lowBytes : bytes.take 31 = littleEndian (low bytes) 31 := by
    conv => lhs; rw [← packedBytes]
    exact List.take_left' (by rfl)
  refine ⟨bytes, hashed, valid, ?_⟩
  rw [reduced, source_low31 _ _ small lowBytes]
  rfl

private theorem from_checked {env : EvalEnv} {nx ny : String}
    {q : Nat × Nat} {x y : Nat} (laws : Laws ctx)
    (h : (Expr.jubjubFromCoordinates (.ref nx) (.ref ny)).eval ctx env = .ok q)
    (hx : env.lookup nx = some (.native x)) (hy : env.lookup ny = some (.native y)) :
    q = (x,y) ∧ ValidPoint ctx q := by
  refine ⟨laws.coordinates (from_ok h hx hy), ?_⟩
  rw [Expr.eval.eq_31] at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨p, _, h⟩ := bind_ok h
  exact (point_valid (p := p) laws h).2

open ConfidentialTokenMintSourceConstraints
  (required maskZero chunkZero addressZero actual_constraints eval_check)

private theorem constraints_run {env outputs : EvalEnv} {c : Circuit}
    (success : c.run ctx env = .ok outputs) :
    runConstraints ctx env c.constraints = .ok () := by
  unfold Circuit.run at success
  dsimp only at success
  split at success <;> try contradiction
  split at success <;> try contradiction
  obtain ⟨_, _, success⟩ := bind_ok success
  obtain ⟨_, _, success⟩ := bind_ok success
  obtain ⟨_, done, _⟩ := bind_ok success
  exact done

private theorem constraint_cons {env : EvalEnv} {test : Expr .bool} {rest : List (Expr .bool)}
    (success : runConstraints ctx env (test :: rest) = .ok ()) :
    test.eval ctx env = .ok Bool.true ∧ runConstraints ctx env rest = .ok () := by
  rw [runConstraints] at success
  split at success <;> try contradiction
  exact ⟨by assumption, success⟩

private theorem mask_nonzero {env : EvalEnv} {name : String} {n : Nat}
    (laws : Laws ctx)
    (success : (required (maskZero name)).eval ctx env = .ok Bool.true)
    (found : env.lookup name = some (.jubjubScalar n)) : n ≠ 0 := by
  rintro rfl
  have pos : 0 < Field.modulus := by decide
  have scalarPos : 0 < Jubjub.scalarOrder := by decide
  simp [required, maskZero, Expr.eval, found, Value.as, canonical_eq, scalarPos, laws.modulus, pos,
    Bind.bind, Except.bind, Pure.pure, Except.pure, sameValue_native_eq] at success
  contradiction

private theorem address_nonzero {env : EvalEnv} (laws : Laws ctx) (bounds : Bounds ctx i)
    (success : (required addressZero).eval ctx env = .ok Bool.true)
    (found : env.lookup "$helper0" = some (.bytes 32 i.recipient)) : ¬ (i.high = 0 ∧ i.low = 0) := by
  rintro ⟨hi, lo⟩
  have repr : littleEndian i.low 31 ++ [i.high] = i.recipient :=
    (ConfidentialTokenMintInputCompleteness.packed bounds.recipient).2.2
  rw [hi, lo] at repr
  have fetched := ConfidentialTokenMintBalanceConstruction.eval_bytes_ref (ctx := ctx) found
    bounds.recipient
  rw [← repr] at fetched
  change (Expr.ref "$helper0" : Expr (.bytes 32)).eval ctx env =
    .ok (List.replicate 32 0) at fetched
  have literal : (Expr.bytes32Literal (List.replicate 32 0)).eval ctx env =
      .ok (List.replicate 32 0) := by rw [Expr.eval]; rfl
  have pos : 0 < Field.modulus := by decide
  have blank0 : (mint_semantics_helper% bytesFieldChunk) 32 0 (List.replicate 32 0) = 0 := rfl
  have blank1 : (mint_semantics_helper% bytesFieldChunk) 32 1 (List.replicate 32 0) = 0 := rfl
  simp only [required, addressZero, chunkZero, Expr.eval, fetched, literal, laws.modulus, blank0,
    blank1, ite_eq_left pos, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
  have impossible : Bool.false = Bool.true := Except.ok.inj success
  contradiction

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem required_nonzero {outputs : EvalEnv}
    {epochHash balanceHash memoHash : List Nat} (laws : Laws ctx) (bounds : Bounds ctx i)
    (success : mintEntry.circuit.run ctx i.source = .ok outputs)
    (epochOk : ctx.persistentHash32 (littleEndian i.epoch 32) = .ok epochHash)
    (balanceOk : ctx.persistentHash32 (i.seed ++ balanceDomain ++ i.recipient ++ epochHash) =
        .ok balanceHash)
    (memoOk : ctx.persistentHash32 (i.seed ++ memoDomain ++ i.recipient ++ epochHash) =
        .ok memoHash) :
    (maskScalar balanceHash).val ≠ 0 ∧ (maskScalar memoHash).val ≠ 0 ∧
      ¬ (i.high = 0 ∧ i.low = 0) := by
  have constraints := constraints_run success
  rw [actual_constraints] at constraints
  obtain ⟨first, constraints⟩ := constraint_cons constraints
  obtain ⟨second, constraints⟩ := constraint_cons constraints
  obtain ⟨third, _⟩ := constraint_cons constraints
  rw [eval_check] at first second third
  obtain ⟨env, h, first⟩ := bind_ok first
  rw [h] at second third
  simp only [Bind.bind, Except.bind] at second third
  obtain ⟨recipient, recipientRun, h⟩ := extendCons h
  obtain ⟨_, _, h⟩ := extendCons h
  obtain ⟨_, _, h⟩ := extendCons h
  obtain ⟨_, _, h⟩ := extendCons h
  obtain ⟨_, _, h⟩ := extendCons h
  obtain ⟨_, _, h⟩ := extendCons h
  obtain ⟨epoch, epochRun, h⟩ := extendCons h
  obtain ⟨seed, seedRun, h⟩ := extendCons h
  obtain ⟨_, _, h⟩ := extendCons h
  obtain ⟨_, _, h⟩ := extendCons h
  obtain ⟨_, _, h⟩ := extendCons h
  obtain ⟨_, _, h⟩ := extendCons h
  obtain ⟨count, countRun, h⟩ := extendCons h
  obtain ⟨r, randomRun, h⟩ := extendCons h
  obtain ⟨memoR, memoRun, h⟩ := extendCons h
  have recipientEq := source_bytes_ref (bs := i.recipient) recipientRun rfl
  have epochEq := source_epoch_ref (n := i.epoch) epochRun rfl
  have seedEq := source_bytes_ref (bs := i.seed) seedRun rfl
  subst recipient epoch seed
  obtain ⟨epochHashEq, _⟩ := source_epoch_digest (n := i.epoch) countRun rfl
  have countEq := Except.ok.inj (epochHashEq.symm.trans epochOk)
  subst count
  obtain ⟨b, fromB, _, rb⟩ := source_mask (domain := balanceDomain) (seedBytes := i.seed)
    (addressBytes := i.recipient) (epochBytes := epochHash) randomRun rfl rfl rfl
  obtain ⟨m, fromM, _, rm⟩ := source_mask (domain := memoDomain) (seedBytes := i.seed)
    (addressBytes := i.recipient) (epochBytes := epochHash) memoRun rfl rfl rfl
  have bEq := Except.ok.inj (fromB.symm.trans balanceOk)
  have mEq := Except.ok.inj (fromM.symm.trans memoOk)
  subst b m r memoR
  change (Except.ok _ : Except String EvalEnv) = .ok env at h
  cases h
  exact ⟨mask_nonzero laws first rfl,
    mask_nonzero (name := "$helper17") (env := _) laws second rfl,
    address_nonzero laws bounds third rfl⟩

private theorem initial_steps {outputs : EvalEnv}
    (success : mintEntry.circuit.run ctx i.source = .ok outputs) :
    ∃ env, extend ctx (creditSteps.take 19) i.source = .ok env := by
  have h := outputs_ok success
  rw [actual_outputs, outputShape] at h
  obtain ⟨a, _, ha, _, _⟩ := cons_ok h
  rw [evalWrap] at ha
  obtain ⟨_, stepsOk, _⟩ := bind_ok ha
  have split : coords = creditSteps.take 19 ++ (creditSteps.drop 19 ++ projections) := by
    rw [← List.append_assoc, List.take_append_drop]
    rfl
  rw [split, extend_append] at stepsOk
  obtain ⟨env, first, _⟩ := bind_ok stepsOk
  exact ⟨env, first⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
/-- Recover every source hash, checked curve result, and nonzero test before
choosing a wire assignment. The modulus and coordinate decoding law come from the oracle model. -/
theorem prepare {outputs : EvalEnv} (laws : Laws ctx) (bounds : Bounds ctx i)
    (success : mintEntry.circuit.run ctx i.source = .ok outputs) :
    ∃ d, Ready i ctx d := by
  obtain ⟨env, stepsOk⟩ := initial_steps success
  have h := stepsOk
  obtain ⟨recipient, recipientRun, h⟩ := extendCons h
  obtain ⟨value, valRead, h⟩ := extendCons h
  obtain ⟨pk, pkRead, h⟩ := extendCons h
  obtain ⟨x1, x1Read, h⟩ := extendCons h
  obtain ⟨y1, y1Read, h⟩ := extendCons h
  obtain ⟨x2, x2Read, h⟩ := extendCons h
  obtain ⟨y2, y2Read, h⟩ := extendCons h
  obtain ⟨epoch, epochRun, h⟩ := extendCons h
  obtain ⟨seed, seedRun, h⟩ := extendCons h
  obtain ⟨key, keyRead, h⟩ := extendCons h
  obtain ⟨base1, base1Run, h⟩ := extendCons h
  obtain ⟨base2, base2Run, h⟩ := extendCons h
  obtain ⟨field, fieldRun, h⟩ := extendCons h
  obtain ⟨amount, amountRun, h⟩ := extendCons h
  obtain ⟨count, countRun, h⟩ := extendCons h
  obtain ⟨r, randomRun, h⟩ := extendCons h
  obtain ⟨memoR, memoRun, h⟩ := extendCons h
  obtain ⟨next1, next1Run, h⟩ := extendCons h
  obtain ⟨next2, next2Run, h⟩ := extendCons h
  have recipientEq := source_bytes_ref (bs := i.recipient) recipientRun rfl
  have epochEq := source_epoch_ref (n := i.epoch) epochRun rfl
  have seedEq := source_bytes_ref (bs := i.seed) seedRun rfl
  have valueEq : value = i.value := (Value.uint.inj (Option.some.inj
    ((ref_ok valRead).symm.trans (show _ = some (Value.uint uint128Max i.value) from rfl)))).2
  have pkEq := refPoint (q := i.pk) pkRead rfl
  have x1Eq := refNative (y := i.previous1.1) x1Read rfl
  have y1Eq := refNative (y := i.previous1.2) y1Read rfl
  have x2Eq := refNative (y := i.previous2.1) x2Read rfl
  have y2Eq := refNative (y := i.previous2.2) y2Read rfl
  subst recipient value pk x1 y1 x2 y2 epoch seed
  have keyEq := refPoint (q := i.pk) keyRead rfl
  have fieldEq := valueCast (y := i.value) fieldRun rfl
  obtain ⟨firstEq, firstValid⟩ := from_checked (x := i.previous1.1) (y := i.previous1.2)
    laws base1Run rfl rfl
  obtain ⟨secondEq, secondValid⟩ := from_checked (x := i.previous2.1) (y := i.previous2.2)
    laws base2Run rfl rfl
  subst key field base1 base2
  obtain ⟨epochHash, epochValid⟩ := source_epoch_digest (n := i.epoch) countRun rfl
  obtain ⟨b, balanceHash, balanceValid, rb⟩ := source_mask (domain := balanceDomain)
    (seedBytes := i.seed) (addressBytes := i.recipient) (epochBytes := count) randomRun rfl rfl rfl
  obtain ⟨m, memoHash, memoValid, rm⟩ := source_mask (domain := memoDomain)
    (seedBytes := i.seed) (addressBytes := i.recipient) (epochBytes := count) memoRun rfl rfl rfl
  subst r memoR
  obtain ⟨bNZ, mNZ, addrNZ⟩ := required_nonzero laws bounds success epochHash balanceHash memoHash
  obtain ⟨s, hs, genAmount, validAmount⟩ := gen_ok laws amountRun
  obtain ⟨v, hv, sEq⟩ := scalar_ok hs
  rw [sEq, refNative (y := i.value) hv rfl] at genAmount
  obtain ⟨left, mask, leftRead, maskRun, add1, valid1⟩ := sum_ok laws next1Run
  obtain ⟨s1, hs1, genMask, maskValid⟩ := gen_ok laws maskRun
  rw [refScalar (y := (maskScalar b).val) hs1 rfl] at genMask
  rw [refPoint (q := i.previous1) leftRead rfl] at add1
  obtain ⟨credited, shared, creditedRun, sharedRun, add2, valid2⟩ := sum_ok laws next2Run
  obtain ⟨right, incrementPoint, rightRead, incRead, credit, creditValid⟩ := sum_ok laws creditedRun
  obtain ⟨k, s2, hk, hs2, mulKey, sharedValid⟩ := pointmul_ok laws sharedRun
  rw [refPoint (q := i.previous2) rightRead rfl, refPoint (q := amount) incRead rfl] at credit
  rw [refPoint (q := i.pk) hk rfl, refScalar (y := (maskScalar b).val) hs2 rfl] at mulKey
  change (Except.ok _ : Except String EvalEnv) = .ok env at h
  cases h
  exact ⟨⟨count, b, m, amount, mask, next1, credited, shared, next2⟩,
    ⟨_, stepsOk, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨firstValid, secondValid, genAmount, validAmount⟩,
    epochHash, epochValid, balanceHash, balanceValid, memoHash, memoValid,
    genMask, maskValid, add1, valid1, credit, creditValid, mulKey, sharedValid,
    add2, valid2, bNZ, mNZ, addrNZ⟩

#print axioms prepare

open ConfidentialTokenMintNativeSeed (deriveRows balanceTag memoTag prepend_atom)
open ConfidentialTokenMintSeedCompleteness (digest_preimage epoch_preimage seed_preimage unpack)
open ConfidentialTokenMintNativeCredit (creditRows)

private theorem hash_rows {domain bs : List Nat} {tag : Scalar} {digest lo hi exponent : String}
    (bounds : Bounds ctx i) (ready : Ready i ctx d)
    (input : ConfidentialTokenMintInputCompleteness.Bound i d.amountPoint w)
    (seed : ConfidentialTokenMintSeedCompleteness.Bound i d.epochDigest w)
    (domainEq : preimage [.bytes32] [zero, tag] = some domain)
    (hashed : ctx.persistentHash32 (i.seed ++ domain ++ i.recipient ++ d.epochDigest) = .ok bs)
    (valid : ValidDigest bs) (out : w.digest digest = bs)
    (loEq : w.native lo = scalar (low bs)) (hiEq : w.native hi = scalar (high bs))
    (expEq : w.exponent exponent = maskScalar bs) :
    ∀ row ∈ deriveRows tag digest lo hi exponent, Holds ctx hash w row := by
  have recipient : preimage [.bytes32] [w.native "%input_recipient_call_chunk_0",
      w.native "%input_recipient_call_chunk_1"] = some i.recipient := by
    rw [input.high, input.low]
    exact digest_preimage bounds.recipient
  have pre := prepend_atom (seed_preimage input seed bounds.seed) (prepend_atom domainEq
    (prepend_atom recipient (epoch_preimage seed ready.validEpoch)))
  intro row mem
  simp only [deriveRows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · simp only [Holds, out]
    refine ⟨_, pre, ?_, valid⟩
    simpa only [List.append_assoc] using hashed
  · simp only [Holds, out, loEq, hiEq]
    exact ⟨valid, unpack valid⟩
  · have small : low bs < Field.modulus :=
      Nat.lt_trans (ConfidentialTokenMintInputCompleteness.packed valid).1 (by decide)
    simp only [Holds, expEq, Operand.read, loEq, scalar_no_wrap _ small]
    rfl

private def scalarTests (src encoded isZero isNonzero accepted : String) : List Row :=
  [.encode src encoded,
   .scalar (.testEq (.reference encoded) (.immediate zero) isZero),
   .scalar (.testEq (.reference isZero) (.immediate zero) isNonzero),
   .scalar (.testEq (.reference isNonzero) (.immediate one) accepted),
   .scalar (.assert (.reference accepted))]

private theorem scalar_tests_hold {k : Fin Jubjub.scalarOrder}
    {src encoded isZero isNonzero accepted : String}
    (nonzero : k.val ≠ 0) (srcEq : w.exponent src = k)
    (wire : w.native encoded = scalar k.val) (test : w.native isZero = zero)
    (nonzeroEq : w.native isNonzero = one) (acceptedEq : w.native accepted = one) :
    ∀ row ∈ scalarTests src encoded isZero isNonzero accepted, Holds ctx hash w row := by
  have fits : k.val < Field.modulus := Nat.lt_trans k.isLt (by decide)
  have nz : scalar k.val ≠ zero := by
    intro eq
    apply nonzero
    rw [← scalar_no_wrap _ fits, eq]
    rfl
  intro row mem
  simp only [scalarTests, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Holds, Instruction.Holds, Operand.read, wire, srcEq, scalar_no_wrap _ fits, test,
      nonzeroEq, acceptedEq, decide_eq_false nz] <;> decide

private def addressTests : List Row :=
  [.scalar (.testEq (.reference "%input_recipient_call_chunk_0") (.immediate zero) "%v90"),
   .scalar (.testEq (.reference "%input_recipient_call_chunk_1") (.immediate zero) "%v91"),
   .scalar (.select (.reference "%v90") (.reference "%v91") (.immediate zero) "%v92"),
   .scalar (.testEq (.reference "%v92") (.immediate zero) "%v93"),
   .scalar (.testEq (.reference "%v93") (.immediate one) "%v94"),
   .scalar (.assert (.reference "%v94"))]

private theorem address_tests_hold (bounds : Bounds ctx i) (ready : Ready i ctx d)
    (input : ConfidentialTokenMintInputCompleteness.Bound i d.amountPoint w) (b : Bound i d w) :
    ∀ row ∈ addressTests, Holds ctx hash w row := by
  intro row mem
  simp only [addressTests, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Holds, Instruction.Holds, Operand.read, b.h90, b.h91, b.h92, b.h93, b.h94,
      input.high, input.low] <;> try decide
  obtain ⟨lo, hi, _⟩ := ConfidentialTokenMintInputCompleteness.packed bounds.recipient
  have hBound : i.high < Field.modulus := Nat.lt_trans hi (by decide)
  have lBound : i.low < Field.modulus := Nat.lt_trans lo (by decide)
  by_cases highZero : scalar i.high = zero
  · have lowNZ : scalar i.low ≠ zero := by
      intro lowZero
      apply ready.recipientNZ
      rw [← scalar_no_wrap i.high hBound, ← scalar_no_wrap i.low lBound, highZero, lowZero]
      exact ⟨rfl, rfl⟩
    rw [decide_eq_true highZero, decide_eq_false lowNZ]
    decide
  · rw [decide_eq_false highZero]
    exact ⟨Or.inl rfl, (ite_eq_right zero_ne_one).symm⟩

private def pointRows : List Row :=
  [.mulGenerator "%v77" "%v95",
   .pointAdd "%v3" "%v95" "%v96",
   .pointAdd "%v6" "%v10" "%v97",
   .pointMul "%v0" "%v77" "%v98",
   .pointAdd "%v97" "%v98" "%v99"]

private theorem point_rows_hold (bounds : Bounds ctx i) (ready : Ready i ctx d)
    (input : ConfidentialTokenMintInputCompleteness.Bound i d.amountPoint w) (b : Bound i d w) :
    ∀ row ∈ pointRows, Holds ctx hash w row := by
  intro row mem
  simp only [pointRows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Holds, b.h77, b.h95, b.h96, b.h97, b.h98, b.h99, input.first, input.second,
      input.key, input.generator]
  · exact ⟨ready.mask, ready.validMask⟩
  · exact ⟨ready.oracles.first, ready.validMask, ready.first, ready.validFirst⟩
  · exact ⟨ready.oracles.second, ready.oracles.valid, ready.credit, ready.validCredit⟩
  · exact ⟨bounds.key, ready.shared, ready.validShared⟩
  · exact ⟨ready.validCredit, ready.validShared, ready.second, ready.validSecond⟩

private theorem output_rows_hold (ready : Ready i ctx d) (b : Bound i d w) :
    ∀ row ∈ (creditRows.drop 34).take 2, Holds ctx hash w row := by
  change ∀ row ∈ ([.intoCoordinates "%v96" "%v110" "%v111",
      .intoCoordinates "%v99" "%v112" "%v113"] : List Row), Holds ctx hash w row
  intro row mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · simp only [Holds, b.h96, b.h110, b.h111, scalar_no_wrap _ ready.validFirst.1,
      scalar_no_wrap _ ready.validFirst.2.1]
    exact ⟨ready.validFirst, trivial⟩
  · simp only [Holds, b.h99, b.h112, b.h113, scalar_no_wrap _ ready.validSecond.1,
      scalar_no_wrap _ ready.validSecond.2.1]
    exact ⟨ready.validSecond, trivial⟩

/-- Construct the checked hash, guard, point, and coordinate rows at positions
151 through 177 and 185 through 186. The memo equations occupy the gaps. -/
theorem rows_hold (bounds : Bounds ctx i) (ready : Ready i ctx d)
    (input : ConfidentialTokenMintInputCompleteness.Bound i d.amountPoint w)
    (seed : ConfidentialTokenMintSeedCompleteness.Bound i d.epochDigest w)
    (b : Bound i d w) (hash : Hash) :
    (∀ row ∈ creditRows.take 27, Holds ctx hash w row) ∧
    (∀ row ∈ (creditRows.drop 34).take 2, Holds ctx hash w row) := by
  refine ⟨?_, output_rows_hold ready b⟩
  change ∀ row ∈ (deriveRows balanceTag "%v74" "%v75" "%v76" "%v77" ++
      deriveRows memoTag "%v78" "%v79" "%v80" "%v81" ++
      scalarTests "%v77" "%v82" "%v83" "%v84" "%v85" ++
      scalarTests "%v81" "%v86" "%v87" "%v88" "%v89" ++
      addressTests ++ pointRows), Holds ctx hash w row
  intro row mem
  simp only [List.mem_append] at mem
  rcases mem with ((((h | h) | h) | h) | h) | h
  · exact hash_rows bounds ready input seed (tag := balanceTag)
      ConfidentialTokenMintNativeSeed.domain_bytes.1 ready.balance
      ready.validBalance b.h74 b.h75 b.h76 b.h77 row h
  · exact hash_rows bounds ready input seed (tag := memoTag)
      ConfidentialTokenMintNativeSeed.domain_bytes.2 ready.memo
      ready.validMemo b.h78 b.h79 b.h80 b.h81 row h
  · exact scalar_tests_hold ready.balanceNZ b.h77 b.h82 b.h83 b.h84 b.h85 row h
  · exact scalar_tests_hold ready.memoNZ b.h81 b.h86 b.h87 b.h88 b.h89 row h
  · exact address_tests_hold bounds ready input b row h
  · exact point_rows_hold bounds ready input b row h

#print axioms rows_hold

end OpenZeppelinPort.ConfidentialTokenMintCreditCompleteness
