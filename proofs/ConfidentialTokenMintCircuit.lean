import proofs.ConfidentialTokenMintSupply

namespace OpenZeppelinPort.ConfidentialTokenMintSupply

open Noctium

def mintCircuitOutputs (next1 next2 memo : Nat × Nat) (memoAmount : Nat) : EvalEnv :=
  [("result.nextC1X", .native next1.1), ("result.nextC1Y", .native next1.2),
   ("result.nextC2X", .native next2.1), ("result.nextC2Y", .native next2.2),
   ("result.memoX", .native memo.1), ("result.memoY", .native memo.2),
   ("result.memoAmount", .native memoAmount)]

/-- The successful source oracle calls for the two pending ciphertext components.
The same scalar masks both components. No group law is assumed here. -/
def MintCredit (ctx : EvalContext) (value : Nat) (pk old1 old2 next1 next2 : Nat × Nat)
    (balanceR : Nat) : Prop :=
  value ≤ uint128Max ∧ balanceR < Jubjub.scalarOrder ∧
  ∃ (base1 base2 mask amount credited shared : Nat × Nat),
    ctx.jubjub.fromCoordinates old1.1 old1.2 = .ok base1 ∧
    ctx.jubjub.fromCoordinates old2.1 old2.2 = .ok base2 ∧
    ctx.jubjub.mulGenerator balanceR = .ok mask ∧
    ctx.jubjub.add base1 mask = .ok next1 ∧
    ctx.jubjub.mulGenerator (value % Jubjub.scalarOrder) = .ok amount ∧
    ctx.jubjub.add base2 amount = .ok credited ∧
    ctx.jubjub.mul pk balanceR = .ok shared ∧
    ctx.jubjub.add credited shared = .ok next2


private theorem bind_ok {α β : Type} {e : Except String α} {f : α → Except String β} {y : β}
    (h : (e >>= f) = .ok y) : ∃ x, e = .ok x ∧ f x = .ok y := by
  cases e with
  | error => contradiction
  | ok x => exact ⟨x, rfl, h⟩

private def evalOutputs (ctx : EvalContext) (env : EvalEnv) (os : List Output) :=
  os.mapM fun o => do
    pure (o.name, Value.pack o.ty (← o.value.eval ctx env))

private theorem outputs_ok {ctx : EvalContext} {env out : EvalEnv} {c : Circuit}
    (h : c.run ctx env = .ok out) : evalOutputs ctx env c.outputs = .ok out := by
  unfold Circuit.run at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  repeat' obtain ⟨_, _, h⟩ := bind_ok h
  exact h

private def single (name : String) (e : Expr .native) : Output :=
  ⟨name, .native, e, ⟨"examples/openzeppelin/ConfidentialToken.lean", 36, 1⟩⟩

private theorem cons_ok {ctx : EvalContext} {env out : EvalEnv} {os : List Output}
    {name : String} {e : Expr .native}
    (h : evalOutputs ctx env (single name e :: os) = .ok out) :
    ∃ (x : Nat) (rest : EvalEnv), e.eval ctx env = .ok x ∧ evalOutputs ctx env os = .ok rest ∧
      out = (name, .native x) :: rest := by
  unfold evalOutputs at h
  rw [List.mapM_cons] at h
  obtain ⟨binding, hb, hr⟩ := bind_ok h
  obtain ⟨x, hx, heq⟩ := bind_ok hb
  obtain ⟨rest, ht, hd⟩ := bind_ok hr
  cases heq
  cases hd
  exact ⟨x, rest, hx, ht, rfl⟩

/-- The generated lets in the first six coordinate outputs have the same
prefix. Compare their complete syntax once, then evaluate the shared prefix. -/
private structure Step where
  name : String
  ty : Ty
  term : Expr ty

private def wrap : List Step → Expr .native → Expr .native
  | [], e => e
  | b :: rest, e => .letE b.name b.term (wrap rest e)

private def extend (ctx : EvalContext) : List Step → EvalEnv → Except String EvalEnv
  | [], env => .ok env
  | b :: rest, env => do
    let v ← b.term.eval ctx env
    extend ctx rest ((b.name, Value.pack b.ty v) :: env)

private theorem evalWrap (ctx : EvalContext) (env : EvalEnv) (bs : List Step) (e : Expr .native) :
    (wrap bs e).eval ctx env = (extend ctx bs env >>= fun next => e.eval ctx next) := by
  induction bs generalizing env with
  | nil => rfl
  | cons b bs ih =>
    rw [wrap, Expr.eval.eq_73, extend, bind_assoc]
    simp only [ih]

private theorem extendCons {ctx : EvalContext} {env final : EvalEnv} {bs : List Step}
    {n : String} {ty : Ty} {term : Expr ty}
    (h : extend ctx (⟨n, ty, term⟩ :: bs) env = .ok final) :
    ∃ v, term.eval ctx env = .ok v ∧
      extend ctx bs ((n, Value.pack ty v) :: env) = .ok final := by
  rw [extend] at h
  exact bind_ok h

private def scalarHash (domain : List Nat) : Expr .jubjubScalar :=
  .jubjubScalarFromNative (.bytesField
    (.persistentHashVector32 [.ref "$helper9", .bytes32Literal domain, .ref "$helper0",
      .ref "$helper15"]) 1)

private def creditSteps : List Step := [
  ⟨"$helper0", .bytes 32, .ref "recipient"⟩,
  ⟨"$helper1", .uint uint128Max, .ref "value"⟩,
  ⟨"$helper2", .jubjubPoint, .ref "recipientPk"⟩,
  ⟨"$helper3", .native, .ref "previousC1X"⟩,
  ⟨"$helper4", .native, .ref "previousC1Y"⟩,
  ⟨"$helper5", .native, .ref "previousC2X"⟩,
  ⟨"$helper6", .native, .ref "previousC2Y"⟩,
  ⟨"$helper7", .uint (2^64-1), .ref "epoch"⟩,
  ⟨"$helper9", .bytes 32, .ref "$helper8"⟩,
  ⟨"$helper10", .jubjubPoint, .ref "$helper2"⟩,
  ⟨"$helper11", .jubjubPoint, .jubjubFromCoordinates (.ref "$helper3") (.ref "$helper4")⟩,
  ⟨"$helper12", .jubjubPoint, .jubjubFromCoordinates (.ref "$helper5") (.ref "$helper6")⟩,
  ⟨"$helper13", .native, .cast .native (.ref "$helper1" : Expr (.uint uint128Max))⟩,
  ⟨"$helper14", .jubjubPoint, .jubjubMulGenerator (.jubjubScalarFromNative (.ref "$helper13"))⟩,
  ⟨"$helper15", .bytes 32, .persistentHashNative
    (.cast .native (.ref "$helper7" : Expr (.uint (2^64-1))))⟩,
  ⟨"$helper16", .jubjubScalar, scalarHash
    ([99,114,101,100,105,116,95,98,97,108,97,110,99,101] ++ List.replicate 18 0)⟩,
  ⟨"$helper17", .jubjubScalar, scalarHash
    ([99,114,101,100,105,116,95,109,101,109,111] ++ List.replicate 21 0)⟩,
  ⟨"$helper18", .jubjubPoint, .jubjubAdd (.ref "$helper11") (.jubjubMulGenerator (.ref "$helper16"))⟩,
  ⟨"$helper19", .jubjubPoint, .jubjubAdd (.jubjubAdd (.ref "$helper12") (.ref "$helper14"))
    (.jubjubMul (.ref "$helper10") (.ref "$helper16"))⟩,
  ⟨"$helper20", .jubjubPoint, .jubjubMulGenerator (.ref "$helper17")⟩,
  ⟨"$helper21", .jubjubPoint, .jubjubMul (.ref "$helper10") (.ref "$helper17")⟩,
  ⟨"$helper22", .bytes 32, .persistentHashNativeVector [
    .jubjubCoordinate (.ref "$helper21") 0, .jubjubCoordinate (.ref "$helper21") 1]⟩,
  ⟨"$helper23", .native, .bytesField (.persistentHashVector32 [.ref "$helper22",
    .bytes32Literal ([79,90,95,67,70,84,95,101,99,100,104,95,109,101,109,111,95,118,49] ++
      List.replicate 13 0)]) 1⟩]

private def reveal (line column : Nat) (e : Expr .native) : Expr .native :=
  .disclose ⟨"examples/openzeppelin/ConfidentialToken.lean", line, column⟩ e

private def projections : List Step := [
  ⟨"$helper25", .native, reveal 68 30 (.jubjubCoordinate (.ref "$helper18") 0)⟩,
  ⟨"$helper26", .native, reveal 69 30 (.jubjubCoordinate (.ref "$helper18") 1)⟩,
  ⟨"$helper27", .native, reveal 70 30 (.jubjubCoordinate (.ref "$helper19") 0)⟩,
  ⟨"$helper28", .native, reveal 71 30 (.jubjubCoordinate (.ref "$helper19") 1)⟩,
  ⟨"$helper29", .native, reveal 72 28 (.jubjubCoordinate (.ref "$helper20") 0)⟩,
  ⟨"$helper30", .native, reveal 73 28 (.jubjubCoordinate (.ref "$helper20") 1)⟩]

private def coords := creditSteps ++ projections
private def memoSteps := creditSteps ++
  [Step.mk "$helper24" .native (.add (.ref "$helper13") (.ref "$helper23"))] ++ projections ++
  [Step.mk "$helper31" .native (reveal 74 33 (.ref "$helper24"))]

private def outputShape : List Output := [
    single "result.nextC1X" (wrap coords (.ref "$helper25")),
    single "result.nextC1Y" (wrap coords (.ref "$helper26")),
    single "result.nextC2X" (wrap coords (.ref "$helper27")),
    single "result.nextC2Y" (wrap coords (.ref "$helper28")),
    single "result.memoX" (wrap coords (.ref "$helper29")),
    single "result.memoY" (wrap coords (.ref "$helper30")),
    single "result.memoAmount" (wrap memoSteps (.ref "$helper31"))]


private theorem ref_ok {ctx : EvalContext} {env : EvalEnv} {n : String} {ty : Ty}
    {x : ty.Denote} (h : (Expr.ref n : Expr ty).eval ctx env = .ok x)
    (scalar : ty = .native ∨ ty = .jubjubScalar ∨ ty = .jubjubPoint ∨ ty = .uint uint128Max := by decide) :
    env.lookup n = some (Value.pack ty x) := by
  rw [Expr.eval.eq_65] at h
  split at h <;> try contradiction
  next raw lookup =>
    split at h <;> try contradiction
    next val obtained =>
      dsimp only at h
      split at h <;> try contradiction
      cases h
      rw [lookup]
      rcases scalar with rfl | rfl | rfl | rfl <;> cases raw <;>
        simp [Value.as, Value.pack] at obtained ⊢ <;> simp_all
      cases obtained
      exact ⟨rfl, rfl⟩

private theorem value_ok {ctx : EvalContext} {env : EvalEnv} {n : String} {x : Nat}
    (h : (Expr.ref n : Expr (.uint uint128Max)).eval ctx env = .ok x) :
    x ≤ uint128Max := by
  have found := ref_ok h
  rw [Expr.eval.eq_65, found] at h
  simp only [Value.pack, Value.as, beq_self_eq_true, ↓reduceIte, canonical_eq] at h
  by_cases bound : x ≤ uint128Max
  · exact bound
  · simp [bound, Bind.bind, Except.bind] at h

private theorem checked_ok {ctx : EvalContext} {p q : Nat × Nat}
    (h : (do
      if p.1 >= ctx.modulus || p.2 >= ctx.modulus then
        throw "noncanonical Jubjub coordinate"
      ctx.jubjub.pointValid p
      pure p : Except String (Nat × Nat)) = .ok q) : p = q := by
  dsimp only at h
  split at h <;> try contradiction
  obtain ⟨_, _, h⟩ := bind_ok h
  exact Except.ok.inj h

private theorem from_ok {ctx : EvalContext} {env : EvalEnv} {nx ny : String}
    {p : Nat × Nat} {x y : Nat}
    (h : (Expr.jubjubFromCoordinates (.ref nx) (.ref ny)).eval ctx env = .ok p)
    (hx : env.lookup nx = some (.native x)) (hy : env.lookup ny = some (.native y)) :
    ctx.jubjub.fromCoordinates x y = .ok p := by
  rw [Expr.eval.eq_31] at h
  obtain ⟨a, ha, h⟩ := bind_ok h
  obtain ⟨b, hb, h⟩ := bind_ok h
  obtain ⟨c, hc, h⟩ := bind_ok h
  have eq := checked_ok (ctx := ctx) (p := c) (q := p) h
  have eqx := Option.some.inj (hx.symm.trans (ref_ok ha))
  have eqy := Option.some.inj (hy.symm.trans (ref_ok hb))
  cases eqx
  cases eqy
  exact eq ▸ hc

private theorem mulGen_ok {ctx : EvalContext} {env : EvalEnv} {e : Expr .jubjubScalar}
    {p : Nat × Nat} (h : (Expr.jubjubMulGenerator e).eval ctx env = .ok p) :
    ∃ s, e.eval ctx env = .ok s ∧ ctx.jubjub.mulGenerator s = .ok p := by
  rw [Expr.eval.eq_26] at h
  obtain ⟨s, hs, h⟩ := bind_ok h
  obtain ⟨q, hq, h⟩ := bind_ok h
  have eq := checked_ok (ctx := ctx) (p := q) (q := p) h
  exact ⟨s, hs, eq ▸ hq⟩

private theorem mul_ok {ctx : EvalContext} {env : EvalEnv} {a : Expr .jubjubPoint}
    {b : Expr .jubjubScalar} {p : Nat × Nat} (h : (a.jubjubMul b).eval ctx env = .ok p) :
    ∃ x y, a.eval ctx env = .ok x ∧ b.eval ctx env = .ok y ∧ ctx.jubjub.mul x y = .ok p := by
  rw [Expr.eval.eq_27] at h
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨y, hy, h⟩ := bind_ok h
  obtain ⟨q, hq, h⟩ := bind_ok h
  have eq := checked_ok (ctx := ctx) (p := q) (q := p) h
  exact ⟨x, y, hx, hy, eq ▸ hq⟩

private theorem add_ok {ctx : EvalContext} {env : EvalEnv} {a b : Expr .jubjubPoint}
    {p : Nat × Nat} (h : (a.jubjubAdd b).eval ctx env = .ok p) :
    ∃ x y, a.eval ctx env = .ok x ∧ b.eval ctx env = .ok y ∧ ctx.jubjub.add x y = .ok p := by
  rw [Expr.eval.eq_28] at h
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨y, hy, h⟩ := bind_ok h
  obtain ⟨q, hq, h⟩ := bind_ok h
  have eq := checked_ok (ctx := ctx) (p := q) (q := p) h
  exact ⟨x, y, hx, hy, eq ▸ hq⟩


private theorem refPoint {ctx : EvalContext} {env : EvalEnv} {n : String} {p q : Nat × Nat}
    (h : (Expr.ref n : Expr .jubjubPoint).eval ctx env = .ok p)
    (lookup : env.lookup n = some (.jubjubPoint q.1 q.2)) : p = q := by
  have eq := Option.some.inj ((ref_ok h).symm.trans lookup)
  simpa [Value.pack, Prod.ext_iff] using eq

private theorem refNative {ctx : EvalContext} {env : EvalEnv} {n : String} {x y : Nat}
    (h : (Expr.ref n : Expr .native).eval ctx env = .ok x)
    (lookup : env.lookup n = some (.native y)) : x = y := by
  exact Value.native.inj (Option.some.inj ((ref_ok h).symm.trans lookup))

private theorem refScalar {ctx : EvalContext} {env : EvalEnv} {n : String} {x y : Nat}
    (h : (Expr.ref n : Expr .jubjubScalar).eval ctx env = .ok x)
    (lookup : env.lookup n = some (.jubjubScalar y)) : x = y := by
  exact Value.jubjubScalar.inj (Option.some.inj ((ref_ok h).symm.trans lookup))

private theorem valueCast {ctx : EvalContext} {env : EvalEnv} {n : String} {x y : Nat}
    (h : (Expr.cast .native (.ref n : Expr (.uint uint128Max))).eval ctx env = .ok x)
    (lookup : env.lookup n = some (.uint uint128Max y)) : x = y := by
  rw [Expr.eval.eq_72] at h
  simp only [Ty.isBytes, Ty.isJubjub, Ty.isForeign, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨a, ha, h⟩ := bind_ok h
  have eq := (Value.uint.inj (Option.some.inj ((ref_ok ha).symm.trans lookup))).2
  change (if a < ctx.modulus then Except.ok a else .error "noncanonical scalar conversion") =
    (.ok x : Except String Nat) at h
  split at h <;> try contradiction
  exact (Except.ok.inj h).symm.trans eq

private theorem scalar_ok {ctx : EvalContext} {env : EvalEnv} {e : Expr .native} {s : Nat}
    (h : e.jubjubScalarFromNative.eval ctx env = .ok s) :
    ∃ x, e.eval ctx env = .ok x ∧ s = x % Jubjub.scalarOrder := by
  rw [Expr.eval.eq_24] at h
  obtain ⟨x, hx, h⟩ := bind_ok h
  exact ⟨x, hx, (Except.ok.inj h).symm⟩

private theorem coord_ok {ctx : EvalContext} {env : EvalEnv} {n : String} {i line col x : Nat}
    {p : Nat × Nat}
    (h : (reveal line col (.jubjubCoordinate (.ref n) i)).eval ctx env = .ok x)
    (lookup : env.lookup n = some (.jubjubPoint p.1 p.2)) :
    x = if i = 0 then p.1 else p.2 := by
  rw [reveal, disclose_evaluation, Expr.eval.eq_30] at h
  obtain ⟨q, hq, h⟩ := bind_ok h
  have eq := refPoint (q := p) hq lookup
  subst q
  rcases i with _ | _ | i <;> cases h <;> rfl


private def SourceCredit (ctx : EvalContext) (env : EvalEnv) (next1 next2 : Nat × Nat) : Prop :=
  ∃ (value : Nat) (pk old1 old2 : Nat × Nat) (balanceR : Nat),
    env.lookup "value" = some (.uint uint128Max value) ∧
    env.lookup "recipientPk" = some (.jubjubPoint pk.1 pk.2) ∧
    env.lookup "previousC1X" = some (.native old1.1) ∧
    env.lookup "previousC1Y" = some (.native old1.2) ∧
    env.lookup "previousC2X" = some (.native old2.1) ∧
    env.lookup "previousC2Y" = some (.native old2.2) ∧
    MintCredit ctx value pk old1 old2 next1 next2 balanceR

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem coords_ok {ctx : EvalContext} {env result : EvalEnv}
    (h : extend ctx coords env = .ok result) :
    ∃ (next1 next2 memo : Nat × Nat),
      SourceCredit ctx env next1 next2 ∧
      result.lookup "$helper25" = some (.native next1.1) ∧
      result.lookup "$helper26" = some (.native next1.2) ∧
      result.lookup "$helper27" = some (.native next2.1) ∧
      result.lookup "$helper28" = some (.native next2.2) ∧
      result.lookup "$helper29" = some (.native memo.1) ∧
      result.lookup "$helper30" = some (.native memo.2) := by
  simp only [coords, creditSteps, projections, List.cons_append, List.nil_append] at h
  obtain ⟨recipient, _, h⟩ := extendCons h
  obtain ⟨value, valRead, h⟩ := extendCons h
  obtain ⟨pk, pkRead, h⟩ := extendCons h
  obtain ⟨x1, x1Read, h⟩ := extendCons h
  obtain ⟨y1, y1Read, h⟩ := extendCons h
  obtain ⟨x2, x2Read, h⟩ := extendCons h
  obtain ⟨y2, y2Read, h⟩ := extendCons h
  obtain ⟨epoch, _, h⟩ := extendCons h
  obtain ⟨seed, _, h⟩ := extendCons h
  obtain ⟨key, keyRead, h⟩ := extendCons h
  obtain ⟨base1, base1Run, h⟩ := extendCons h
  obtain ⟨base2, base2Run, h⟩ := extendCons h
  obtain ⟨field, fieldRun, h⟩ := extendCons h
  obtain ⟨amount, amountRun, h⟩ := extendCons h
  obtain ⟨count, _, h⟩ := extendCons h
  obtain ⟨r, randomRun, h⟩ := extendCons h
  obtain ⟨memoR, _, h⟩ := extendCons h
  obtain ⟨next1, next1Run, h⟩ := extendCons h
  obtain ⟨next2, next2Run, h⟩ := extendCons h
  obtain ⟨memo, _, h⟩ := extendCons h
  obtain ⟨ephemeral, _, h⟩ := extendCons h
  obtain ⟨digest, _, h⟩ := extendCons h
  obtain ⟨pad, _, h⟩ := extendCons h
  obtain ⟨a, ha, h⟩ := extendCons h
  obtain ⟨b, hb, h⟩ := extendCons h
  obtain ⟨c, hc, h⟩ := extendCons h
  obtain ⟨d, hd, h⟩ := extendCons h
  obtain ⟨e, he, h⟩ := extendCons h
  obtain ⟨f, hf, h⟩ := extendCons h
  rw [extend] at h
  cases h
  refine ⟨next1, next2, memo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨value, pk, (x1, y1), (x2, y2), r, ref_ok valRead, ref_ok pkRead,
      ref_ok x1Read, ref_ok y1Read, ref_ok x2Read, ref_ok y2Read, ?_⟩
    have keyEq := refPoint (q := pk) keyRead rfl
    have fieldEq := valueCast (y := value) fieldRun rfl
    obtain ⟨raw, _, rEq⟩ := scalar_ok randomRun
    obtain ⟨s, hs, genAmount⟩ := mulGen_ok amountRun
    obtain ⟨v, hv, sEq⟩ := scalar_ok hs
    have vEq := refNative (y := field) hv rfl
    obtain ⟨left, mask, leftRead, maskRun, add1⟩ := add_ok next1Run
    obtain ⟨s1, hs1, genMask⟩ := mulGen_ok maskRun
    obtain ⟨credited, shared, creditedRun, sharedRun, add2⟩ := add_ok next2Run
    obtain ⟨right, incrementPoint, rightRead, incRead, credit⟩ := add_ok creditedRun
    obtain ⟨k, s2, hk, hs2, mulKey⟩ := mul_ok sharedRun
    refine ⟨value_ok valRead, rEq.symm ▸ Nat.mod_lt raw (by decide),
      base1, base2, mask, amount, credited, shared,
      from_ok base1Run rfl rfl, from_ok base2Run rfl rfl, ?_, ?_, ?_, ?_, ?_, add2⟩
    · rw [refScalar (y := r) hs1 rfl] at genMask
      exact genMask
    · rw [refPoint (q := base1) leftRead rfl] at add1
      exact add1
    · rw [sEq, vEq, fieldEq] at genAmount
      exact genAmount
    · rw [refPoint (q := base2) rightRead rfl, refPoint (q := amount) incRead rfl] at credit
      exact credit
    · rw [refPoint (q := key) hk rfl, keyEq, refScalar (y := r) hs2 rfl] at mulKey
      exact mulKey
  · exact congrArg (fun x => some (.native x : Value)) (coord_ok (p := next1) ha rfl)
  · exact congrArg (fun x => some (.native x : Value)) (coord_ok (p := next1) hb rfl)
  · exact congrArg (fun x => some (.native x : Value)) (coord_ok (p := next2) hc rfl)
  · exact congrArg (fun x => some (.native x : Value)) (coord_ok (p := next2) hd rfl)
  · exact congrArg (fun x => some (.native x : Value)) (coord_ok (p := memo) he rfl)
  · exact congrArg (fun x => some (.native x : Value)) (coord_ok (p := memo) hf rfl)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem actual_outputs : mintEntry.circuit.outputs = outputShape := by
  with_unfolding_all rfl

private theorem observed {ctx : EvalContext} {env result : EvalEnv} {n : String} {x y : Nat}
    (extended : extend ctx coords env = .ok result)
    (h : (wrap coords (.ref n)).eval ctx env = .ok x)
    (lookup : result.lookup n = some (.native y)) : x = y := by
  rw [evalWrap, extended] at h
  exact refNative (env := result) (ctx := ctx) (n := n) h lookup

set_option maxHeartbeats 1000000 in
/-- Every successful run of the production mint circuit supplies precisely
these seven public fields. Its two pending points use the same masking
scalar and the generator multiple of the UInt128 from the input environment.
This statement concerns the source oracles, without cryptographic assumptions. -/
theorem mint_circuit_success (ctx : EvalContext) (env outputs : EvalEnv)
    (success : mintEntry.circuit.run ctx env = .ok outputs) :
    ∃ (value : Nat) (pk old1 old2 next1 next2 memo : Nat × Nat) (memoAmount balanceR : Nat),
      env.lookup "value" = some (.uint uint128Max value) ∧
      env.lookup "recipientPk" = some (.jubjubPoint pk.1 pk.2) ∧
      env.lookup "previousC1X" = some (.native old1.1) ∧
      env.lookup "previousC1Y" = some (.native old1.2) ∧
      env.lookup "previousC2X" = some (.native old2.1) ∧
      env.lookup "previousC2Y" = some (.native old2.2) ∧
      outputs = mintCircuitOutputs next1 next2 memo memoAmount ∧
      MintCredit ctx value pk old1 old2 next1 next2 balanceR := by
  have h := outputs_ok success
  rw [actual_outputs, outputShape] at h
  obtain ⟨a, _, ha, tail0, rfl⟩ := cons_ok h
  obtain ⟨b, _, hb, tail1, rfl⟩ := cons_ok tail0
  obtain ⟨c, _, hc, tail2, rfl⟩ := cons_ok tail1
  obtain ⟨d, _, hd, tail3, rfl⟩ := cons_ok tail2
  obtain ⟨e, _, he, tail4, rfl⟩ := cons_ok tail3
  obtain ⟨f, _, hf, tail5, rfl⟩ := cons_ok tail4
  obtain ⟨memoAmount, tail, _, hnil, rfl⟩ := cons_ok tail5
  change (.ok [] : Except String EvalEnv) = .ok tail at hnil
  cases hnil
  have first := ha
  rw [evalWrap] at first
  obtain ⟨result, extended, _⟩ := bind_ok first
  obtain ⟨next1, next2, memo, source, h1, h2, h3, h4, h5, h6⟩ := coords_ok extended
  obtain ⟨value, pk, old1, old2, balanceR, hv, hk, x1, y1, x2, y2, credit⟩ := source
  exact ⟨value, pk, old1, old2, next1, next2, memo, memoAmount, balanceR,
    hv, hk, x1, y1, x2, y2, by
      rw [observed extended ha h1, observed extended hb h2, observed extended hc h3,
          observed extended hd h4, observed extended he h5, observed extended hf h6]
      rfl, credit⟩

#print axioms mint_circuit_success

end OpenZeppelinPort.ConfidentialTokenMintSupply
