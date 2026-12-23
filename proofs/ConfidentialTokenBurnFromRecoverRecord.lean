import proofs.ConfidentialTokenBurnFromRecover

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.Recover

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness ValidPoint)
open ConfidentialTokenMintCreditCompleteness (maskScalar)
open NativeOpening (wire)
open NativeRecord (coordinate)
open ConfidentialTokenBurnFrom.Relation (Holds)
open RecordInputs (Pair Good point)

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {streams : InputStreams}

/-- The record claimed by a witness: checked key and escrow coordinates, with the
two memo fields taken from their inputs because the circuit only copies them. -/
def record (w : Witness) : RecordInputs.Record where
  ownerKey := (w.native "%v1", w.native "%v2")
  spenderKey := (w.native "%v264", w.native "%v265")
  s1 := (w.native "%v4", w.native "%v5")
  s2 := (w.native "%v7", w.native "%v8")
  o1 := (w.native "%v10", w.native "%v11")
  o2 := (w.native "%v13", w.native "%v14")
  memo := (w.native "%input_oldEscrow_ownerMemoEphemeralX",
    w.native "%input_oldEscrow_ownerMemoEphemeralY")
  masked := w.native "%input_oldEscrow_ownerMemoAmount"

private theorem coords_rows {name : String} {i : Nat} {x y : String} {p : Pair}
    (hx : "%input_" ++ name ++ "_x" = x) (hy : "%input_" ++ name ++ "_y" = y)
    (px : w.native (wire (i+1)) = p.1) (py : w.native (wire (i+2)) = p.2)
    (h : ∀ row ∈ RecordCircuit.coords name i, Holds ctx hash w row) :
    Good ctx p ∧ w.native x = p.1 ∧ w.native y = p.2 ∧ w.point (wire i) = point p := by
  simp only [RecordCircuit.coords, NativeProgram.decodePoint, hx, hy, List.forall_mem_cons] at h
  obtain ⟨⟨_, ok, valid⟩, ⟨_, pt⟩, ex, ey, _⟩ := h
  change w.native x = w.native (wire (i+1)) at ex
  change w.native y = w.native (wire (i+2)) at ey
  change ctx.jubjub.fromCoordinates (w.native x).val (w.native y).val = _ at ok
  change ((w.native (wire (i+1))).val, (w.native (wire (i+2))).val) = _ at pt
  rw [px] at ex
  rw [py] at ey
  rw [px, py] at pt
  rw [ex, ey, ← pt] at ok
  exact ⟨⟨ok, by rw [point, pt]; exact valid⟩, ex, ey, pt.symm⟩

private theorem flag_rows {name out : String} {i : Nat} (at_ : wire i = out)
    (h : ∀ row ∈ RecordCircuit.flagRows name i, Holds ctx hash w row) :
    w.native name = one ∧ w.native out = one := by
  subst out
  simp only [RecordCircuit.flagRows, List.forall_mem_cons] at h
  obtain ⟨_, test, pass, _⟩ := h
  exact tested test pass

private theorem compare_rows {name value out : String} {i j : Nat}
    (hv : wire i = value) (ho : wire j = out)
    (h : ∀ row ∈ coordinate name i j, Holds ctx hash w row) :
    w.native name = w.native value ∧ w.native out = one := by
  subst value out
  simp only [coordinate, List.forall_mem_cons] at h
  obtain ⟨test, pass, _⟩ := h
  exact tested test pass

private theorem select_row {name out : String} {i : Nat} (at_ : wire i = out)
    (on : w.native name = one)
    (h : Holds ctx hash w (RecordCircuit.selectRow name i)) : w.native out = one := by
  subst out
  have eq : w.native (wire i) = if w.native name = one then one else zero := h.2
  rwa [ite_eq_left on] at eq

set_option maxHeartbeats 1000000 in
/-- Every record wire is determined by the two asserted copies of the record. -/
theorem record_rows (layout : RecordCircuit.Layout)
    (sat : FullCircuit.Satisfies ctx hash NativeProgram.expected w streams)
    (d : CallerWitness.Digests) (caller : CallerWitness.Bound d w) :
    RecordInputs.Bound (record w) w ∧ RecordInputs.Ready ctx d (record w) := by
  have rows : ∀ row ∈ RecordCircuit.required, Holds ctx hash w row := by
    rw [← layout.2]
    intro row mem
    exact NativeRecord.selected sat rfl row (List.mem_filter.mp mem).1
  simp only [RecordCircuit.required, RecordCircuit.flags, RecordCircuit.comparisons,
    List.forall_mem_append] at rows
  obtain ⟨⟨⟨⟨⟨⟨⟨ownerKey, s1⟩, s2⟩, o1⟩, o2⟩, key⟩, ⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, selects⟩,
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩⟩ := rows
  obtain ⟨g0, x0, y0, p0⟩ := coords_rows (p := (record w).ownerKey) rfl rfl rfl rfl ownerKey
  obtain ⟨g1, x1, y1, p1⟩ := coords_rows (p := (record w).s1) rfl rfl rfl rfl s1
  obtain ⟨g2, x2, y2, p2⟩ := coords_rows (p := (record w).s2) rfl rfl rfl rfl s2
  obtain ⟨g3, x3, y3, p3⟩ := coords_rows (p := (record w).o1) rfl rfl rfl rfl o1
  obtain ⟨g4, x4, y4, p4⟩ := coords_rows (p := (record w).o2) rfl rfl rfl rfl o2
  obtain ⟨init, t1⟩ := flag_rows (out := "%v277") rfl f1
  obtain ⟨own, t2⟩ := flag_rows (out := "%v278") rfl f2
  obtain ⟨spend, t3⟩ := flag_rows (out := "%v279") rfl f3
  obtain ⟨outer, t4⟩ := flag_rows (out := "%v284") rfl f4
  obtain ⟨inner, t5⟩ := flag_rows (out := "%v285") rfl f5
  simp only [List.forall_mem_cons] at selects
  obtain ⟨n1, n2, n3, n4, _⟩ := selects
  have v1 := select_row (out := "%v295") rfl own n1
  have v2 := select_row (out := "%v296") rfl spend n2
  have v3 := select_row (out := "%v297") rfl outer n3
  have v4 := select_row (out := "%v298") rfl inner n4
  obtain ⟨e0, u0⟩ := compare_rows (value := "%v264") (out := "%v280") rfl rfl c0
  obtain ⟨e1, u1⟩ := compare_rows (value := "%v265") (out := "%v281") rfl rfl c1
  obtain ⟨e2, u2⟩ := compare_rows (value := "%v1") (out := "%v282") rfl rfl c2
  obtain ⟨e3, u3⟩ := compare_rows (value := "%v2") (out := "%v283") rfl rfl c3
  obtain ⟨e4, u4⟩ := compare_rows (value := "%v4") (out := "%v286") rfl rfl c4
  obtain ⟨e5, u5⟩ := compare_rows (value := "%v5") (out := "%v287") rfl rfl c5
  obtain ⟨e6, u6⟩ := compare_rows (value := "%v7") (out := "%v288") rfl rfl c6
  obtain ⟨e7, u7⟩ := compare_rows (value := "%v8") (out := "%v289") rfl rfl c7
  obtain ⟨e8, u8⟩ := compare_rows (value := "%v10") (out := "%v290") rfl rfl c8
  obtain ⟨e9, u9⟩ := compare_rows (value := "%v11") (out := "%v291") rfl rfl c9
  obtain ⟨e10, u10⟩ := compare_rows (value := "%v13") (out := "%v292") rfl rfl c10
  obtain ⟨e11, u11⟩ := compare_rows (value := "%v14") (out := "%v293") rfl rfl c11
  simp only [RecordCircuit.keyRows, List.forall_mem_cons] at key
  obtain ⟨⟨gen, valid⟩, ⟨_, pt⟩, _⟩ := key
  change point (record w).spenderKey = w.point "%v142" at pt
  rw [caller.exponent, ← pt] at gen
  rw [← pt] at valid
  refine ⟨⟨?_, ?_⟩, ⟨g0, g1, g2, g3, g4, gen, valid⟩⟩
  · simp only [RecordInputs.fields, List.forall_mem_cons, List.not_mem_nil, false_implies]
    exact ⟨x0, rfl, y0, rfl, x1, rfl, y1, rfl, x2, rfl, y2, rfl, x3, rfl, y3, rfl,
      x4, rfl, y4, rfl, e0, e1, e2, e3, rfl, rfl, e4, e5, e6, e7, e8, e9, e10, e11, rfl, rfl, rfl,
      init, own, spend, outer, inner, t1, t2, t3, u0, u1, u2, u3, t4, t5,
      u4, u5, u6, u7, u8, u9, u10, u11, v1, v2, v3, v4, fun _ => trivial⟩
  · simp only [RecordInputs.points, List.forall_mem_cons, List.not_mem_nil, false_implies]
    exact ⟨p0, p1, p2, p3, p4, pt.symm, fun _ => trivial⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom.Recover
