import proofs.ConfidentialTokenApproveCiphertexts

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace

private def projected (name slot : String) : Output :=
  ⟨name, .native, wrapTrace approvalSteps (.ref slot),
    ⟨"examples/openzeppelin/ConfidentialToken.lean", 241, 1⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem output_shape : approveEntry.circuit.outputs =
    projected "result.ownerKeyX" "$helper44" ::
    projected "result.ownerKeyY" "$helper45" ::
    projected "result.nextBalanceC1X" "$helper46" ::
    projected "result.nextBalanceC1Y" "$helper47" ::
    projected "result.nextBalanceC2X" "$helper48" ::
    projected "result.nextBalanceC2Y" "$helper49" ::
    projected "result.spenderCtC1X" "$helper50" ::
    projected "result.spenderCtC1Y" "$helper51" ::
    projected "result.spenderCtC2X" "$helper52" ::
    projected "result.spenderCtC2Y" "$helper53" ::
    projected "result.ownerCtC1X" "$helper54" ::
    projected "result.ownerCtC1Y" "$helper55" ::
    projected "result.ownerCtC2X" "$helper56" ::
    projected "result.ownerCtC2Y" "$helper57" ::
    approveEntry.circuit.outputs.drop 14 := by
  rw [approve_source]
  unfold projected approvalSteps approveEscrow
  with_unfolding_all rfl

theorem approval_trace {ctx : EvalContext} {env values : EvalEnv}
    (circuit : approveEntry.circuit.run ctx env = .ok values) :
    ∃ finalEnv, extend ctx approvalSteps env = .ok finalEnv := by
  have evaluated := outputs_ok circuit
  rw [output_shape] at evaluated
  obtain ⟨a, _, head, _⟩ := head_ok evaluated
  change (wrapTrace approvalSteps (.ref "$helper44" : Expr .native)).eval ctx env = .ok a at head
  rw [eval_wrap] at head
  obtain ⟨result, full, _⟩ := bind_ok head
  exact ⟨_, full⟩

private theorem projected_coordinate {ctx : EvalContext} {env result : EvalEnv}
    {name slot point : String} {x : Nat} {p : Nat × Nat}
    (i line col index : Nat) (full : extend ctx approvalSteps env = .ok result)
    (observed : (projected name slot).value.eval ctx env = .ok x)
    (stored : result.lookup point = some (.jubjubPoint p.1 p.2))
    (shape : segment i [⟨slot, .native, reveal line col (.jubjubCoordinate (.ref point) index)⟩])
    (old : untouched i point) (fresh : untouched (i + 1) slot) :
    x = if index = 0 then p.1 else p.2 := by
  change (wrapTrace approvalSteps (.ref slot : Expr .native)).eval ctx env = .ok x at observed
  rw [eval_wrap, full] at observed
  obtain ⟨_, _, work, before, after⟩ := interval i _ shape full
  obtain ⟨v, coordinate, finish⟩ := extendCons work
  rw [extend] at finish
  cases finish
  have found : result.lookup slot = some (.native v) :=
    (after slot fresh).trans List.lookup_cons_self
  exact (refNative observed found).trans (coord_ok coordinate ((before point old).trans stored))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- The ten exported key and escrow coordinates all use the same execution
of the approval output bindings. -/
theorem approval_coordinates {ctx : EvalContext} {env values finalEnv : EvalEnv}
    (pk s1 s2 o1 o2 : Nat × Nat)
    (circuit : approveEntry.circuit.run ctx env = .ok values)
    (trace : extend ctx approvalSteps env = .ok finalEnv)
    (pkAt : finalEnv.lookup "$helper15" = some (.jubjubPoint pk.1 pk.2))
    (s1At : finalEnv.lookup "$helper35" = some (.jubjubPoint s1.1 s1.2))
    (s2At : finalEnv.lookup "$helper36" = some (.jubjubPoint s2.1 s2.2))
    (o1At : finalEnv.lookup "$helper37" = some (.jubjubPoint o1.1 o1.2))
    (o2At : finalEnv.lookup "$helper38" = some (.jubjubPoint o2.1 o2.2)) :
    values.lookup "result.ownerKeyX" = some (.native pk.1) ∧
    values.lookup "result.ownerKeyY" = some (.native pk.2) ∧
    values.lookup "result.spenderCtC1X" = some (.native s1.1) ∧
    values.lookup "result.spenderCtC1Y" = some (.native s1.2) ∧
    values.lookup "result.spenderCtC2X" = some (.native s2.1) ∧
    values.lookup "result.spenderCtC2Y" = some (.native s2.2) ∧
    values.lookup "result.ownerCtC1X" = some (.native o1.1) ∧
    values.lookup "result.ownerCtC1Y" = some (.native o1.2) ∧
    values.lookup "result.ownerCtC2X" = some (.native o2.1) ∧
    values.lookup "result.ownerCtC2Y" = some (.native o2.2) := by
  have evaluated := outputs_ok circuit
  rw [output_shape] at evaluated
  obtain ⟨v0, _, h0, rest0, rfl⟩ := head_ok evaluated
  obtain ⟨v1, _, h1, rest1, rfl⟩ := head_ok rest0
  obtain ⟨_, _, _, rest2, rfl⟩ := head_ok rest1
  obtain ⟨_, _, _, rest3, rfl⟩ := head_ok rest2
  obtain ⟨_, _, _, rest4, rfl⟩ := head_ok rest3
  obtain ⟨_, _, _, rest5, rfl⟩ := head_ok rest4
  obtain ⟨v6, _, h6, rest6, rfl⟩ := head_ok rest5
  obtain ⟨v7, _, h7, rest7, rfl⟩ := head_ok rest6
  obtain ⟨v8, _, h8, rest8, rfl⟩ := head_ok rest7
  obtain ⟨v9, _, h9, rest9, rfl⟩ := head_ok rest8
  obtain ⟨v10, _, h10, rest10, rfl⟩ := head_ok rest9
  obtain ⟨v11, _, h11, rest11, rfl⟩ := head_ok rest10
  obtain ⟨v12, _, h12, rest12, rfl⟩ := head_ok rest11
  obtain ⟨v13, _, h13, _, rfl⟩ := head_ok rest12
  have eq0 : v0 = pk.1 :=
    projected_coordinate 35 302 32 0 trace h0 pkAt
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
  have eq1 : v1 = pk.2 :=
    projected_coordinate 36 303 32 1 trace h1 pkAt
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
  have eq6 : v6 = s1.1 :=
    projected_coordinate 41 308 35 0 trace h6 s1At
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
  have eq7 : v7 = s1.2 :=
    projected_coordinate 42 309 35 1 trace h7 s1At
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
  have eq8 : v8 = s2.1 :=
    projected_coordinate 43 310 35 0 trace h8 s2At
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
  have eq9 : v9 = s2.2 :=
    projected_coordinate 44 311 35 1 trace h9 s2At
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
  have eq10 : v10 = o1.1 :=
    projected_coordinate 45 312 33 0 trace h10 o1At
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
  have eq11 : v11 = o1.2 :=
    projected_coordinate 46 313 33 1 trace h11 o1At
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
  have eq12 : v12 = o2.1 :=
    projected_coordinate 47 314 33 0 trace h12 o2At
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
  have eq13 : v13 = o2.2 :=
    projected_coordinate 48 315 33 1 trace h13 o2At
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
  subst v0 v1 v6 v7 v8 v9 v10 v11 v12 v13
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem approval_balance_coordinates {ctx : EvalContext} {env values finalEnv : EvalEnv}
    (p q : Nat × Nat)
    (circuit : approveEntry.circuit.run ctx env = .ok values)
    (trace : extend ctx approvalSteps env = .ok finalEnv)
    (pAt : finalEnv.lookup "$helper31" = some (.jubjubPoint p.1 p.2))
    (qAt : finalEnv.lookup "$helper32" = some (.jubjubPoint q.1 q.2)) :
    values.lookup "result.nextBalanceC1X" = some (.native p.1) ∧
    values.lookup "result.nextBalanceC1Y" = some (.native p.2) ∧
    values.lookup "result.nextBalanceC2X" = some (.native q.1) ∧
    values.lookup "result.nextBalanceC2Y" = some (.native q.2) := by
  have evaluated := outputs_ok circuit
  rw [output_shape] at evaluated
  obtain ⟨_, _, _, rest0, rfl⟩ := head_ok evaluated
  obtain ⟨_, _, _, rest1, rfl⟩ := head_ok rest0
  obtain ⟨x, _, hx, rest2, rfl⟩ := head_ok rest1
  obtain ⟨y, _, hy, rest3, rfl⟩ := head_ok rest2
  obtain ⟨z, _, hz, rest4, rfl⟩ := head_ok rest3
  obtain ⟨w, _, hw, _, rfl⟩ := head_ok rest4
  have xEq : x = p.1 := projected_coordinate 37 304 37 0 trace hx pAt
    (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
  have yEq : y = p.2 := projected_coordinate 38 305 37 1 trace hy pAt
    (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
  have zEq : z = q.1 := projected_coordinate 39 306 37 0 trace hz qAt
    (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
  have wEq : w = q.2 := projected_coordinate 40 307 37 1 trace hw qAt
    (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
  subst x y z w
  exact ⟨rfl, rfl, rfl, rfl⟩

end OpenZeppelinPort.ConfidentialTokenApprove
