import proofs.ConfidentialTokenBurnCoverage
import proofs.ConfidentialTokenBurnReadWitness
import proofs.ConfidentialTokenBurnCurveWitness

namespace OpenZeppelinPort.ConfidentialTokenBurn.RecordWitness

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness)
open CurveWitness (Curve key Exponent)
open PrivateTape (Inputs)
open Reads (Values)

def install (i : Inputs) (v : Values) (r : Exponent) (c : Curve) (base : Witness) :=
  ReadWitness.install v (CurveWitness.install i v c (GuardWitness.install (key v) r base))

structure Bound (i : Inputs) (v : Values) (r : Exponent) (c : Curve) (w : Witness) : Prop where
  reads : ReadWitness.Bound v w
  curve : CurveWitness.Bound i v c w
  guards : GuardWitness.Bound (key v) r w

variable {i : Inputs} {v : Values} {k r : Exponent} {c : Curve} {w : Witness}

set_option maxHeartbeats 1500000 in
theorem installed (i : Inputs) (v : Values) (r : Exponent) (c : Curve) (base : Witness) :
    Bound i v r c (install i v r c base) := by
  refine ⟨ReadWitness.installed v _, ⟨?_, (CurveWitness.installed i v c
    (GuardWitness.install (key v) r base)).points, rfl, rfl, rfl⟩, ⟨?_, rfl, rfl⟩⟩
  · intro n x h
    simp only [CurveWitness.values, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> rfl
  · intro n x h
    simp only [GuardWitness.values, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> rfl

theorem linked {s : DebitWitness.Amount} (b : Bound i v r c w) (a : DebitWitness.Bound i s w)
    (sk : w.exponent "%v135" = k) (random : w.exponent "%v204" = r) :
    CurveWitness.Linked i v k r w := by
  have t := (ReadWitness.records b.reads).1
  cases v
  simp only [ReadCircuit.supplied, Reads.Values.mk.injEq] at t
  obtain ⟨x,y,p,q,u,j⟩ := t
  refine ⟨p,q,u,j,x,y,b.guards.generated,sk,random,a.amountAt,a.balanceAt,?_⟩
  change (w.native NativeOpening.remainder).val = _
  rw [a.balanceResult, scalar_no_wrap _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.lt_trans i.balance.isLt (by decide)))]
  rfl

open ConfidentialTokenBurnFrom.FullCircuit (pick)
open Coverage (Valid)

def indices := ReadWitness.indices ++ CurveWitness.indices ++ GuardWitness.indices ++
  Coverage.finalIndices

abbrev Layout :=
  pick NativeProgram.expected ReadWitness.indices = ReadWitness.rows ∧
  pick NativeProgram.expected CurveWitness.indices = CurveWitness.rows ∧
  pick NativeProgram.expected GuardWitness.indices = GuardWitness.rows ∧
  (pick NativeProgram.expected Coverage.finalIndices).all Coverage.passive = Bool.true

theorem constraints {s : DebitWitness.Amount} {ctx : EvalContext} (layout : Layout)
    (b : Bound i v r c w) (a : DebitWitness.Bound i s w)
    (sk : w.exponent "%v135" = k) (random : w.exponent "%v204" = r)
    (curve : CurveWitness.Ready ctx i v k r c) (guards : GuardWitness.Ready ctx k r (key v))
    (hi : (w.native "%input__noctium_bytes32_accountId_high").val < 2^8)
    (lo : (w.native "%input__noctium_bytes32_accountId_low31").val < 2^248)
    (hash : Hash) : Valid ctx hash w indices := by
  obtain ⟨reads, steps, checks, rest⟩ := layout
  rw [indices, Coverage.append, Coverage.append, Coverage.append]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Coverage.final_rows rest⟩
  · unfold Valid
    rw [reads]
    exact ReadWitness.constraints b.reads hi lo ctx hash
  · unfold Valid
    rw [steps]
    exact CurveWitness.constraints curve b.curve (linked b a sk random) hash
  · unfold Valid
    rw [checks]
    exact GuardWitness.constraints guards b.guards sk random hash

#eval show IO Unit from do
  unless decide Layout && indices.eraseDups.length == 120 do
    throw <| IO.userError "unexpected direct burn record layout"

end OpenZeppelinPort.ConfidentialTokenBurn.RecordWitness
