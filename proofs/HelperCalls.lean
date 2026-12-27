import Noctium.Verification.HelperShipped
import proofs.EffectCallDecides

/-! Join the helper check to the whole-call check. An entrypoint that passes both has a circuit
which accepts exactly the finished runs of its source helper. A helper branch lowers to effect
conditions built with `boolAnd`, and the whole-call check reads the typed Boolean rows of those
conditions, so this statement covers branches. -/
namespace Noctium.HelperCalls

open Verification NativeRelation EffectCall
open HelperCertificate (inspect named shape)
open HelperShipped (finished_iff)
open OpenZeppelinPort.ConfidentialTokenNative (Coordinates)

variable {program : Helpers.Program} {entryName : String} {built : Entrypoint}
  {depth budget left : Nat} {decls : List StateDecl} {circuit : ArtifactBytes.Bytes}
  {ctx : EvalContext} {env : EvalEnv} {state : LedgerState} {xs ys events : List Node}
  {returned : List Scalar}

/-- A helper entrypoint declares no circuit outputs, so its circuit returns none. -/
private theorem no_outputs (lowered : inspect program entryName built depth budget = .ok left)
    {made : EvalEnv} (ran : built.circuit.run ctx env = .ok made) : made = [] := by
  unfold inspect at lowered
  split at lowered
  · cases lowered
  split at lowered
  · cases lowered
  obtain ⟨_, lowered⟩ := HelperCertificate.ensure_bind lowered
  obtain ⟨_, lowered⟩ := HelperCertificate.ensure_bind lowered
  have outputs := List.isEmpty_iff.mp (HelperCertificate.ensure_bind lowered).1
  have made_ := (circuit_iff.mp ran).2.2.2.2.2
  rw [outputs, List.mapM_nil] at made_
  cases made_
  rfl

/-- For one list of arguments, the emitted circuit accepts exactly the finished runs of the
source helper, with the same state, event log and returned values. When the helper fails, the
circuit accepts nothing. -/
theorem bytes_follow_helper
    (lowered : inspect program entryName built depth budget = .ok left)
    (checked : check decls built circuit = _root_.Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState decls state = some xs)
    (offered : offers built.circuit.inputs env = _root_.Bool.true) :
    (∃ streams, Passes built env streams ∧
        Accepted circuit ctx hash xs state.events ⟨streams, ys, events, returned⟩) ↔
      ∃ value next,
        HelperSource.run program entryName ctx.poseidon2 env state = .ok (value, next) ∧
        encodeState decls next = some ys ∧ events = next.events.map eventNode ∧
        returned = (named (shape built.returns) value.leaves).flatMap
          fun r => valueFields r.2 := by
  obtain ⟨_, _, _, _, _, observed, _⟩ := check_parts checked
  refine Iff.trans ?_ (finished_iff lowered ctx modulus env state fun result next =>
    encodeState decls next = some ys ∧ events = next.events.map eventNode ∧
      returned = result.flatMap fun r => valueFields r.2)
  constructor
  · rintro ⟨streams, accepted⟩
    obtain ⟨made, _, results, next, _, ran, circuit_, _, _, _, state_, events_, fields⟩ :=
      (outcome_iff observed).mp ((decides checked modulus law hash encoded offered
        (out := ⟨streams, ys, events, returned⟩)).mp accepted)
    cases no_outputs lowered circuit_
    exact ⟨results, next, ran, state_, events_, fields⟩
  · rintro ⟨result, next, ran, state_, events_, fields⟩
    obtain ⟨made, last, log, results, circuit_, seen, evaluated, rfl⟩ := (run_iff observed).mp ran
    cases no_outputs lowered circuit_
    exact ⟨_, (decides checked modulus law hash encoded offered
      (out := ⟨_, ys, events, returned⟩)).mpr ((outcome_iff observed).mpr
        ⟨[], last, results, next, log, ran, circuit_, seen, evaluated, rfl, state_, events_,
          fields⟩)⟩

end Noctium.HelperCalls
