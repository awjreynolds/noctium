import proofs.TwoPersonBlind
import tests.TwoPerson.EarlierRules

namespace TwoPersonWrongPairs

open EitherKeyRules (Same context)
open Noctium (Contract Entrypoint EvalEnv)
open Noctium.EffectCall
open Noctium.Verification.NativeRelation (Hash bit)
open TwoPersonBlind TwoPersonEarlierRules TwoPersonRules

def publicReads (call : Entrypoint) (args : EvalEnv) : Option Nat :=
  match call.circuit.run (context id) args with
  | .error _ => none
  | .ok made => match observe (context id) (conditional call) (made ++ args) (entering first) with
    | .error _ => none
    | .ok (_, _, log) =>
      some (argumentTape .public call.circuit.inputs args ++ log.flatMap Seen.tape).length

theorem reads_of_outcome {contract : Contract} {call : Entrypoint} {out : Outcome} {count : Nat}
    (success : SourceSuccess names call)
    (counted : publicReads call (arguments names x) = some count ∧
      publicReads call (arguments names y) = some count)
    (called : Called contract.state call (context id) first out) :
    out.streams.publicValues.length = count := by
  obtain ⟨args, made, final, results, next, log, ran, circuit, seen, _, streams, _⟩ := called
  have read_ : publicReads call args = some out.streams.publicValues.length := by
    simp only [publicReads, circuit, seen, streams]
  obtain ⟨code, _, _, rfl, ⟨who, fits, _⟩, _⟩ :=
    success id (context id) (start x y) first _ _ _ first_stores distinct ran
  cases who with
  | a =>
    obtain rfl : code = x := fits.1
    exact Option.some.inj (read_.symm.trans counted.1)
  | b =>
    obtain rfl : code = y := fits.1
    exact Option.some.inj (read_.symm.trans counted.2)

theorem another_contract : ¬ Same TwoCodeMoreReads CircuitBytes.circuit := by
  intro same_
  let hash : Hash := fun _ => bit false
  have start_ := TwoPersonCells.encoded (names := names) (contract := TwoCodeRelease)
    (by rfl) first_stores
  obtain ⟨⟨_, _⟩, ran⟩ := (accepts id (context id) (start x y) first (arguments names x)
    first_stores distinct).mpr ⟨x, .a, rfl, rfl, rfl⟩
  obtain ⟨out, called, _, _, native⟩ :=
    run_accepted checked rfl (CellTrace.context_law id) hash start_ ran
  have other := (same_ moreReads List.mem_cons_self id hash first _ out start_).mp native
  have own := reads_of_outcome (contract := TwoCodeRelease) (count := 6) success
    (by decide +kernel) ⟨_, called⟩
  have more := reads_of_outcome (contract := TwoCodeMoreReads) (count := 7) more_reads_success
    (by decide +kernel) other
  rw [own] at more
  cases more

theorem earlier_rules_accept_both : EarlierRules TwoCodeNoSender CircuitBytes.circuit ∧
    EarlierRules TwoCodeMoreReads CircuitBytes.circuit :=
  ⟨⟨⟨names, no_sender_source⟩, circuitRules, historyRule⟩,
    ⟨names, new_rules_suffice more_reads_source⟩, circuitRules, historyRule⟩

theorem rules_refuse_both : ¬ Rules TwoCodeNoSender CircuitBytes.circuit ∧
    ¬ Rules TwoCodeMoreReads CircuitBytes.circuit :=
  ⟨fun rules => let ⟨_, source⟩ := rules.source; a_refused_sender source,
    fun rules => another_contract rules.same⟩

run_cmd CellTrace.checkAxioms [``another_contract, ``earlier_rules_accept_both,
  ``rules_refuse_both]

end TwoPersonWrongPairs
