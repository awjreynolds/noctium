import proofs.CellTrace
import proofs.EffectCallDecides
import proofs.EitherKeyRules

namespace CellTrace

open Noctium (Entrypoint EvalContext EvalEnv LedgerState StateDecl)
open Noctium.Verification
open Noctium.Verification.NativeRelation (Hash)
open Noctium.EffectCall
open EitherKeyRules (Run View viewOf)
open OpenZeppelinPort.ConfidentialTokenNative (Coordinates consumed inputNames)
open Noctium.Zkir (Constraint)
open Noctium.Zkir.Constraint (Holds)
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness)

def Runs (bytes : ArtifactBytes.Bytes) (ctx : EvalContext) (hash : Hash) (xs : List Node)
    (run : Run) : Prop :=
  ∃ rows w, unsharedRows bytes = .ok rows ∧ (∀ row ∈ rows, Holds ctx hash w row) ∧
    run.secrets = consumed w.native (inputNames .private rows) ∧
    execute (published w rows) (holds xs) = some run.final ∧
    run.returned = (returnRow rows).map (·.read w.native) ∧ run.view = viewOf rows w

def Layout (bytes : ArtifactBytes.Bytes) (xs : List Node) (view : List Node → View) : Prop :=
  ∀ {rows : List Constraint} {w : Witness} {m : Machine}, unsharedRows bytes = .ok rows →
    execute (published w rows) (holds xs) = some m →
    ∃ ys, m = holds ys ∧ viewOf rows w = view ys

theorem exact_call {decls : List StateDecl} {call : Entrypoint} {bytes : ArtifactBytes.Bytes}
    {ctx : EvalContext} {hash : Hash} {state : LedgerState} {xs : List Node}
    {view : List Node → View} {run : Run}
    (checked : check decls call bytes = true) (plain : call.circuit.outputs = [])
    (modulus : ctx.modulus = Noctium.Field.modulus) (law : Coordinates ctx)
    (empty : state.events = []) (encoded : encodeState decls state = some xs)
    (layout : Layout bytes xs view) :
    Runs bytes ctx hash xs run ↔
      ∃ env results next ys, call.run ctx env state = .ok (results, next) ∧
        encodeState decls next = some ys ∧
        run = ⟨argumentTape .private call.circuit.inputs env, holds ys,
          results.flatMap (fun r => valueFields r.2), view ys⟩ := by
  have quiet {env made : EvalEnv} (ran : call.circuit.run ctx env = .ok made) : [] = made := by
    have result := (circuit_iff.mp ran).2.2.2.2.2
    rw [plain] at result
    exact Except.ok.inj result
  constructor
  · rintro ⟨rows, w, found, held, hidden, moved, returned, seen⟩
    obtain ⟨ys, final, shown⟩ := layout found moved
    let out : Outcome := ⟨⟨consumed w.native (inputNames .public rows), run.secrets⟩,
      ys, [], run.returned⟩
    have native : Accepted bytes ctx hash xs state.events out := by
      apply (accepted_emitted checked encoded).mpr
      refine ⟨modulus, rows, w, found, held, rfl, hidden, ?_, returned⟩
      rw [empty]
      exact moved.trans (congrArg some final)
    obtain ⟨env, made, _, results, next, _, source, circuit, _, _, streams, after, _, answer⟩ :=
      to_called checked encoded native
    cases quiet circuit
    refine ⟨env, results, next, ys, source, after, ?_⟩
    have secret : run.secrets = argumentTape .private call.circuit.inputs env :=
      congrArg (·.privateValues) streams
    rw [← secret, ← final, ← seen.trans shown]
    change run.returned = _ at answer
    rw [← answer]
  · rintro ⟨env, results, next, ys, source, after, rfl⟩
    obtain ⟨out, called, stored, _, native⟩ := run_accepted checked modulus law hash encoded source
    obtain ⟨made, _, values, _, _, ran, circuit, _, _, streams, _, _, answer⟩ := called
    cases quiet circuit
    cases Except.ok.inj (ran.symm.trans source)
    cases Option.some.inj (stored.symm.trans after)
    obtain ⟨_, rows, w, found, held, _, hidden, moved, returned⟩ :=
      (accepted_emitted checked encoded).mp native
    rw [empty] at moved
    obtain ⟨ys, final, shown⟩ := layout found moved
    have equal := congrArg Machine.stack final
    change [(true, Node.array out.state)] = [(true, Node.array ys)] at equal
    have same := List.cons.inj equal
    have nodes := Prod.mk.inj same.1
    cases Node.array.inj nodes.2
    refine ⟨rows, w, found, held, ?_, moved.trans (congrArg some final),
      answer.symm.trans returned, shown.symm⟩
    rw [streams] at hidden
    exact hidden

end CellTrace
