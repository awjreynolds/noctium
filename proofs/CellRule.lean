import proofs.CellExact
import proofs.CellStart

namespace CellTrace

open Noctium (Entrypoint EvalContext EvalEnv LedgerState SourceSpan StateDecl Value)
open Noctium.Verification
open Noctium.Verification.NativeRelation (Hash scalar)
open Noctium.EffectCall
open EitherKeyRules (Bytes32 Run View secretTape)

theorem circuit_rule {α : Type} {decls : List StateDecl} {call : Entrypoint}
    {bytes : ArtifactBytes.Bytes} {ctx : EvalContext} {hash : Hash} {before : LedgerState}
    {xs : List Node} {view : List Node → View} {run : Run}
    (exact_ : Runs bytes ctx hash xs run ↔
      ∃ env results next ys, call.run ctx env before = .ok (results, next) ∧
        encodeState decls next = some ys ∧
        run = ⟨argumentTape .private call.circuit.inputs env, holds ys,
          results.flatMap (fun r => valueFields r.2), view ys⟩)
    (arguments : α → EvalEnv) (good : α → Prop) (after : α → Fields) (answer : α → List Value)
    (distinct : ∀ {a b}, arguments a = arguments b → a = b)
    (declared : ∀ a, (after a).Declared decls)
    (succeeds : ∀ {env results next}, call.run ctx env before = .ok (results, next) →
      ∃ a, env = arguments a ∧ good a ∧ results.map Prod.snd = answer a ∧
        (after a).Fit ∧ (after a).In next)
    (accepts : ∀ a, good a → ∃ result, call.run ctx (arguments a) before = .ok result) :
    Runs bytes ctx hash xs run ↔ ∃ a, good a ∧
      run = ⟨argumentTape .private call.circuit.inputs (arguments a), holds (after a).nodes,
        (answer a).flatMap valueFields, view (after a).nodes⟩ := by
  have told (results : EvalEnv) : results.flatMap (fun r => valueFields r.2) =
      (results.map Prod.snd).flatMap valueFields := by rw [List.flatMap_map]
  rw [exact_]
  constructor
  · rintro ⟨env, results, next, ys, ran, cells, rfl⟩
    obtain ⟨a, rfl, ok, answered, fit, held⟩ := succeeds ran
    cases Option.some.inj (cells.symm.trans (encode_fields (declared a) fit held))
    exact ⟨a, ok, by rw [told, answered]⟩
  · rintro ⟨a, ok, rfl⟩
    obtain ⟨⟨results, next⟩, ran⟩ := accepts a ok
    obtain ⟨b, same, _, answered, fit, held⟩ := succeeds ran
    cases distinct same
    exact ⟨_, results, next, _, ran, encode_fields (declared a) fit held, by rw [told, answered]⟩

theorem context_law (H : EitherKeyRules.CodeHash) :
    OpenZeppelinPort.ConfidentialTokenNative.Coordinates (EitherKeyRules.context H) :=
  fun made => by cases made

theorem distinct_codes {name : String} {a b : Bytes32}
    (same : [(name, Value.bytes 32 a.bytes)] = [(name, Value.bytes 32 b.bytes)]) : a = b := by
  simp only [List.cons.injEq, Prod.mk.injEq, Value.bytes.injEq, true_and, and_true] at same
  exact Bytes32.ext same

theorem code_tape {inputs : List Noctium.Input} {name : String} {span : SourceSpan}
    (single : inputs = [⟨name, .bytes 32, .private, span⟩]) (code : Bytes32) :
    argumentTape .private inputs [(name, .bytes 32 code.bytes)] = secretTape code := by
  have typed : (Value.bytes 32 code.bytes).as (.bytes 32) = some code.bytes :=
    Entry.pack_typed (fits_code (EitherKeyRules.context id) code)
  simp [single, argumentTape, typed, secretTape, OpenZeppelinPort.ConfidentialTokenNative.encode]

theorem same_code {a b : Bytes32} (same : secretTape a = secretTape b) : a = b := by
  have each : ∀ {xs ys : List Nat}, (∀ x ∈ xs, x < 256) → (∀ y ∈ ys, y < 256) →
      xs.map scalar = ys.map scalar → xs = ys := by
    intro xs
    induction xs with
    | nil => intro ys _ _ same; cases ys <;> first | rfl | cases same
    | cons x xs ih =>
      intro ys one two same
      cases ys with
      | nil => cases same
      | cons y ys =>
        obtain ⟨here, rest⟩ := List.cons.inj same
        obtain ⟨small, one⟩ := List.forall_mem_cons.mp one
        obtain ⟨small', two⟩ := List.forall_mem_cons.mp two
        rw [scalar_inj (Nat.lt_trans small (by decide)) (Nat.lt_trans small' (by decide)) here,
          ih one two rest]
  exact Bytes32.ext (each a.small b.small same)

end CellTrace
