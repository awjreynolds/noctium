import proofs.ConfidentialTokenMintWireStep
import proofs.ConfidentialTokenMintDecoderWidths

namespace OpenZeppelinPort.ConfidentialTokenMintDecoderSSA

open Noctium Noctium.Verification NativeRelation NativeRelationJson
open ConfidentialTokenMintRelation
open Lean (Json)
open ConfidentialTokenMintBitProcessor

/-- Destination names in reverse row order, followed by the starting names. -/
def wires (names : List String) : List Row → List String
  | [] => names
  | row :: rows => wires (row.destinations.map Prod.fst ++ names) rows

private theorem bind_ok {α β : Type} {a : Except String α} {f : α → Except String β} {b : β}
    (ok : (a >>= f) = .ok b) : ∃ x, a = .ok x ∧ f x = .ok b := by
  cases a with
  | error => contradiction
  | ok x => exact ⟨x, rfl, ok⟩

private theorem single {ctx next : Context} {kind : Kind} {name : String}
    (ok : defineWire ctx kind name = .ok next) :
    name ∉ ctx.map Prod.fst ∧ next = (name, kind) :: ctx := by
  unfold defineWire at ok
  obtain ⟨_, good, same⟩ := bind_ok ok
  unfold ensure at good
  split at good <;> try contradiction
  rename_i h
  have missing := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp h).2
  refine ⟨?_, by cases same; rfl⟩
  intro mem
  obtain ⟨p, hp, eq⟩ := List.mem_map.mp mem
  simpa [eq] using List.lookup_eq_none_iff.mp missing p hp

private theorem register {ctx next ds : Context}
    (clean : (ctx.map Prod.fst).Nodup) (ok : defineAll ctx ds = .ok next) :
    (next.map Prod.fst).Nodup ∧
    (next.map Prod.fst).Perm (ds.map Prod.fst ++ ctx.map Prod.fst) := by
  induction ds generalizing ctx with
  | nil => cases ok; exact ⟨clean, List.Perm.refl _⟩
  | cons d ds ih =>
    obtain ⟨mid, first, rest⟩ := bind_ok ok
    obtain ⟨fresh, rfl⟩ := single first
    obtain ⟨nodup, perm⟩ := ih (ctx := d :: ctx) (List.nodup_cons.mpr ⟨fresh, clean⟩) rest
    refine ⟨nodup, perm.trans ?_⟩
    simp only [List.map_cons, List.cons_append]
    exact List.perm_middle

private theorem lift_perm {a b : List String} (rows : List Row) (perm : a.Perm b) :
    (wires a rows).Perm (wires b rows) := by
  induction rows generalizing a b with
  | nil => exact perm
  | cons row rest ih => exact ih (perm.append_left _)

theorem rows_valid {ctx : Context} {raw : List Json} {rows : List Row}
    (clean : (ctx.map Prod.fst).Nodup) (ok : decodeRows ctx raw = .ok rows) :
    (wires (ctx.map Prod.fst) rows).Nodup ∧ rows.all supported = _root_.Bool.true := by
  induction raw generalizing ctx rows with
  | nil => contradiction
  | cons json raw ih =>
    rw [decodeRows] at ok
    obtain ⟨⟨row, next⟩, parsed, tail⟩ := bind_ok ok
    obtain ⟨r, readRow, result⟩ := bind_ok parsed
    obtain ⟨out, added, same⟩ := bind_ok result
    cases same
    have width := ConfidentialTokenMintDecoderWidths.parsed_width readRow
    obtain ⟨unique, perm⟩ := register clean added
    dsimp only at tail
    split at tail
    · obtain ⟨_, _, same⟩ := bind_ok tail
      cases same
      exact ⟨perm.nodup_iff.mp unique, rfl⟩
    · obtain ⟨rest, more, same⟩ := bind_ok tail
      cases same
      obtain ⟨distinct, widths⟩ := ih unique more
      exact ⟨(lift_perm rest perm).nodup_iff.mp distinct, Bool.and_eq_true_iff.mpr ⟨width, widths⟩⟩

theorem decoded_valid {json : Json} {program : MintProgram}
    (ok : ConfidentialTokenMintRelation.decode json = .ok program) :
    (wires program.arguments program.rows).Nodup ∧ program.rows.all supported = _root_.Bool.true := by
  unfold ConfidentialTokenMintRelation.decode at ok
  obtain ⟨_, _, rest⟩ := bind_ok ok
  obtain ⟨_, _, rest⟩ := bind_ok rest
  obtain ⟨_, _, rest⟩ := bind_ok rest
  obtain ⟨header, _, rest⟩ := bind_ok rest
  obtain ⟨_, good, rest⟩ := bind_ok rest
  obtain ⟨rows, parsed, same⟩ := bind_ok rest
  cases same
  unfold ensure at good
  split at good <;> try contradiction
  rename_i h
  have names := eq_of_beq (Bool.and_eq_true_iff.mp h).2
  have clean : (header.arguments.map (fun name => (name, Kind.field)) |>.map Prod.fst).Nodup := by
    rw [names]
    decide
  simpa [Function.comp_def] using rows_valid clean parsed

open ConfidentialTokenMintProcessorTyped ConfidentialTokenMintProcessorWhole
open ConfidentialTokenMintTaggedMemory ConfidentialTokenMintWireStep

private theorem initial_unique {names : List String} {rows : List Row}
    (unique : (wires names rows).Nodup) : names.Nodup := by
  induction rows generalizing names with
  | nil => exact unique
  | cons row rows ih =>
    exact (List.nodup_append.mp (ih (names := row.destinations.map Prod.fst ++ names) unique)).2.1

theorem run_separate {ctx : EvalContext} {s final : TypedState} {rows : List Row}
    {names : List String} (sep : Separate s) (bound : Bound s names)
    (unique : (wires names rows).Nodup) (ok : runTyped ctx s rows = some final) :
    Separate final := by
  induction rows generalizing s names with
  | nil => cases ok; exact sep
  | cons row rows ih =>
    rw [wires] at unique
    have disjoint := (List.nodup_append.mp (initial_unique unique)).2.2
    obtain ⟨mid, first, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨next, inside⟩ := preserve sep bound
      (fun k mem present => disjoint k mem k present rfl) first
    exact ih next inside unique rest

/-- The input artifact supplies uniqueness. No occupancy scan or final
memory hypothesis is needed. Initial memory must cover only arguments. -/
theorem decoded_packed {json : Json} {program : MintProgram} {ctx : EvalContext}
    {s final : TypedState} (decoded : ConfidentialTokenMintRelation.decode json = .ok program)
    (start : Separate s) (bound : Bound s program.arguments)
    (ok : runFinished ctx s program.rows = some final) :
    (packedRun ctx (pack s) program.rows).map unpack = some final := by
  obtain ⟨unique, allowed⟩ := decoded_valid decoded
  apply packed_finished allowed ok
  obtain ⟨mid, ran, finished⟩ := Option.bind_eq_some_iff.mp ok
  have same := (finishTyped_exact_tapes finished).1
  subst mid
  exact run_separate start bound unique ran

end OpenZeppelinPort.ConfidentialTokenMintDecoderSSA
