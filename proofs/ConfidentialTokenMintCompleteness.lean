import proofs.ConfidentialTokenMintMemoRows
import proofs.ConfidentialTokenMintInstall
import proofs.ConfidentialTokenMintSoundness

namespace OpenZeppelinPort.ConfidentialTokenMintCompleteness

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintNativeSupply
open ConfidentialTokenMintNativeCredit (creditRows)
open ConfidentialTokenMintNativeSeed (epochRows packingRows)
open ConfidentialTokenMintInputCompleteness (Inputs Bounds)
open ConfidentialTokenMintGuardCompleteness (Bound)
open ConfidentialTokenMintSupply ConfidentialTokenMintOracles
open ConfidentialTokenMintLayout (expected)

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {i : Inputs}
    {supply : Scalar} {memos epochs : _root_.Bool}

private theorem final_rows
    (old : w.native "%input_oldSupply" = supply)
    (amount : (w.native "%input_value").val = i.value)
    (sum : w.native "%v137" = scalar (supply.val + i.value))
    (compareOk : w.native "%v138" = one)
    (fits : supply.val + i.value ≤ uint128Max) :
    ∀ row ∈ (supplyProgram.instructions.drop 3).map Row.scalar, Holds ctx hash w row := by
  have same : extend w.native = w.native := by
    funext name
    unfold extend
    split
    · subst name; rw [old, amount, sum]
    split
    · subst name; exact compareOk.symm
    rfl
  have sat := supply_complete hash w.native (by rw [old, amount]; exact fits)
  rw [same] at sat
  intro row h
  obtain ⟨op, memberOf, rfl⟩ := List.mem_map.mp h
  exact sat.instructions op (List.mem_of_mem_drop memberOf)

private theorem assemble
    (input : ∀ row ∈ expected.rows.take 89, Holds ctx hash w row)
    (seed : ∀ row ∈ epochRows ++ packingRows, Holds ctx hash w row)
    (credit : ∀ row ∈ creditRows.take 27, Holds ctx hash w row)
    (pending : ∀ row ∈ (creditRows.drop 34).take 2, Holds ctx hash w row)
    (memo : ∀ row ∈ (creditRows.drop 27).take 7 ++ creditRows.drop 36, Holds ctx hash w row)
    (guards : ∀ row ∈ ConfidentialTokenMintNativeGuards.expectedRows, Holds ctx hash w row)
    (last : ∀ row ∈ (supplyProgram.instructions.drop 3).map Row.scalar, Holds ctx hash w row) :
    ∀ row ∈ expected.rows, Holds ctx hash w row := by
  have split : expected.rows = expected.rows.take 89 ++ (epochRows ++ packingRows) ++
      creditRows.take 27 ++ (creditRows.drop 27).take 7 ++ (creditRows.drop 34).take 2 ++
      creditRows.drop 36 ++ ConfidentialTokenMintNativeGuards.expectedRows ++
      (supplyProgram.instructions.drop 3).map Row.scalar := by rfl
  rw [split]
  intro row h
  simp only [List.mem_append] at h
  rcases h with ((((((h|(h|h))|h)|h)|h)|h)|h)|h
  · exact input _ h
  · exact seed _ (List.mem_append_left _ h)
  · exact seed _ (List.mem_append_right _ h)
  · exact credit _ h
  · exact memo _ (List.mem_append_left _ h)
  · exact pending _ h
  · exact memo _ (List.mem_append_right _ h)
  · exact guards _ h
  · exact last _ h

/-- The observed reads needed to relate a native assignment to the source
ledger. Both presence flags are explicit, even though source evaluation
computes them directly from the map children. -/
structure Matched (state : LedgerState) (w : Witness)
    (ms : Option (List (List Value))) (old : Option Nat) : Prop where
  account : ConfidentialTokenMintPrefixConstruction.AccountReads state w ms old
  supplyCell : state.cells.lookup "totalSupply" =
    some (.uint uint128Max (w.native "%input_oldSupply").val)
  memoPresent : w.native "%input_memoListPresent" = bit ms.isSome
  epochPresent : w.native "%input_epochPresent" = bit old.isSome

/-- Construct a satisfying assignment for the complete checked relation from
a successful source execution. The source argument schema is fixed, with
arbitrary field values, account contents, seed and admitted oracle responses.
This theorem concerns circuit satisfaction. The padded statement still needs
an independent match to the active plan and ledger execution. -/
theorem source_to_native {zkir impact : ArtifactBytes.Bytes}
    (verified : ConfidentialTokenMintSoundness.check zkir impact = Bool.true)
    {p : MintProgram} (program : (ArtifactBytes.parse zkir).bind decode = .ok p)
    (laws : Laws ctx) (hash : Hash)
    {state next : LedgerState} {outputs : EvalEnv}
    {ms : Option (List (List Value))} {old : Option Nat}
    (history : MintHistory state i.recipient ms old)
    (room : (ms.getD []).length < 2 ^ 64 - 1)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply.val))
    (supplyBound : supply.val ≤ uint128Max)
    (success : mintEntry.run ctx i.source state = .ok (outputs, next)) :
    ∃ w groups,
      Satisfies ctx hash p w i.arguments (i.streams w) groups ∧
      Matched state w ms old ∧
      ConfidentialTokenMintSourceInputs.reconstruct i.arguments (i.streams w) = some i.source ∧
      ConfidentialTokenMintNativeMemo.readOutputs groups = some outputs ∧
      next.cells.lookup "totalSupply" = some (.uint uint128Max (w.native "%v137").val) := by
  have layout := (ConfidentialTokenMintSoundness.checked_layout verified).1
  rw [layout] at program
  cases Except.ok.inj program
  simp only [ConfidentialTokenMintSoundness.check, Bool.and_eq_true] at verified
  obtain ⟨⟨⟨reads, credit⟩, seed⟩, guards⟩ := verified
  have parsed := (ConfidentialTokenMintNativeReads.check_sound reads).1
  rw [parsed] at layout
  change decode (ArtifactBytes.tree zkir) = .ok expected at layout
  obtain ⟨_, circuit, _⟩ := mint_run_steps ctx _ state outputs next success
  have b := ConfidentialTokenMintInputCompleteness.bounds laws.modulus
    (ConfidentialTokenMintInputCompleteness.of_run circuit)
  obtain ⟨d, ready⟩ := ConfidentialTokenMintCreditCompleteness.prepare laws b circuit
  obtain ⟨m, memo⟩ := ConfidentialTokenMintMemoCompleteness.prepare laws b ready circuit
  let w := ConfidentialTokenMintInstall.construct i d m ms.isSome old.isSome supply
  obtain ⟨input, pack, cr, mem, guardWires, sum, cmp⟩ :=
    ConfidentialTokenMintInstall.installed i d m ms.isSome old.isSome supply b.seed.1
  obtain ⟨initialRows, args, pub, priv, env⟩ :=
    ConfidentialTokenMintInputCompleteness.complete credit layout laws b ready.oracles input hash
  have seedRows := ConfidentialTokenMintSeedCompleteness.rows_hold input pack b
    ready.epoch ready.validEpoch hash
  obtain ⟨curve, points⟩ := ConfidentialTokenMintCreditCompleteness.rows_hold b ready input pack cr hash
  have memoRows := ConfidentialTokenMintMemoCompleteness.rows_hold (hash := hash) b memo input cr mem
  have history' : MintHistory state (ConfidentialTokenMintNativeReads.recipient w.native) ms old := by
    rw [ConfidentialTokenMintInputCompleteness.recipient_exact b input]
    exact history
  have run : mintEntry.run ctx (ConfidentialTokenMintSourceInputs.environment w (i.streams w))
      state = .ok (outputs, next) := by rw [env]; exact success
  obtain ⟨guardRows, initialized, sourceCell, advanced, records⟩ :=
    ConfidentialTokenMintGuardCompleteness.from_source (hash := hash) (w := w) guardWires
      (input.x.trans input.keyX.symm) (input.y.trans input.keyY.symm)
      laws.modulus supplyCell supplyBound history' run
  have init : state.cells.lookup "initialized" =
      some (.bool (decide (w.native "%input_isInitialized" = one))) := by
    rw [initialized, guardWires.initialized]; rfl
  have matched : Matched state w ms old :=
    ⟨⟨init, records, history', advanced, room⟩, sourceCell, guardWires.memoPresent, guardWires.epochPresent⟩
  obtain ⟨fits, written, _⟩ := mint_run_success ctx i.source state outputs next supply.val i.value
    laws.modulus supplyCell rfl supplyBound b.amount success
  have amount : (w.native "%input_value").val = i.value := by
    rw [input.value, ConfidentialTokenMintInputCompleteness.amount_exact b]
  have last := final_rows (ctx := ctx) (hash := hash) (w := w) (i := i)
    guardWires.oldSupply amount sum cmp fits
  let groups := expected.rows.filterMap (impactFields w.native)
  have sat : Satisfies ctx hash expected w i.arguments (i.streams w) groups :=
    ⟨laws.modulus, assemble initialRows seedRows curve points memoRows guardRows last,
      args, pub, priv, rfl⟩
  have reconstructed := ConfidentialTokenMintInputCompleteness.reconstruct b w
  obtain ⟨actual, observed⟩ := ConfidentialTokenMintOutputAgreement.output_agreement
    reads credit seed guards layout sat reconstructed
  rw [← Except.ok.inj (circuit.symm.trans actual)] at observed
  refine ⟨w, groups, sat, matched, reconstructed, observed, ?_⟩
  rw [sum, scalar_no_wrap _ (Nat.lt_of_le_of_lt fits uint128_model_bounds.2.2)]
  exact written

/-- The same seven outputs occur in the source call and the native statement.
In particular, if this source call fails, no matching assignment exists.
The native side contains no source success or intermediate oracle premises. -/
theorem mint_equivalence {zkir impact : ArtifactBytes.Bytes}
    (verified : ConfidentialTokenMintSoundness.check zkir impact = Bool.true)
    {p : MintProgram} (program : (ArtifactBytes.parse zkir).bind decode = .ok p)
    (laws : Laws ctx) (hash : Hash) (outputs : EvalEnv)
    {state : LedgerState} {ms : Option (List (List Value))} {old : Option Nat}
    (history : MintHistory state i.recipient ms old)
    (room : (ms.getD []).length < 2 ^ 64 - 1)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply.val))
    (supplyBound : supply.val ≤ uint128Max) :
    (∃ next, mintEntry.run ctx i.source state = .ok (outputs, next)) ↔
    ∃ w groups,
      Satisfies ctx hash p w i.arguments (i.streams w) groups ∧
      Matched state w ms old ∧
      ConfidentialTokenMintSourceInputs.reconstruct i.arguments (i.streams w) = some i.source ∧
      ConfidentialTokenMintNativeMemo.readOutputs groups = some outputs := by
  constructor
  · rintro ⟨next, success⟩
    obtain ⟨w, groups, sat, matched, reconstructed, returned, _⟩ :=
      source_to_native verified program laws hash history room supplyCell supplyBound success
    exact ⟨w, groups, sat, matched, reconstructed, returned⟩
  · rintro ⟨w, groups, sat, matched, reconstructed, returned⟩
    obtain ⟨env, actual, next, source, observed, run, _⟩ :=
      ConfidentialTokenMintSoundness.native_to_source verified program sat
        matched.account matched.supplyCell
    rw [reconstructed] at source
    rw [returned] at observed
    cases source
    cases observed
    exact ⟨next, run⟩

end OpenZeppelinPort.ConfidentialTokenMintCompleteness
