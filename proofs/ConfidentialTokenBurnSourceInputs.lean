import proofs.ConfidentialTokenBurnSourceTrace

namespace OpenZeppelinPort.ConfidentialTokenBurn.SourceInputs

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace
open ConfidentialTokenMintNativeMeaning (ValidDigest)
open ConfidentialTokenBurnFrom (bytes_read)
open ConfidentialTokenBurnFrom.PrivateInputs (Octets)
open PrivateTape (Inputs)

def octets (bs : List Nat) : Option Octets :=
  if h : bs.length = 32 ∧ ∀ n ∈ bs, n < 256 then
    some ⟨(bs.map UInt8.ofNat).toArray, by simp [h.1]⟩
  else none

def fetch (env : EvalEnv) (name : String) : Option Octets := do
  let some (.bytes 32 bs) := env.lookup name | none
  octets bs

def decode (env : EvalEnv) : Option Inputs := do
  let some (.uint m n) := env.lookup "value" | none
  let some (.uint width balance) := env.lookup "$helper14" | none
  if h : m = uint128Max ∧ width = 2^248-1 ∧ n < 2^128 ∧ balance < 2^248 then
    let owner ← fetch env "$helper6"
    let opening ← fetch env "$helper8"
    let seed ← fetch env "$helper10"
    return ⟨⟨n,h.2.2.1⟩, owner, opening, ⟨balance,h.2.2.2⟩, seed⟩
  else none

variable {env values : EvalEnv} {ctx : EvalContext}

theorem pack {bs : List Nat} (ok : ValidDigest bs) :
    ∃ x : Octets, octets bs = some x ∧ x.toList.map UInt8.toNat = bs := by
  unfold octets
  unfold ValidDigest at ok
  rw [dite_eq_left ok]
  refine ⟨_, rfl, ?_⟩
  simp [List.map_map]

  calc
    _ = bs.map id := List.map_congr_left fun n mem => UInt8.toNat_ofNat_of_lt (ok.2 n mem)
    _ = bs := by simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem decoded (circuit : burnEntry.circuit.run ctx env = .ok values) :
    ∃ i, decode env = some i ∧ SourceTrace.Bound env i := by
  have checks := constraints_drop _ 3 (constraints_run circuit)
  rw [debit_constraints] at checks
  have before := (constraint_cons checks).1
  rw [eval_wrap] at before
  obtain ⟨_, steps, _⟩ := bind_ok before
  unfold debitSteps at steps
  obtain ⟨n, valRun, steps⟩ := extendCons steps
  obtain ⟨_, _, steps⟩ := extendCons steps
  obtain ⟨_, _, steps⟩ := extendCons steps
  obtain ⟨_, _, steps⟩ := extendCons steps
  obtain ⟨_, _, steps⟩ := extendCons steps
  obtain ⟨owner, accountRun, steps⟩ := extendCons steps
  obtain ⟨opening, openingRun, steps⟩ := extendCons steps
  obtain ⟨seed, seedRun, steps⟩ := extendCons steps
  obtain ⟨balance, amountRun, _⟩ := extendCons steps
  rw [Expr.eval.eq_73] at amountRun
  obtain ⟨_, _, amountRun⟩ := bind_ok amountRun
  rw [Expr.eval.eq_73] at amountRun
  obtain ⟨_, _, amountRun⟩ := bind_ok amountRun
  have valueAt : env.lookup "value" = some (.uint uint128Max n) := ref_ok valRun
  have balanceAt : env.lookup "$helper14" = some (.uint (2^248-1) balance) := by
    simpa [List.lookup_cons] using ref_wide_ok amountRun
  have ownerAt : env.lookup "$helper6" = some (.bytes 32 owner) := by
    simpa [List.lookup_cons] using (bytes_read accountRun).1
  have keyAt : env.lookup "$helper8" = some (.bytes 32 opening) := by
    simpa [List.lookup_cons] using (bytes_read openingRun).1
  have seedAt : env.lookup "$helper10" = some (.bytes 32 seed) := by
    simpa [List.lookup_cons] using (bytes_read seedRun).1
  obtain ⟨a, ha, ea⟩ := pack (bytes_read accountRun).2
  obtain ⟨b, hb, eb⟩ := pack (bytes_read openingRun).2
  obtain ⟨c, hc, ec⟩ := pack (bytes_read seedRun).2
  have small : n < 2^128 := Nat.lt_of_le_of_lt (value_ok valRun) (by decide)
  have wide := wide_bound amountRun
  refine ⟨⟨⟨n,small⟩,a,b,⟨balance,wide⟩,c⟩, ?_, valueAt, ?_, ?_, ?_, balanceAt⟩
  · simp [decode, valueAt, balanceAt, small, wide, fetch, ownerAt, keyAt, seedAt,
      ha, hb, hc, bind, Option.bind, pure]
  · exact ea.symm ▸ ownerAt
  · exact eb.symm ▸ keyAt
  · exact ec.symm ▸ seedAt

end OpenZeppelinPort.ConfidentialTokenBurn.SourceInputs
