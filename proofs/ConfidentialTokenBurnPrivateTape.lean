import proofs.ConfidentialTokenBurnFromPrivateTape
import proofs.ConfidentialTokenBurnChecked

namespace OpenZeppelinPort.ConfidentialTokenBurn.PrivateTape

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness)
open ConfidentialTokenBurnFrom.PrivateInputs (Octets block names HasBlock)
open ConfidentialTokenBurnFrom.PrivateTape (block_values octets block_holds)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step Holds)
open ConfidentialTokenBurnFrom.FullCircuit (pick)
open Circuit (secret seed publicNames privateNames)

structure Inputs where
  amount : Fin (2 ^ 128)
  identity : Octets
  opening : Octets
  balance : Fin (2 ^ 248)
  randomness : Octets

def entries (i : Inputs) :=
  [("%input_value", scalar i.amount.val), ("%input_$helper14", scalar i.balance.val)] ++
  block Circuit.identity i.identity ++ block secret i.opening ++ block seed i.randomness

def nativeNames :=
  ["%input_value", "%input_$helper14"] ++ names Circuit.identity ++ names secret ++ names seed

def install (i : Inputs) (base : Witness) : Witness :=
  {base with native := fun n => ((entries i).lookup n).getD (base.native n)}

variable {i : Inputs} {base w : Witness} {n : String} {v : Scalar}

theorem keys (i : Inputs) : (entries i).map Prod.fst = nativeNames := by
  simp only [entries, block, nativeNames, names, List.map_append, List.map_map, Function.comp_def]
  rfl

def Bound (i : Inputs) (w : Witness) : Prop :=
  ∀ n v, (n, v) ∈ entries i → w.native n = v

set_option maxHeartbeats 4000000 in
private theorem unique : nativeNames.Nodup := by decide +kernel

theorem installed (i : Inputs) (base : Witness) : Bound i (install i base) := by
  intro n v mem
  have u : ((entries i).map Prod.fst).Nodup := by rw [keys]; exact unique
  simp only [install, ConfidentialTokenBurnFrom.PrivateInputs.lookup u mem, Option.getD_some]

theorem frame (outside : n ∉ nativeNames) : (install i base).native n = base.native n := by
  have missing : (entries i).lookup n = none := by
    rw [List.lookup_eq_none_iff]
    intro a h
    have mem := List.mem_map_of_mem (f := Prod.fst) h
    rw [keys] at mem
    have ne : n ≠ a.1 := fun eq => outside (eq.symm ▸ mem)
    simp [ne]
  simp [install, missing]

def tape (i : Inputs) :=
  [scalar i.amount.val] ++ octets i.identity ++ octets i.opening ++
    octets i.randomness ++ [scalar i.balance.val]


structure Assigned (i : Inputs) (w : Witness) : Prop where
  amount : w.native "%input_value" = scalar i.amount.val
  balance : w.native "%input_$helper14" = scalar i.balance.val
  identity : HasBlock Circuit.identity i.identity w
  opening : HasBlock secret i.opening w
  randomness : HasBlock seed i.randomness w

theorem assigned (h : Bound i w) : Assigned i w := by
  unfold Bound entries at h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  exact ⟨h _ _ (.inl (.inl (.inl (.inl rfl)))), h _ _ (.inl (.inl (.inl (.inr rfl)))),
    fun n v m => h n v (.inl (.inl (.inr m))), fun n v m => h n v (.inl (.inr m)),
    fun n v m => h n v (.inr m)⟩

theorem private_order (a : Assigned i w) : privateNames.map w.native = tape i := by
  change (["%input_value"] ++ (List.range 32).map Circuit.identity.byteName ++
    (List.range 32).map secret.byteName ++
    (List.range 32).map seed.byteName ++ ["%input_$helper14"]).map w.native = _
  simp only [List.map_append, List.map_cons, List.map_nil, a.amount, a.balance,
    block_values a.identity, block_values a.opening, block_values a.randomness, tape]

def indices : List Nat :=
  (4 :: List.range' 10 97 2) ++ [5,203] ++
  [Circuit.identity, secret, seed].flatMap fun b =>
    List.range' (b.inputOffset+1) 32 2 ++ List.range' b.roundsOffset 60

def rows : List Step :=
  privateNames.map (fun n => Step.shared (.scalar (.input .private n))) ++
  [.shared (.scalar (.bits (.reference "%input_value") 128)),
   .shared (.scalar (.bits (.reference "%input_$helper14") 248))] ++
  [Circuit.identity, secret, seed].flatMap fun b =>
    b.widths ++ (List.range 30).flatMap b.roundRows

theorem constraints (ctx : EvalContext) (hash : Hash) (a : Assigned i w) :
    ∀ r ∈ rows, Holds ctx hash w r := by
  intro r mem
  rcases List.mem_append.mp mem with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      exact True.intro
    · have amt : (w.native "%input_value").val < 2 ^ 128 := by
        rw [a.amount, scalar_no_wrap _ (Nat.lt_trans i.amount.isLt (by decide))]
        exact i.amount.isLt
      have bal : (w.native "%input_$helper14").val < 2 ^ 248 := by
        rw [a.balance, scalar_no_wrap _ (Nat.lt_trans i.balance.isLt (by decide))]
        exact i.balance.isLt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact amt
      · exact bal
  · obtain ⟨b, hb, hr⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact block_holds ctx hash a.identity r hr
    · exact block_holds ctx hash a.opening r hr
    · exact block_holds ctx hash a.randomness r hr

abbrev Layout (steps : List Step) : Prop :=
  pick steps indices = rows ∧
  (∀ n ∈ publicNames, n ∉ nativeNames)

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  NativeProgram.check bytes && decide (Layout NativeProgram.expected)

/-- Fill the private fields and all byte packing intermediates from bounded
inputs. No prior witness correctness or ledger agreement is required. -/
theorem construct {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true)
    (i : Inputs) (base : Witness) (ctx : EvalContext) (hash : Hash) :
    let w := install i base
    Circuit.decodeBytes bytes = .ok NativeProgram.expected ∧
    publicNames.map w.native = publicNames.map base.native ∧
    privateNames.map w.native = tape i ∧
    (∀ r ∈ pick NativeProgram.expected indices, Holds ctx hash w r) ∧
    (∀ n ∉ nativeNames, w.native n = base.native n) ∧
    w.point = base.point ∧ w.digest = base.digest ∧ w.exponent = base.exponent := by
  obtain ⟨program, part⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨steps, parsed, layout⟩ := NativeProgram.check_sound program
  obtain ⟨matched, outside⟩ := of_decide_eq_true part
  have a := assigned (installed i base)
  refine ⟨by rw [parsed, layout.1], ?_, private_order a, ?_, fun _ h => frame h, rfl, rfl, rfl⟩
  · exact List.map_congr_left fun n mem => frame (outside n mem)
  · rw [matched]
    exact constraints ctx hash a

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burn.zkir"
  let bytes := (← IO.FS.readBinFile file).data.toList
  unless check bytes do throw <| IO.userError "wrong direct burn private slice"
  unless indices.length == 376 && indices.eraseDups.length == 376 && nativeNames.length == 278 do
    throw <| IO.userError "unexpected private slice size"
  let i : Inputs := ⟨⟨2^128-1, by decide⟩, Vector.replicate 32 0, Vector.replicate 32 255,
    ⟨2^248-1, by decide⟩, Vector.ofFn fun j => UInt8.ofNat j.val⟩
  let base : Witness := ⟨fun _ => one, fun _ => (1,2), fun _ => ⟨0, by decide⟩, fun _ => []⟩
  let w := install i base
  let values := (privateNames.map w.native).map Fin.val
  unless values == Circuit.privateTape (2^128-1) (List.replicate 32 0)
      (List.replicate 32 255) (List.range 32) (2^248-1) &&
      (w.native "%v131").val == 2^248-1 && w.native "%input_oldSupply" == one do
    throw <| IO.userError "wrong direct burn private boundary"
  IO.println "Direct burn constructed 376 private rows and 98 ordered inputs"

end OpenZeppelinPort.ConfidentialTokenBurn.PrivateTape
