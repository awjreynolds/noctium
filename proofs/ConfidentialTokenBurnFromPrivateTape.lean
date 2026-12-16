import proofs.ConfidentialTokenBurnFromPrivateInputs

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.PrivateTape

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness preimage)
open NativeBytes (Block seed secret)
open PrivateInputs

def octets (x : Octets) := x.toList.map (fun b => scalar b.toNat)

def tape (i : Inputs) :=
  [scalar i.amount.val] ++ octets i.identity ++ octets i.opening ++
    [scalar i.balance.val] ++ octets i.randomness

variable {w base : Witness} {i : Inputs} {b : Block} {x : Octets}

theorem block_values (h : HasBlock b x w) :
    ((List.range 32).map b.byteName).map w.native = octets x := by
  apply List.ext_getElem
  · simp [octets]
  · intro j hj hj'
    have lt : j < 32 := by simpa using hj
    simp [octets, h.readByte j lt, byte, lt]

theorem packed (h : HasBlock b x w) (ctx : EvalContext) (hash : Hash) :
    preimage [.bytes32] [w.native (b.byteName 31), w.native (b.accumulated 30)] =
      some (x.toList.map UInt8.toNat) := by
  rw [(h.packing ctx hash).packed]
  have eq := congrArg (List.map Fin.val) (block_values h)
  simp only [List.map_map, Function.comp_def, octets] at eq
  unfold Block.bytes
  rw [eq]
  apply congrArg some
  apply List.map_congr_left
  intro v _
  exact scalar_no_wrap _ (Nat.lt_trans v.toNat_lt (by decide))

structure Assigned (i : Inputs) (w : Witness) : Prop where
  amount : w.native NativeSupply.debit = scalar i.amount.val
  balance : w.native NativeEscrow.balance = scalar i.balance.val
  identity : HasBlock NativeBytes.identity i.identity w
  opening : HasBlock secret i.opening w
  randomness : HasBlock seed i.randomness w

theorem assigned (h : Bound i w) : Assigned i w := by
  unfold Bound entries at h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  exact ⟨h _ _ (.inl (.inl (.inl (.inl rfl)))), h _ _ (.inl (.inl (.inl (.inr rfl)))),
    fun n v m => h n v (.inl (.inl (.inr m))), fun n v m => h n v (.inl (.inr m)),
    fun n v m => h n v (.inr m)⟩

theorem private_order (a : Assigned i w) : Streams.privateNames.map w.native = tape i := by
  change ([NativeSupply.debit] ++ (List.range 32).map NativeBytes.identity.byteName ++
    (List.range 32).map secret.byteName ++ [NativeEscrow.balance] ++
    (List.range 32).map seed.byteName).map w.native = _
  simp only [List.map_append, List.map_cons, List.map_nil, a.amount, a.balance,
    block_values a.identity, block_values a.opening, block_values a.randomness, tape]

open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)

def indices : List Nat :=
  (8 :: List.range' 42 97 2) ++ [9,171,367] ++
  [NativeBytes.identity, secret, seed].flatMap fun b =>
    List.range' (b.inputOffset+1) 32 2 ++ List.range' b.roundsOffset 60

def rows : List Step :=
  Streams.privateNames.map (fun n => Step.shared (.scalar (.input .private n))) ++
  [.shared (.scalar (.bits (.reference NativeSupply.debit) 128)),
   .shared (.scalar (.bits (.reference NativeEscrow.balance) 248)),
   .shared (.scalar (.bits (.reference NativeEscrow.balance) 128))] ++
  [NativeBytes.identity, secret, seed].flatMap fun b =>
    b.widths ++ (List.range 30).flatMap b.roundRows

private theorem block_holds (ctx : EvalContext) (hash : Hash) (h : HasBlock b x w) :
    ∀ r ∈ b.widths ++ (List.range 30).flatMap b.roundRows, Relation.Holds ctx hash w r := by
  intro r mem
  exact (List.mem_append.mp mem).elim ((h.packing ctx hash).widths r)
    ((h.packing ctx hash).rounds r)

theorem constraints (ctx : EvalContext) (hash : Hash) (a : Assigned i w) :
    ∀ r ∈ rows, Relation.Holds ctx hash w r := by
  intro r mem
  rcases List.mem_append.mp mem with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      exact True.intro
    · have amt : (w.native NativeSupply.debit).val < 2 ^ 128 := by
        rw [a.amount, scalar_no_wrap _ (Nat.lt_trans i.amount.isLt (by decide))]
        exact i.amount.isLt
      have bal : (w.native NativeEscrow.balance).val < 2 ^ 128 := by
        rw [a.balance, scalar_no_wrap _ (Nat.lt_trans i.balance.isLt (by decide))]
        exact i.balance.isLt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact amt
      · exact Nat.lt_trans bal (show 2 ^ 128 < 2 ^ 248 by decide)
      · exact bal
  · obtain ⟨b, hb, hr⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact block_holds ctx hash a.identity r hr
    · exact block_holds ctx hash a.opening r hr
    · exact block_holds ctx hash a.randomness r hr

abbrev Layout (steps : List Step) : Prop :=
  FullCircuit.pick steps indices = rows ∧
  (∀ n ∈ Streams.publicNames, n ∉ nativeNames)

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  NativeProgram.check bytes && decide (Layout NativeProgram.expected)

theorem check_sound {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true) :
    Relation.decodeBytes bytes = .ok NativeProgram.expected ∧
    NativeProgram.Layout NativeProgram.expected ∧ Layout NativeProgram.expected := by
  obtain ⟨program, part⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨decode, full⟩ := NativeProgram.check_sound program
  exact ⟨decode, full, of_decide_eq_true part⟩

def streams (i : Inputs) (base : Witness) : InputStreams :=
  ⟨Streams.publicNames.map base.native, tape i⟩

/-- Starting with arbitrary values outside the private slice, construct the
private tape and all 90 rounds. No complete satisfying assignment is assumed. -/
theorem construct {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true)
    (i : Inputs) (base : Witness) (ctx : EvalContext) (hash : Hash) :
    let w := install i base
    Streams.Bound (streams i base) w.native ∧
    (∀ r ∈ FullCircuit.pick NativeProgram.expected indices, Relation.Holds ctx hash w r) ∧
    (∀ n ∉ nativeNames, w.native n = base.native n) ∧
    w.point = base.point ∧ w.digest = base.digest ∧ w.exponent = base.exponent := by
  obtain ⟨_, _, matched, outside⟩ := check_sound checked
  have a := assigned (installed i base)
  refine ⟨⟨?_, (private_order a).symm⟩, ?_, fun _ h => frame h, rfl, rfl, rfl⟩
  · exact List.map_congr_left fun n mem => (frame (i := i) (base := base) (outside n mem)).symm
  · rw [matched]
    exact constraints ctx hash a

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.zkir"
  let bytes := (← IO.FS.readBinFile file).data.toList
  unless check bytes do throw <| IO.userError "wrong burnFrom private slice"
  unless indices.length == 377 && indices.eraseDups.length == 377 && nativeNames.length == 278 do
    throw <| IO.userError "unexpected private slice size"

private def boundary : Inputs :=
  ⟨⟨2^128-1, by decide⟩, Vector.replicate 32 0, Vector.replicate 32 255,
   ⟨0, by decide⟩, Vector.ofFn fun j => UInt8.ofNat j.val⟩

#eval show IO Unit from do
  let base : Witness := ⟨fun _ => one, fun _ => (1,2), fun _ => ⟨0, by decide⟩, fun _ => []⟩
  let w := install boundary base
  let actual := Streams.privateNames.map w.native
  unless actual == tape boundary && actual.length == 98 &&
      (w.native "%v74").val == 0 && (w.native "%v137").val == 2^248-1 &&
      (w.native "%v220").val == NativeRelationJson.littleEndianValue (List.range 31) &&
      w.native NativeSupply.current == one do
    throw <| IO.userError "wrong burnFrom private boundary values"

end OpenZeppelinPort.ConfidentialTokenBurnFrom.PrivateTape
