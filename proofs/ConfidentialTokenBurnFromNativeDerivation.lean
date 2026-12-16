import proofs.ConfidentialTokenBurnFromNativeBytes

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeDerivation

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness preimage littleEndian digest_roundtrip ValidDigest)
open ConfidentialTokenMintNativeMemo (low31 pack_le)
open ConfidentialTokenMintNativeSeed (prepend_atom)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)
open NativeRecord (selected)
open NativeOpening (wire)
open NativeBytes (seed secret)

def oh := "%input__noctium_bytes32_fromAddress_high"
def ol := "%input__noctium_bytes32_fromAddress_low31"
def sh := "%input__noctium_bytes32_spenderId_high"
def sl := "%input__noctium_bytes32_spenderId_low31"

def address (w : Witness) (hi lo : String) :=
  littleEndian (w.native lo).val 31 ++ [(w.native hi).val]

def domain (s : String) := s.toList.map Char.toNat ++ List.replicate (32 - s.length) 0
def skTag := scalar 42794848185514209306581125008230991832294434173054021
def spenderTag := scalar 653086071933458740890944862749594246086517944435
def ownerTag := scalar 9965315950501456513806742160829183059914867
def memoTag := scalar 148112325078485013450584693654543495283

def identityRows : List Step :=
  [.shared (.persistentHash [.bytes32] [.reference (NativeBytes.identity.byteName 31),
     .reference "%v74"] "%v75"),
   .shared (.bytesIntoNatives "%v75" "%v76" "%v77"),
   .shared (.scalar (.testEq (.reference sh) (.reference "%v77") "%v143")),
   .shared (.scalar (.testEq (.reference sl) (.reference "%v76") "%v144")),
   .shared (.scalar (.select (.reference "%v143") (.reference "%v144") (.immediate zero) "%v145")),
   .shared (.scalar (.testEq (.reference "%v145") (.immediate one) "%v146")),
   .shared (.scalar (.assert (.reference "%v146")))]

def secretRows : List Step :=
  [.shared (.persistentHash [.bytes32, .bytes32] [.immediate zero, .immediate skTag,
     .reference (secret.byteName 31), .reference "%v137"] "%v138"),
   .shared (.bytesIntoNatives "%v138" "%v139" "%v140"),
   .shared (.scalarFromNative (.reference "%v139") "%v141")]

def binding : List Step :=
  [.shared (.scalar (.bits (.reference oh) 8)), .shared (.scalar (.bits (.reference ol) 248)),
   .shared (.scalar (.bits (.reference sh) 8)), .shared (.scalar (.bits (.reference sl) 248)),
   .toBytes "%input_spendEpoch" "%v158", .shared (.bytesIntoNatives "%v158" "%v159" "%v160")]

def deriveRows (tag : Scalar) (i : Nat) : List Step :=
  [.shared (.persistentHash [.bytes32, .bytes32, .bytes32, .bytes32, .bytes32]
    [.reference (seed.byteName 31), .reference "%v220", .immediate zero, .immediate tag,
     .reference oh, .reference ol, .reference sh, .reference sl, .reference "%v160", .reference "%v159"]
     (wire i)),
   .shared (.bytesIntoNatives (wire i) (wire (i+1)) (wire (i+2))),
   .shared (.scalarFromNative (.reference (wire (i+1))) (wire (i+3)))]

abbrev Layout (steps : List Step) : Prop :=
  FullCircuit.pick steps ([296,297] ++ List.range' 362 5) = identityRows ∧
  FullCircuit.pick steps (List.range' 358 3) = secretRows ∧
  FullCircuit.pick steps [1,3,5,7,381,382] = binding ∧
  FullCircuit.pick steps (List.range' 443 3) = deriveRows spenderTag 221 ∧
  FullCircuit.pick steps (List.range' 446 3) = deriveRows ownerTag 225 ∧
  FullCircuit.pick steps (List.range' 449 3) = deriveRows memoTag 229

variable {ctx : EvalContext} {hash : Hash} {w : Witness}
  {steps : List Step} {streams : InputStreams}

theorem caller (bytes : NativeBytes.Layout steps) (layout : Layout steps)
    (sat : FullCircuit.Satisfies ctx hash steps w streams) :
    ctx.persistentHash32 (NativeBytes.identity.bytes w) = .ok (address w sh sl) := by
  have h := selected sat layout.1
  simp only [identityRows, List.forall_mem_cons, List.not_mem_nil, false_implies] at h
  obtain ⟨⟨bs, pre, hashed, _⟩, ⟨_, _, _, packed⟩, a, b, ⟨_, sel⟩, test, final, _⟩ := h
  have eq := test_eq_assert_sound (w.native "%v145") one (w.native "%v146") test final
  simp only [Relation.Holds, ConfidentialTokenMintNativeMeaning.Holds, Instruction.Holds,
    Operand.read] at a b
  simp only [Operand.read, eq, a, b, bit] at sel
  have hi : w.native sh = w.native "%v77" := by
    apply Classical.byContradiction
    intro bad
    simp [bad, zero_ne_one, Ne.symm zero_ne_one] at sel
  have lo : w.native sl = w.native "%v76" := by
    apply Classical.byContradiction
    intro bad
    simp [hi, bad, Ne.symm zero_ne_one] at sel
  have input := Option.some.inj (pre.symm.trans (NativeBytes.Block.packed bytes.1 sat))
  rw [input, packed] at hashed
  rw [address, hi, lo]
  exact hashed

def Derived (ctx : EvalContext) (w : Witness) (input : List Nat) (i : Nat) : Prop :=
  ctx.persistentHash32 input = .ok (w.digest (wire i)) ∧ ValidDigest (w.digest (wire i)) ∧
    (w.exponent (wire (i+3))).val = low31 (w.digest (wire i)) % Jubjub.scalarOrder

private theorem low_limb {src lo hi : String}
    (h : ConfidentialTokenMintNativeMeaning.Holds ctx hash w (.bytesIntoNatives src lo hi)) :
    (w.native lo).val = low31 (w.digest src) := by
  obtain ⟨_, small, _, limbs⟩ := h
  obtain ⟨value, len⟩ := pack_le (w.native lo).val 31 small
  rw [low31, limbs, List.take_left' len, value]

theorem opening_secret (bytes : NativeBytes.Layout steps) (layout : Layout steps)
    (sat : FullCircuit.Satisfies ctx hash steps w streams) :
    Derived ctx w (domain "ElGamal:secretToScalar" ++ secret.bytes w) 138 := by
  have h := selected sat layout.2.1
  simp only [secretRows, List.forall_mem_cons, List.not_mem_nil, false_implies] at h
  obtain ⟨⟨bs, pre, hashed, valid⟩, packed, cast, _⟩ := h
  have tag : preimage [.bytes32] [zero, skTag] = some (domain "ElGamal:secretToScalar") := by rfl
  have eq := Option.some.inj (pre.symm.trans (prepend_atom tag (NativeBytes.Block.packed bytes.2.1 sat)))
  rw [eq] at hashed
  refine ⟨hashed, valid, ?_⟩
  change (w.exponent "%v141").val = low31 (w.digest "%v138") % Jubjub.scalarOrder
  rw [← low_limb (ctx := ctx) (hash := hash) packed]
  exact cast

def input (w : Witness) (label : String) :=
  seed.bytes w ++ (domain label ++ (address w oh ol ++ (address w sh sl ++
    littleEndian (w.native "%input_spendEpoch").val 32)))

theorem randomizer (bytes : NativeBytes.Layout steps) (layout : Layout steps)
    (sat : FullCircuit.Satisfies ctx hash steps w streams)
    {tag : Scalar} {i : Nat} {offset : Nat} {label : String}
    (atRows : FullCircuit.pick steps (List.range' offset 3) = deriveRows tag i)
    (padded : preimage [.bytes32] [zero, tag] = some (domain label)) :
    Derived ctx w (input w label) i := by
  have keys := selected sat layout.2.2.1
  simp only [binding, List.forall_mem_cons, List.not_mem_nil, false_implies] at keys
  obtain ⟨a,b,c,d,epoch,limbs,_⟩ := keys
  have owner : preimage [.bytes32] [w.native oh, w.native ol] = some (address w oh ol) := by
    have bounds : (w.native oh).val < 256 ∧ (w.native ol).val < 2 ^ 248 := ⟨a,b⟩
    simp [preimage, bounds, address]
  have spender : preimage [.bytes32] [w.native sh, w.native sl] = some (address w sh sl) := by
    have bounds : (w.native sh).val < 256 ∧ (w.native sl).val < 2 ^ 248 := ⟨c,d⟩
    simp [preimage, bounds, address]
  have e := digest_roundtrip (ctx := ctx) (hash := hash) limbs
  change w.digest "%v158" = littleEndian (w.native "%input_spendEpoch").val 32 at epoch
  rw [epoch] at e
  have h := selected sat atRows
  simp only [deriveRows, List.forall_mem_cons, List.not_mem_nil, false_implies] at h
  obtain ⟨⟨bs, pre, hashed, valid⟩, packed, cast, _⟩ := h
  have eq := Option.some.inj (pre.symm.trans (prepend_atom (NativeBytes.Block.packed bytes.2.2 sat)
    (prepend_atom padded (prepend_atom owner (prepend_atom spender e)))))
  rw [eq] at hashed
  refine ⟨hashed, valid, ?_⟩
  rw [← low_limb (ctx := ctx) (hash := hash) packed]
  exact cast

theorem randomizers (bytes : NativeBytes.Layout steps) (layout : Layout steps)
    (sat : FullCircuit.Satisfies ctx hash steps w streams) :
    Derived ctx w (input w "spend_escrow_spender") 221 ∧
    Derived ctx w (input w "spend_escrow_owner") 225 ∧
    Derived ctx w (input w "spend_owner_memo") 229 := by
  obtain ⟨a, b, c⟩ := layout.2.2.2
  exact ⟨randomizer bytes layout sat a (by rfl),
    randomizer bytes layout sat b (by rfl),
    randomizer bytes layout sat c (by rfl)⟩

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  match Relation.decodeBytes bytes with
  | .ok steps => decide (NativeBytes.Checked steps ∧ Layout steps)
  | .error _ => Bool.false

theorem check_sound {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true) :
    ∃ steps, Relation.decodeBytes bytes = .ok steps ∧ NativeBytes.Checked steps ∧ Layout steps := by
  unfold check at checked
  split at checked
  · exact ⟨_, by assumption, of_decide_eq_true checked⟩
  · contradiction

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.zkir"
  let bytes := (← IO.FS.readBinFile file).data.toList
  unless check bytes do throw <| IO.userError "wrong burnFrom derivation layout"
  let json ← IO.ofExcept (ArtifactBytes.parseWithLimit (96 * 1024) bytes)
  let root ← IO.ofExcept json.getObj?
  let body ← IO.ofExcept (NativeRelationJson.arrayField json "instructions")
  for (i, key, v) in [(362, "b", "%v76"), (364, "b", "0x01"), (360, "native", "%v140"),
      (381, "input", NativeSupply.debit), (445, "native", "%v223"), (448, "native", "%v222"),
      (451, "native", "%v226")] do
    let some row := body[i]? | throw <| IO.userError "missing derivation target"
    let obj ← IO.ofExcept row.getObj?
    let changed := body.set! i (.obj (obj.insert key (.str v)))
    let decoded ← IO.ofExcept (Relation.decode (.obj (root.insert "instructions" (.arr changed))))
    unless decide (NativeBytes.Checked decoded) do throw <| IO.userError "mutation altered a prior layout"
    if decide (Layout decoded) then throw <| IO.userError s!"accepted derivation drift at {i}"

end OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeDerivation
