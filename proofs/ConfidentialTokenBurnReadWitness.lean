import proofs.ConfidentialTokenBurnProgram
import proofs.ConfidentialTokenBurnFromPrivateInputs

namespace OpenZeppelinPort.ConfidentialTokenBurn.ReadWitness

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step Holds)
open ConfidentialTokenBurnFrom.FullCircuit (pick lift)

/-- A successful read uses one key and one ciphertext for both the caller's
arguments and the stored record. The caller digest and supply belong to
other slices. The curve rows must still justify the two key coordinates. -/
def values (v : Reads.Values) : List (String × Scalar) :=
  [("%input_balanceC1X", v.a), ("%input_balanceC1Y", v.b),
   ("%input_balanceC2X", v.c), ("%input_balanceC2Y", v.d),
   ("%input_isInitialized", one), ("%input_registered", one),
   ("%input_senderKey_x", v.kx), ("%input_senderKey_y", v.ky),
   ("%input_oldBalance_c1x", v.a), ("%input_oldBalance_c1y", v.b),
   ("%input_oldBalance_c2x", v.c), ("%input_oldBalance_c2y", v.d),
   ("%v237", v.kx), ("%v238", v.ky),
   ("%v243", one), ("%v244", one), ("%v245", one), ("%v246", one),
   ("%v247", one), ("%v248", one), ("%v249", one), ("%v250", one), ("%v251", one)]

def names := (values ⟨zero,zero,zero,zero,zero,zero⟩).map Prod.fst

def install (v : Reads.Values) (base : Witness) : Witness :=
  {base with native := fun n => ((values v).lookup n).getD (base.native n)}

def Bound (v : Reads.Values) (w : Witness) : Prop :=
  ∀ n x, (n,x) ∈ values v → w.native n = x

variable {v : Reads.Values} {base w : Witness} {n : String}

theorem keys (v : Reads.Values) : (values v).map Prod.fst = names := by rfl

theorem installed (v : Reads.Values) (base : Witness) : Bound v (install v base) := by
  intro n x mem
  have nodup : ((values v).map Prod.fst).Nodup := by rw [keys]; decide +kernel
  simp only [install, ConfidentialTokenBurnFrom.PrivateInputs.lookup nodup mem, Option.getD_some]

theorem frame (outside : n ∉ names) : (install v base).native n = base.native n := by
  have missing : (values v).lookup n = none := by
    rw [List.lookup_eq_none_iff]
    intro a h
    have mem := List.mem_map_of_mem (f := Prod.fst) h
    rw [keys] at mem
    have ne : n ≠ a.1 := fun eq => outside (eq.symm ▸ mem)
    simp [ne]
  simp [install, missing]

theorem records (b : Bound v w) :
    ReadCircuit.supplied w.native = v ∧ ReadCircuit.stored w.native = v := by
  have wires : ∀ p ∈ values v, w.native p.1 = p.2 := fun p h => b _ _ h
  simp only [values, List.forall_mem_cons, List.not_mem_nil, false_implies] at wires
  obtain ⟨ax, ay, bx, by', _, _, kx, ky, sa, sb, sc, sd, x, y, _⟩ := wires
  simp only [ReadCircuit.supplied, ReadCircuit.stored, x, y, ax, ay, bx, by',
    kx, ky, sa, sb, sc, sd, and_self]

theorem public_order {account : List Nat} (b : Bound v w)
    (key : ConfidentialTokenBurnFrom.NativeEscrow.KeyAgreement w.native "accountId" account) :
    Circuit.publicNames.map w.native =
      ReadCircuit.publicTape account v (w.native "%input_oldSupply") := by
  obtain ⟨hi, lo⟩ := key
  change w.native "%input__noctium_bytes32_accountId_high" = _ at hi
  change w.native "%input__noctium_bytes32_accountId_low31" = _ at lo
  have init := b "%input_isInitialized" one (by simp [values])
  have reg := b "%input_registered" one (by simp [values])
  change [w.native "%input__noctium_bytes32_accountId_high",
    w.native "%input__noctium_bytes32_accountId_low31"] ++ (ReadCircuit.supplied w.native).balance ++
    [w.native "%input_isInitialized", w.native "%input_registered"] ++
    (ReadCircuit.stored w.native).keyFields ++ (ReadCircuit.stored w.native).balance ++
    [w.native "%input_oldSupply"] = _
  rw [hi, lo, init, reg, (records b).1, (records b).2]
  rfl

def rows : List Step := ReadCircuit.fragment.instructions.map lift
def indices := Circuit.readIndices

private theorem test {a b out x : Scalar} (ha : a = x) (hb : b = x) (h : out = one) :
    out = bit (decide (a = b)) := by simp [ha, hb, h, bit]

private theorem asserted {a : Scalar} (h : a = one) : a ≠ zero :=
  h.symm ▸ Ne.symm zero_ne_one

theorem constraints (b : Bound v w)
    (hi : (w.native "%input__noctium_bytes32_accountId_high").val < 2^8)
    (lo : (w.native "%input__noctium_bytes32_accountId_low31").val < 2^248)
    (ctx : EvalContext) (hash : Hash) :
    ∀ r ∈ rows, Holds ctx hash w r := by
  have wires : ∀ p ∈ values v, w.native p.1 = p.2 := fun p h => b _ _ h
  simp only [values, List.forall_mem_cons, List.not_mem_nil, false_implies] at wires
  obtain ⟨ax, ay, bx, by', init, reg, kx, ky, sa, sb, sc, sd, x, y,
    ia, ir, ikx, iky, ixa, iya, ixb, iyb, flag, _⟩ := wires
  simp only [rows, ReadCircuit.fragment, ConfidentialTokenBurnFrom.Arguments.emit, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, false_implies]
  refine ⟨trivial, hi, trivial, lo, trivial, trivial, trivial, trivial,
    trivial, Or.inr init, trivial, Or.inr reg, trivial, trivial, trivial, trivial, trivial, trivial,
    test init rfl ia, asserted ia, test reg rfl ir, asserted ir,
    test kx x ikx, asserted ikx, test ky y iky, asserted iky,
    test sa ax ixa, asserted ixa, test sb ay iya, asserted iya,
    test sc bx ixb, asserted ixb, test sd by' iyb, asserted iyb,
    Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl,
    Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl,
    Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl,
    ⟨Or.inr reg, ?_⟩, Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl,
    Or.inr rfl, Or.inr rfl, Or.inr rfl, fun _ => trivial⟩
  change w.native "%v251" = (if w.native "%input_registered" = one then one else zero)
  simp only [reg, ↓reduceIte]
  exact flag

#eval show IO Unit from do
  unless indices.eraseDups.length == 59 && decide (pick NativeProgram.expected indices = rows) do
    throw <| IO.userError "wrong direct burn read rows"

end OpenZeppelinPort.ConfidentialTokenBurn.ReadWitness
