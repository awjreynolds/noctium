import proofs.ConfidentialTokenBurnFromLedgerCounter

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.RecordInputs

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness ValidPoint)
open ConfidentialTokenMintCreditCompleteness (maskScalar)
open CallerWitness (Digests)
open PrivateInputs (Inputs)
open EpochWitness (Epoch)
open CounterSetup (Presence)

abbrev Pair := Scalar × Scalar

def point (p : Pair) := (p.1.val, p.2.val)

structure Record where
  ownerKey : Pair
  spenderKey : Pair
  s1 : Pair
  s2 : Pair
  o1 : Pair
  o2 : Pair
  memo : Pair
  masked : Scalar
  deriving DecidableEq

def Record.values (r : Record) :=
  [r.s1.1,r.s1.2,r.s2.1,r.s2.2,r.o1.1,r.o1.2,r.o2.1,r.o2.2,r.memo.1,r.memo.2,r.masked]

def Good (ctx : EvalContext) (p : Pair) : Prop :=
  ctx.jubjub.fromCoordinates p.1.val p.2.val = .ok (point p) ∧ ValidPoint ctx (point p)

structure Ready (ctx : EvalContext) (d : Digests) (r : Record) : Prop where
  ownerKey : Good ctx r.ownerKey
  s1 : Good ctx r.s1
  s2 : Good ctx r.s2
  o1 : Good ctx r.o1
  o2 : Good ctx r.o2
  key : ctx.jubjub.mulGenerator (maskScalar d.opening).val = .ok (point r.spenderKey)
  valid : ValidPoint ctx (point r.spenderKey)

def fields (r : Record) : List (String × Scalar) :=
  [("%input_ownerPk_x", r.ownerKey.1),
   ("%v1", r.ownerKey.1),
   ("%input_ownerPk_y", r.ownerKey.2),
   ("%v2", r.ownerKey.2),
   ("%input_spenderC1_x", r.s1.1),
   ("%v4", r.s1.1),
   ("%input_spenderC1_y", r.s1.2),
   ("%v5", r.s1.2),
   ("%input_spenderC2_x", r.s2.1),
   ("%v7", r.s2.1),
   ("%input_spenderC2_y", r.s2.2),
   ("%v8", r.s2.2),
   ("%input_ownerC1_x", r.o1.1),
   ("%v10", r.o1.1),
   ("%input_ownerC1_y", r.o1.2),
   ("%v11", r.o1.2),
   ("%input_ownerC2_x", r.o2.1),
   ("%v13", r.o2.1),
   ("%input_ownerC2_y", r.o2.2),
   ("%v14", r.o2.2),
   ("%input_storedSpenderKey_x", r.spenderKey.1),
   ("%input_storedSpenderKey_y", r.spenderKey.2),
   ("%input_storedOwnerKey_x", r.ownerKey.1),
   ("%input_storedOwnerKey_y", r.ownerKey.2),
   ("%v264", r.spenderKey.1),
   ("%v265", r.spenderKey.2),
   ("%input_oldEscrow_spenderCtC1X", r.s1.1),
   ("%input_oldEscrow_spenderCtC1Y", r.s1.2),
   ("%input_oldEscrow_spenderCtC2X", r.s2.1),
   ("%input_oldEscrow_spenderCtC2Y", r.s2.2),
   ("%input_oldEscrow_ownerCtC1X", r.o1.1),
   ("%input_oldEscrow_ownerCtC1Y", r.o1.2),
   ("%input_oldEscrow_ownerCtC2X", r.o2.1),
   ("%input_oldEscrow_ownerCtC2Y", r.o2.2),
   ("%input_oldEscrow_ownerMemoEphemeralX", r.memo.1),
   ("%input_oldEscrow_ownerMemoEphemeralY", r.memo.2),
   ("%input_oldEscrow_ownerMemoAmount", r.masked),
   ("%input_isInitialized", one),
   ("%input_ownerRegistered", one),
   ("%input_spenderRegistered", one),
   ("%input_ownerEscrowPresent", one),
   ("%input_escrowPresent", one),
   ("%v277", one),
   ("%v278", one),
   ("%v279", one),
   ("%v280", one),
   ("%v281", one),
   ("%v282", one),
   ("%v283", one),
   ("%v284", one),
   ("%v285", one),
   ("%v286", one),
   ("%v287", one),
   ("%v288", one),
   ("%v289", one),
   ("%v290", one),
   ("%v291", one),
   ("%v292", one),
   ("%v293", one),
   ("%v295", one),
   ("%v296", one),
   ("%v297", one),
   ("%v298", one)]

def points (r : Record) :=
  [("%v0", point r.ownerKey),
   ("%v3", point r.s1),
   ("%v6", point r.s2),
   ("%v9", point r.o1),
   ("%v12", point r.o2),
   ("%v142", point r.spenderKey)]

def names := (fields ⟨(zero,zero),(zero,zero),(zero,zero),(zero,zero),
  (zero,zero),(zero,zero),(zero,zero),zero⟩).map Prod.fst

def install (r : Record) (base : Witness) : Witness :=
  {base with
    native := fun n => ((fields r).lookup n).getD (base.native n)
    point := fun n => ((points r).lookup n).getD (base.point n)}

def build (i : Inputs) (s : DebitWitness.Amount) (d : Digests) (req seen : Epoch)
    (p : Presence) (owner : List Nat) (r : Record) (base : Witness) :=
  CounterSetup.build i s d req seen p owner (install r base)

structure Bound (r : Record) (w : Witness) : Prop where
  native : ∀ item ∈ fields r, w.native item.1 = item.2
  pointsAt : ∀ item ∈ points r, w.point item.1 = item.2

set_option maxHeartbeats 2000000 in
theorem built (i : Inputs) (s : DebitWitness.Amount) (d : Digests) (req seen : Epoch)
    (p : Presence) (owner : List Nat) (r : Record) (base : Witness)
    (disjoint : ∀ n ∈ names, n ∉ PrivateInputs.nativeNames) :
    Bound r (build i s d req seen p owner r base) := by
  constructor
  · intro e mem
    have inside : e.1 ∈ names :=
      (show e.1 ∈ (fields r).map Prod.fst from List.mem_map_of_mem mem)
    unfold build CounterSetup.build EpochWitness.build CallerWitness.build DebitWitness.build
    rw [PrivateInputs.frame (disjoint _ inside)]
    simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro e mem
    simp only [points, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end OpenZeppelinPort.ConfidentialTokenBurnFrom.RecordInputs
