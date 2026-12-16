import proofs.ConfidentialTokenBurnProgram

namespace OpenZeppelinPort.ConfidentialTokenBurn.GuardWitness

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness ValidPoint)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step Holds)
open ConfidentialTokenBurnFrom.FullCircuit (pick)

abbrev Exponent := Fin Jubjub.scalarOrder

def values (r : Exponent) : List (String × Scalar) :=
  [("%v7", zero), ("%v8", one), ("%v221", zero), ("%v222", one),
   ("%v223", one), ("%v224", scalar r.val), ("%v225", zero),
   ("%v226", one), ("%v227", one)]

def install (key : Nat × Nat) (r : Exponent) (base : Witness) : Witness :=
  {base with
    native := fun n => ((values r).lookup n).getD (base.native n)
    point := fun n => if n = "%v6" then (0,1) else if n = "%v136" then key else base.point n}

structure Ready (ctx : EvalContext) (k r : Exponent) (key : Nat × Nat) : Prop where
  identity : ctx.jubjub.fromCoordinates 0 1 = .ok (0,1)
  validIdentity : ValidPoint ctx (0,1)
  generated : ctx.jubjub.mulGenerator k.val = .ok key
  validKey : ValidPoint ctx key
  distinct : key ≠ (0,1)
  nonzero : r.val ≠ 0

structure Bound (key : Nat × Nat) (r : Exponent) (w : Witness) : Prop where
  wires : ∀ n v, (n,v) ∈ values r → w.native n = v
  identity : w.point "%v6" = (0,1)
  generated : w.point "%v136" = key

variable {ctx : EvalContext} {key : Nat × Nat} {k r : Exponent} {w : Witness}

theorem installed (key : Nat × Nat) (r : Exponent) (base : Witness) :
    Bound key r (install key r base) := by
  refine ⟨?_, rfl, rfl⟩
  intro n v h
  simp only [values, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> rfl

def indices := [341] ++ List.range' 212 4 ++ List.range' 427 9
def rows : List Step := .shared (.mulGenerator "%v135" "%v136") :: Guards.rows

theorem constraints (ready : Ready ctx k r key) (b : Bound key r w)
    (sk : w.exponent "%v135" = k) (random : w.exponent "%v204" = r) (hash : Hash) :
    ∀ row ∈ rows, Holds ctx hash w row := by
  have z : scalar r.val ≠ zero := by
    intro eq
    apply ready.nonzero
    rw [← scalar_no_wrap r.val (Nat.lt_trans r.isLt (by decide)), eq]
    rfl
  simp only [rows, Guards.rows, List.forall_mem_cons, List.not_mem_nil, false_implies,
    Holds, ConfidentialTokenMintNativeMeaning.Holds, Instruction.Holds, Operand.read,
    b.identity, b.generated, sk, random]
  have x := b.wires "%v7" zero (by simp [values])
  have y := b.wires "%v8" one (by simp [values])
  have p := b.wires "%v221" zero (by simp [values])
  have q := b.wires "%v222" one (by simp [values])
  have s := b.wires "%v223" one (by simp [values])
  have t := b.wires "%v224" (scalar r.val) (by simp [values])
  have u := b.wires "%v225" zero (by simp [values])
  have v := b.wires "%v226" one (by simp [values])
  have f := b.wires "%v227" one (by simp [values])
  simp only [x,y,p,q,s,t,u,v,f]
  simp [ready.generated, ready.validKey, ready.validIdentity, ready.distinct,
    z, bit, Ne.symm zero_ne_one, scalar_no_wrap r.val (Nat.lt_trans r.isLt (by decide))]
  exact ⟨⟨⟨rfl,rfl⟩, ready.identity⟩, rfl, rfl⟩

#eval show IO Unit from do
  unless decide (pick NativeProgram.expected indices = rows) do
    throw <| IO.userError "wrong direct burn key and guard rows"

end OpenZeppelinPort.ConfidentialTokenBurn.GuardWitness
