import Noctium.Zkir.Meaning
import proofs.ConfidentialTokenBurnFromRelation

/-! The token translation keeps the scalar hash for every arity. For three operands
the row resolver instead uses Poseidon. Agreement there requires the scalar hash
and the context to agree on ordered triples. -/
namespace OpenZeppelinPort.ZkirMeaningAgreement

open Noctium Verification.NativeRelation
open Zkir (Constraint Witness)

def scalar : Instruction → Option Constraint
  | .input visibility dst => some (.input visibility none dst)
  | .boolean a => some (.boolean a)
  | .bits a width => some (.bits a width)
  | .lessThan a b width dst => some (.lessThan a b width dst)
  | .add a b dst => some (.add a b dst)
  | .mul a b dst => some (.mul a b dst)
  | .neg a dst => some (.neg a dst)
  | .equal a b => some (.equal a b)
  | .testEq a b dst => some (.testEq a b dst)
  | .not _ _ => none
  | .select c a b dst => some (.select c a b dst)
  | .hash inputs dst => some (.transientHash inputs dst)
  | .assert a => some (.assert a)
  | .impact guard inputs => some (.impact guard inputs)
  | .output values => some (.output values)

def mint : ConfidentialTokenMintRelation.Row → Option Constraint
  | .scalar row => scalar row
  | .guardedImpact guard inputs => some (.impact (.reference guard) inputs)
  | .fromCoordinates x y dst => some (.fromCoordinates x y dst)
  | .intoCoordinates point x y => some (.intoCoordinates point x y)
  | .scalarFromNative a dst => some (.scalarFromNative a dst)
  | .mulGenerator k dst => some (.mulGenerator k dst)
  | .pointMul point k dst => some (.pointMul point k dst)
  | .pointAdd a b dst => some (.pointAdd a b dst)
  | .persistentHash alignment inputs dst => some (.persistentHash alignment inputs dst)
  | .bytesIntoNatives bytes low high => some (.bytesIntoNatives bytes low high)
  | .encode k dst => some (.encode k dst)

def burn : ConfidentialTokenBurnFrom.Relation.Step → Option Constraint
  | .shared row => mint row
  | .pointNeg a dst => some (.pointNeg a dst)
  | .pointTest a b dst => some (.pointTest a b dst)
  | .toBytes a dst => some (.toBytes a dst)

theorem holds_agrees (ctx : EvalContext) (hash : Hash) (w : Witness)
    {row : ConfidentialTokenBurnFrom.Relation.Step} {constraint : Constraint}
    (same : burn row = some constraint) :
    ConfidentialTokenBurnFrom.Relation.Holds ctx hash w row ↔ constraint.Holds ctx hash w := by
  cases row <;> try rename_i row
  case shared => cases row <;> (try rename_i row; cases row) <;> cases same <;> exact Iff.rfl
  all_goals cases same; exact Iff.rfl

theorem poseidon_agrees {ctx : EvalContext} {hash : Hash} (law : HashAgreement ctx hash)
    (w : Witness) (domain a b : Operand) (dst : String) :
    (Instruction.hash [domain, a, b] dst).Holds hash w.native ↔
      (Constraint.poseidon domain a b dst).Holds ctx hash w := by
  have same := law.calls (domain.read w.native) (a.read w.native) (b.read w.native)
  change w.native dst = hash [domain.read w.native, a.read w.native, b.read w.native] ↔
    ctx.poseidon2 _ _ _ = _
  rw [same]
  constructor
  · intro h; rw [h]
  · intro h; exact (Fin.ext (Except.ok.inj h)).symm

theorem negation_agrees (hash : Hash) (ctx : EvalContext) (w : Witness) (a : Operand)
    (dst : String) :
    (Instruction.not a dst).Holds hash w.native ↔
      (Constraint.select a (.immediate zero) (.immediate one) dst).Holds ctx hash w := by
  have apart := zero_ne_one
  refine and_congr_right fun bit => ?_
  change _ ↔ w.native dst = if a.read w.native = one then zero else one
  rcases bit with eq | eq <;> simp only [eq, apart, apart.symm, ↓reduceIte]

end OpenZeppelinPort.ZkirMeaningAgreement
