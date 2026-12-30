import Noctium.Semantics.Values
import Noctium.Zkir.Constraint

/-! What the pinned ZKIR requires of a witness, one constraint at a time.

`Holds` is the constraint that a circuit enforces. Hash and curve results come from the oracles of
the context, and an oracle that fails refuses the row. The guard of an input constrains nothing.

`Tested` is what the pinned VM tests although `Holds` does not require it. The circuit bounds the
operands of a comparison to an even number of bits, at least four, and the VM to the exact number.
The VM also stops on an assertion of a value other than zero or one, and on a conditional input
with such a guard.

`preimage` gives the hashed bytes. Those of a Bytes32 atom are its low 31 bytes, then its high byte.
Its operands stand in the opposite order. A limb out of range has no preimage. -/

namespace Noctium.Zkir

open Verification.NativeRelation

structure Witness where
  native : Assignment
  point : String → Nat × Nat
  exponent : String → Fin Jubjub.scalarOrder
  digest : String → List Nat

def littleEndian (n : Nat) : Nat → List Nat
  | 0 => []
  | width + 1 => n % 256 :: littleEndian (n / 256) width

def preimage : List HashAtom → List Scalar → Option (List Nat)
  | [], [] => some []
  | .field :: rest, value :: more =>
    (preimage rest more).map (littleEndian value.val 32 ++ ·)
  | .bytes32 :: rest, hi :: lo :: more =>
    if hi.val < 256 ∧ lo.val < 2 ^ 248 then
      (preimage rest more).map ((littleEndian lo.val 31 ++ [hi.val]) ++ ·)
    else none
  | _, _ => none

def ValidPoint (ctx : EvalContext) (p : Nat × Nat) : Prop :=
  p.1 < Field.modulus ∧ p.2 < Field.modulus ∧ ctx.jubjub.pointValid p = .ok ()

def ValidDigest (bytes : List Nat) : Prop :=
  bytes.length = 32 ∧ ∀ b ∈ bytes, b < 256

def Constraint.Holds (ctx : EvalContext) (hash : Hash) (w : Witness) : Constraint → Prop
  | .input .. | .output _ => True
  | .boolean a => a.read w.native = zero ∨ a.read w.native = one
  | .bits a width => (a.read w.native).val < 2 ^ width
  | .lessThan a b width dst =>
    ((a.read w.native).val < 2 ^ comparisonBits width ∧
        (b.read w.native).val < 2 ^ comparisonBits width) ∧
      w.native dst = bit (decide ((a.read w.native).val < (b.read w.native).val))
  | .add a b dst => w.native dst = scalar ((a.read w.native).val + (b.read w.native).val)
  | .mul a b dst => w.native dst = scalar ((a.read w.native).val * (b.read w.native).val)
  | .neg a dst => w.native dst = scalar (Field.modulus - (a.read w.native).val)
  | .equal a b => a.read w.native = b.read w.native
  | .testEq a b dst => w.native dst = bit (decide (a.read w.native = b.read w.native))
  | .select c a b dst =>
    (c.read w.native = zero ∨ c.read w.native = one) ∧
      w.native dst = if c.read w.native = one then a.read w.native else b.read w.native
  | .assert a => a.read w.native ≠ zero
  | .impact guard _ => guard.read w.native = zero ∨ guard.read w.native = one
  | .fromCoordinates x y dst =>
    let a := (x.read w.native).val
    let b := (y.read w.native).val
    w.point dst = (a, b) ∧ ctx.jubjub.fromCoordinates a b = .ok (w.point dst) ∧
      ValidPoint ctx (w.point dst)
  | .intoCoordinates p x y =>
    ValidPoint ctx (w.point p) ∧ ((w.native x).val, (w.native y).val) = w.point p
  | .scalarFromNative a dst =>
    (w.exponent dst).val = (a.read w.native).val % Jubjub.scalarOrder
  | .mulGenerator k dst =>
    ctx.jubjub.mulGenerator (w.exponent k).val = .ok (w.point dst) ∧ ValidPoint ctx (w.point dst)
  | .pointMul p k dst =>
    ValidPoint ctx (w.point p) ∧
      ctx.jubjub.mul (w.point p) (w.exponent k).val = .ok (w.point dst) ∧
      ValidPoint ctx (w.point dst)
  | .pointAdd a b dst =>
    ValidPoint ctx (w.point a) ∧ ValidPoint ctx (w.point b) ∧
      ctx.jubjub.add (w.point a) (w.point b) = .ok (w.point dst) ∧ ValidPoint ctx (w.point dst)
  | .pointNeg a dst =>
    ValidPoint ctx (w.point a) ∧ ctx.jubjub.neg (w.point a) = .ok (w.point dst) ∧
      ValidPoint ctx (w.point dst)
  | .pointTest a b dst =>
    ValidPoint ctx (w.point a) ∧ ValidPoint ctx (w.point b) ∧
      w.native dst = bit (decide (w.point a = w.point b))
  | .poseidon domain a b dst =>
    ctx.poseidon2 (domain.read w.native).val (a.read w.native).val (b.read w.native).val =
      .ok (w.native dst).val
  | .transientHash inputs dst => w.native dst = hash (inputs.map (·.read w.native))
  | .persistentHash alignment inputs dst =>
    ∃ bytes, preimage alignment (inputs.map (·.read w.native)) = some bytes ∧
      ctx.persistentHash32 bytes = .ok (w.digest dst) ∧ ValidDigest (w.digest dst)
  | .bytesIntoNatives bytes lo hi =>
    ValidDigest (w.digest bytes) ∧ (w.native lo).val < 2 ^ 248 ∧ (w.native hi).val < 256 ∧
      w.digest bytes = littleEndian (w.native lo).val 31 ++ [(w.native hi).val]
  | .toBytes a dst => w.digest dst = littleEndian (w.native a).val 32
  | .encode k dst => (w.native dst).val = (w.exponent k).val

def Constraint.Tested (w : Witness) : Constraint → Prop
  | .lessThan a b width _ =>
    (a.read w.native).val < 2 ^ width ∧ (b.read w.native).val < 2 ^ width
  | .assert a => a.read w.native = zero ∨ a.read w.native = one
  | .input _ (some guard) _ => w.native guard = zero ∨ w.native guard = one
  | _ => True

end Noctium.Zkir
