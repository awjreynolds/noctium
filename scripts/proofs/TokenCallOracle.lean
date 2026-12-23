import proofs.ConfidentialTokenNativeExact

/- A complete evaluation context for the token calls. SHA-256 and the Jubjub group law are
computed here, so no native answer enters the source run. The native fixture supplies only
the generator, and every later comparison checks it. -/
namespace TokenCallOracle

open Noctium OpenZeppelinPort

private def p := Field.modulus

/-- Equal to `-(10240 / 10241)`. `Jubjub.pointValid` checks each point on the same curve. -/
private def d := 0x2a9318e74bfa2b48f5fd9207e6bd7fd4292d7f6d37579d2601065fd6d6343eb1

private structure Extended where
  x : Nat
  y : Nat
  z : Nat
  t : Nat

private def extend (a : Nat × Nat) : Extended := ⟨a.1, a.2, 1, a.1 * a.2 % p⟩

private def sum (a b : Extended) : Extended :=
  let e := (a.x * b.y + a.y * b.x) % p
  let h := (a.y * b.y + a.x * b.x) % p
  let c := d * (a.t * b.t % p) % p
  let z := a.z * b.z % p
  let f := (z + p - c) % p
  let g := (z + c) % p
  ⟨e * f % p, g * h % p, f * g % p, e * h % p⟩

private def power (base exponent : Nat) : Nat := Id.run do
  let mut result := 1
  let mut square := base
  for i in [0:256] do
    if exponent.testBit i then result := result * square % p
    square := square * square % p
  return result

private def affine (a : Extended) : Nat × Nat :=
  let inverse := power a.z (p - 2)
  (a.x * inverse % p, a.y * inverse % p)

private def times (a : Nat × Nat) (n : Nat) : Nat × Nat := Id.run do
  let mut result := extend (0, 1)
  let mut double := extend a
  for i in [0:256] do
    if n.testBit i then result := sum result double
    double := sum double double
  return affine result

def oracle (generator : Nat × Nat) : JubjubOracle where
  pointValid a := if Jubjub.pointValid a.1 a.2 then .ok () else .error "invalid point"
  fromCoordinates x y := if Jubjub.pointValid x y then .ok (x, y) else .error "invalid point"
  mulGenerator n := .ok (times generator n)
  mul a n := .ok (times a n)
  add a b := .ok (affine (sum (extend a) (extend b)))
  neg a := .ok ((p - a.1) % p, a.2)

def context (generator : Nat × Nat) : EvalContext where
  modulus := Field.modulus
  poseidon2 _ _ _ := .error "unexpected Poseidon call"
  jubjub := oracle generator
  persistentHash32 input :=
    .ok ((EntryPointHash.sha256Bytes ⟨(input.map UInt8.ofNat).toArray⟩).map UInt8.toNat)

/-- The two context premises of the equivalence hold here. -/
theorem lawful (generator : Nat × Nat) : (context generator).modulus = Field.modulus ∧
    ConfidentialTokenNative.Coordinates (context generator) := by
  refine ⟨rfl, fun {x y q} found => ?_⟩
  change (if Jubjub.pointValid x y then Except.ok (x, y) else .error "invalid point") = .ok q
    at found
  split at found <;> cases found
  rfl

end TokenCallOracle
