import proofs.ConfidentialTokenMintImpactMachine

/- Finite synthetic observations from the native Midnight primitives.
Unknown queries, noncanonical coordinates and conflicting answers fail. -/
namespace BurnOracle

open Lean (Json fromJson?)
open Noctium Noctium.Verification OpenZeppelinPort

abbrev Point := Nat × Nat
abbrev Check := Except String

def demand (ok : _root_.Bool) (msg : String) : Check Unit := do
  unless ok do throw msg

def field (j : Json) : Check Nat := do
  let text ← j.getStr?
  let some n := text.toNat? | throw "expected decimal field"
  demand (toString n == text && n < Field.modulus) "noncanonical field"
  return n

def point (j : Json) : Check Point := do
  let [x,y] := (← j.getArr?).toList | throw "expected coordinates"
  return (← field x, ← field y)

def octets (j : Json) : Check (List Nat) := do
  let bs ← fromJson? (α := List Nat) j
  demand (ConfidentialTokenMintImpactMachine.byteKey bs) "expected 32 bytes"
  return bs

def table {α β : Type} [BEq α] [BEq β] (raw : Json) (name : String)
    (parse : List Json → Check (α × β)) : Check (α → Check β) := do
  let mut entries : List (α × β) := []
  for row in (← (← raw.getObjVal? name).getArr?) do
    let (k,v) ← parse (← row.getArr?).toList
    match entries.lookup k with
    | none => entries := (k,v) :: entries
    | some prev => demand (prev == v) s!"inconsistent {name} result"
  demand (!entries.isEmpty) s!"empty {name} table"
  return fun key =>
    match entries.lookup key with
    | some v => .ok v
    | none => .error s!"missing native {name} call"

def context (j : Json) : Check EvalContext := do
  let points ← (← (← j.getObjVal? "points").getArr?).toList.mapM point
  let valid := fun p => demand (points.contains p) "unobserved point"
  let known := fun raw => do
    let p ← point raw
    valid p
    return p
  let hashes ← table j "hashes" fun row => do
    let [input,result] := row | throw "invalid hash row"
    let bs ← fromJson? (α := List Nat) input
    demand (bs.all (· < 256)) "invalid hash input"
    return (bs, ← octets result)
  let gen ← table j "generator" fun row => do
    let [n,p] := row | throw "invalid generator row"
    return (← field n, ← known p)
  let mul ← table j "mul" fun row => do
    let [p,n,q] := row | throw "invalid multiply row"
    return ((← known p, ← field n), ← known q)
  let add ← table j "add" fun row => do
    let [p,q,r] := row | throw "invalid add row"
    return ((← known p, ← known q), ← known r)
  let neg ← table j "neg" fun row => do
    let [p,q] := row | throw "invalid negation row"
    return (← known p, ← known q)
  let oracle : JubjubOracle := {
    pointValid := valid
    fromCoordinates := fun x y => do valid (x,y); return (x,y)
    mulGenerator := gen
    mul := fun p n => mul (p,n)
    add := fun p q => add (p,q)
    neg := neg }
  return {
    modulus := Field.modulus
    poseidon2 := fun _ _ _ => .error "unexpected Poseidon call"
    jubjub := oracle
    persistentHash32 := hashes }

end BurnOracle
