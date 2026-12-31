import Noctium.Backend.NativeMeaning
import Lean.Elab.Command

/-! The compiled `Term.equal`, `Term.dagStats` and `Term.boundsCovered` are faster replacements of
their definitions, which no proof covers. Compare them with independent versions on random terms. -/

open Noctium.Backend.Native

/-- Structural equality without the replaced `BEq Term`. -/
private partial def plain : Term → Term → Bool
  | .constant a, .constant b => a == b
  | .input a, .input b => a == b
  | .unary a x, .unary b y => a == b && plain x y
  | .binary a x y, .binary b z w => a == b && plain x z && plain y w
  | .select c x y, .select d z w => plain c d && plain x z && plain y w
  | .hash xs, .hash ys | .bytes xs, .bytes ys =>
    xs.length == ys.length && (xs.zip ys).all fun (x, y) => plain x y
  | _, _ => false

private partial def size (term : Term) : Nat :=
  1 + (term.children.map size).sum

/-- Distinct nodes and their edges, found with the independent equality. -/
private def plainStats (roots : List Term) : Nat × Nat := Id.run do
  let mut nodes : Array Term := #[]
  for term in roots.flatMap Term.subterms do
    unless nodes.any (plain term) do nodes := nodes.push term
  return (nodes.size, (nodes.toList.map (·.children.length)).sum)

private def plainBounds (facts requirements : List (Term × Nat)) : Bool :=
  requirements.all fun (term, maximum) => match term with
    | .constant value => value ≤ maximum
    | _ => facts.any fun (known, bound) => plain known term && bound ≤ maximum

private def pick (count : Nat) : StateM StdGen Nat :=
  modifyGet fun generator => randNat generator 0 (count - 1)

/-- Add one term that shares the latest terms of the pool. -/
private def grow (pool : Array Term) : StateM StdGen (Array Term) := do
  let recent : StateM StdGen Term := do
    return pool[pool.size - 1 - (← pick (min 6 pool.size))]!
  let several : StateM StdGen (List Term) := do
    (List.range (← pick 4)).mapM fun _ => recent
  let term ← match ← pick 7 with
    | 0 => pure (.constant (← pick 3))
    | 1 => pure (.input s!"i{← pick 3}")
    | 2 => pure (.unary (if (← pick 2) == 0 then "neg" else "not") (← recent))
    | 3 => pure (.binary (if (← pick 2) == 0 then "add" else "mul") (← recent) (← recent))
    | 4 => pure (.select (← recent) (← recent) (← recent))
    | 5 => pure (.hash (← several))
    | _ => pure (.bytes (← several))
  return pool.push term

/-- Rebuild a term in new memory. Change the leaf with the given number. -/
private partial def rebuild (change : Option Nat) : Term → StateM Nat Term
  | .constant a => do
    let leaf ← getModify (· + 1)
    return .constant (if change == some leaf then a + 1 else a)
  | .input a => do
    let leaf ← getModify (· + 1)
    return .input (if change == some leaf then a ++ "x" else a)
  | .unary operation x => return .unary operation (← rebuild change x)
  | .binary operation x y => return .binary operation (← rebuild change x) (← rebuild change y)
  | .select c x y => return .select (← rebuild change c) (← rebuild change x) (← rebuild change y)
  | .hash xs => return .hash (← xs.mapM (rebuild change))
  | .bytes xs => return .bytes (← xs.mapM (rebuild change))

private structure Seen where
  equal : Nat := 0
  largeEqual : Nat := 0
  largeUnequal : Nat := 0
  covered : Nat := 0
  uncovered : Nat := 0

private def comparePair (left right other : Term) (bounds : Nat × Nat) (seen : Seen) :
    Except String Seen := do
  let same := plain left right
  unless (left == right) == same do
    throw s!"Term.equal: terms of {size left} and {size right} nodes, expected {same}"
  let facts := [(other, bounds.1), (left, bounds.2), (left, bounds.1)]
  let covered := plainBounds facts [(right, 1)]
  unless Term.boundsCovered facts [(right, 1)] == covered do
    throw s!"Term.boundsCovered: a term of {size right} nodes, expected {covered}"
  -- The replaced equality first compares 256 nodes side by side and then interns both terms.
  let large := size left > 256
  return {
    equal := seen.equal + same.toNat
    largeEqual := seen.largeEqual + (large && same).toNat
    largeUnequal := seen.largeUnequal + (large && !same).toNat
    covered := seen.covered + covered.toNat
    uncovered := seen.uncovered + (!covered).toNat}

private def compareRandomTerms : ExceptT String (StateM StdGen) Seen := do
  let mut seen : Seen := {}
  for _ in List.range 800 do
    let mut pool : Array Term := #[.input "a", .constant 0]
    for _ in List.range 40 do
      pool ← grow pool
    pool := pool.filter (size · < 2000)
    for _ in List.range 25 do
      let left := pool[← pick pool.size]!
      let other := pool[← pick pool.size]!
      let kind ← pick 4
      let leaf ← pick (size left)
      let right := if kind == 0 then other
        else ((rebuild (if kind == 1 then none else some leaf) left).run 0).1
      seen ← comparePair left right other (← pick 4, ← pick 4) seen
    let small := pool.toList.filter (size · < 60)
    let copies := small.map fun term => ((rebuild none term).run 0).1
    unless Term.dagStats (small ++ copies) == plainStats (small ++ copies) do
      throw "Term.dagStats differs from the plain count"
  return seen

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match (compareRandomTerms.run.run (mkStdGen 7)).1 with
  | .error message => throwError message
  | .ok seen =>
    -- Every kind of case must occur, or the comparison above proves little.
    unless [seen.equal, seen.largeEqual, seen.largeUnequal, seen.covered, seen.uncovered].all
        (· ≥ 100) do
      throwError "too few cases: {[seen.equal, seen.largeEqual, seen.largeUnequal, seen.covered,
        seen.uncovered]}"
