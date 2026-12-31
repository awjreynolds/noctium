import Init.Data.Random

namespace RandomContracts

structure Source where
  random : StdGen
  extra : StdGen := mkStdGen 0
  planned : Option (List Nat) := none
  taken : List Nat := []
  names : Nat := 0

abbrev Gen := StateM Source

def Source.seeded (seed : Nat) : Source :=
  {random := mkStdGen seed, extra := mkStdGen (seed + 1)}

def Source.fixed (choices : List Nat) : Source :=
  {random := mkStdGen 0, planned := some choices}

def Source.choices (source : Source) : List Nat := source.taken.reverse

def below (bound : Nat) : Gen Nat := do
  let source ← get
  let limit := max bound 1
  match source.planned with
  | some planned =>
    let value := planned.headD 0 % limit
    set {source with planned := some planned.tail, taken := value :: source.taken}
    return value
  | none =>
    let (value, random) := randNat source.random 0 (limit - 1)
    set {source with random, taken := value :: source.taken}
    return value

/-- Records extra choices without shifting the original sequence of contract decisions. -/
def variation (action : Gen α) : Gen α := do
  let source ← get
  let (value, next) := action.run {source with random := source.extra}
  set {next with random := source.random, extra := next.random}
  return value

def pick [Inhabited α] (values : List α) : Gen α := do
  let index ← below values.length
  return values.getD index default

def oneIn (count : Nat) : Gen Bool := return (← below count) + 1 == max count 2

def weighted [Inhabited α] (values : List (Nat × α)) : Gen α := do
  let mut place ← below (values.foldl (· + ·.1) 0)
  for (weight, value) in values do
    if place < weight then return value
    place := place - weight
  return default

def fresh (stem : String) : Gen String := do
  let ordinal := (← get).names
  modify fun source => {source with names := ordinal + 1}
  return s!"{stem}{ordinal}"

def several (count : Nat) (item : Gen α) : Gen (List α) := (List.range count).mapM fun _ => item

end RandomContracts
