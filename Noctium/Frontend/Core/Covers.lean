import Noctium.Frontend.Core.Entry

namespace Noctium.Frontend.Core.Internal
open Lean Elab Command

private abbrev Term := TSyntax `term

private structure Cover where
  condition : Term
  comparison : Term
  subtrahend : Term
  exposes : _root_.Bool

private structure CoverScope where
  covers : List Cover
  stated : List Term := []
  hidden : _root_.Bool := _root_.Bool.false

/-- Returns the number of nodes on the longest path from the root of a term to a leaf. -/
private def height : Syntax → Nat
  | .node _ _ children => children.attach.foldl (fun most child => max most (height child.1)) 0 + 1
  | _ => 1
decreasing_by
  have := Array.sizeOf_lt_of_mem child.2
  simp_wf
  omega

/-- Returns the value without the parentheses, casts, copies and disclosures around it. -/
private def plainValue (height : Nat) (term : Term) : Term :=
  match height with
  | 0 => term
  | height + 1 => match term with
  | `(($value)) | `(Noctium.Expr.cast $_ $value) | `(Noctium.Expr.cast (source := $_) $_ $value)
  | `(Noctium.Expr.disclose $_ $value) | `(Noctium.Expr.copyValue $value) => plainValue height value
  | `(@Noctium.Expr.ref $_ $name) | `(Noctium.Expr.ref (ty := $_) $name) => name
  | `(Noctium.Expr.uint $_ $value) | `(Noctium.Expr.native $value) => value
  | _ => term

/-- Returns whether two terms name the same value, whatever casts stand around its parts. -/
private def sameWithin (height : Nat) (left right : Syntax) : _root_.Bool :=
  match height with
  | 0 => _root_.Bool.false
  | height + 1 =>
  match (plainValue (height + 1) ⟨left⟩).raw, (plainValue (height + 1) ⟨right⟩).raw with
  | .ident _ _ left _, .ident _ _ right _ => left.eraseMacroScopes == right.eraseMacroScopes
  | .node _ leftKind left, .node _ rightKind right =>
    leftKind == rightKind && (leftKind == hygieneInfoKind ||
      (left.size == right.size && (left.zip right).all fun (left, right) => sameWithin height left right))
  | left, right => left.structEq right

private def sameValue (left right : Term) : _root_.Bool :=
  sameWithin (max (height left) (height right)) left right

private def isFalse (term : Term) : _root_.Bool :=
  match plainValue (height term) term with
  | `(Noctium.Expr.bool Bool.false) => _root_.Bool.true
  | _ => _root_.Bool.false

/-- Returns the conditions that all hold when the given condition holds. -/
private def conjunctsWithin (height : Nat) (term : Term) : List Term :=
  match height with
  | 0 => [term]
  | height + 1 => match term with
  | `(Noctium.Expr.letE $name $value $body) => (conjunctsWithin height body).flatMap fun part =>
      if (plainValue (height + 1) part).raw.structEq name then conjunctsWithin height value else [part]
  | `(Noctium.Expr.select $left $right $otherwise) =>
    if isFalse otherwise then conjunctsWithin height left ++ conjunctsWithin height right else [term]
  | `(Noctium.Expr.boolAnd $left $right)
  | `(Noctium.GuardedExpression.activityGuardWithin $left $right) =>
    conjunctsWithin height left ++ conjunctsWithin height right
  | `(($value)) | `(Noctium.GuardedExpression.totalize $_ $value)
  | `(Noctium.Expr.disclose $_ $value) | `(Noctium.Expr.copyValue $value) => conjunctsWithin height value
  | _ => [term]

private def conjuncts (term : Term) : List Term :=
  conjunctsWithin (height term) term

/-- Returns the smaller and the larger side of an order comparison. -/
private def orderedSides? (comparison : Term) : Option (Term × Term) :=
  match comparison with
  | `(Noctium.Expr.ult $smaller $larger) => some (smaller, larger)
  | `(Noctium.Expr.eq $test $answer) =>
    match plainValue (height test) test with
    | `(Noctium.Expr.ult $larger $smaller) =>
      if isFalse answer then some (smaller, larger) else none
    | _ => none
  | _ => none

/-- Returns whether a comparison alone keeps the given subtraction at or above 0. -/
private def bounds (whole subtrahend comparison : Term) : _root_.Bool :=
  (orderedSides? comparison).any fun (smaller, larger) =>
    sameValue smaller subtrahend && sameValue larger whole

/-- Returns whether a term shows one of the private names outside a disclosure. -/
private def showsPrivate (environment : Environment) (names : List String) (height : Nat)
    (term : Syntax) : _root_.Bool :=
  match height with
  | 0 => _root_.Bool.true
  | height + 1 => match (⟨term⟩ : Term) with
  | `(Noctium.Expr.disclose $_ $_) => _root_.Bool.false
  | _ => match term with
    | .node _ _ children =>
      names.any (term.isStrLit? == some ·) || children.any (showsPrivate environment names height)
    | .ident .. => names.any (termMentions environment · term)
    | _ => _root_.Bool.false

private def coversOf (environment : Environment) (privateNames : List String)
    (original condition : Term) : List Cover :=
  (conjuncts original).filterMap fun comparison => do
    let (subtrahend, _) ← orderedSides? comparison
    let exposes := showsPrivate environment privateNames (height condition) condition
    return Cover.mk condition comparison subtrahend exposes

/-- Returns the scope without the covers that the given guard already states. -/
private def CoverScope.within (scope : CoverScope) (guard : Term) : CoverScope :=
  let stated := conjuncts guard
  let covers := scope.covers.filter fun cover => !stated.any (sameValue · cover.comparison)
  {scope with covers, stated := scope.stated ++ stated}

/-- Returns the asserts that a subtraction needs: none, the one that bounds it, or every cover. -/
private def CoverScope.conditions (scope : CoverScope) (whole subtrahend : Term) : List Term :=
  let fitting := scope.covers.filter fun cover =>
    (scope.hidden || !cover.exposes) && sameValue cover.subtrahend subtrahend
  if scope.stated.any (bounds whole subtrahend) then []
  else match fitting.find? fun cover => bounds whole subtrahend cover.comparison with
    | some cover => [cover.condition]
    | none => fitting.foldl (init := []) fun found cover =>
      if found.any (·.raw.structEq cover.condition) then found else found ++ [cover.condition]

/-- Returns the term in which each covered subtraction cannot go below 0 when its assert is false. -/
private def protectWithin (height : Nat) (scope : CoverScope) (term : Syntax) :
    CommandElabM Syntax := do
  let height + 1 := height | throwErrorAt term "expected a term within its own height"
  if scope.covers.isEmpty then return term
  let inside := fun (scope : CoverScope) (part : Term) =>
    (⟨·⟩ : Syntax → Term) <$> protectWithin height scope part
  match (⟨term⟩ : Term) with
  | `(Noctium.Expr.usub (m := $leftBound) (n := $rightBound) $left $right) =>
    let whole ← inside scope left
    let part ← inside scope right
    let first :: rest := scope.conditions left right
      | `(Noctium.Expr.usub (m := $leftBound) (n := $rightBound) $whole $part)
    let condition ← rest.foldlM (init := first) fun all next =>
      `(Noctium.Expr.select $all $next (Noctium.Expr.bool Bool.false))
    match leftBound.raw.isNatLit?, rightBound.raw.isNatLit? with
    | some wide, some narrow =>
      if wide < narrow then
        `(Noctium.Expr.usub (m := $leftBound) (n := $rightBound) $whole
          (Noctium.Expr.select $condition $part (Noctium.Expr.uint $rightBound 0)))
      else
        let least ← if wide == narrow then pure part
          else `(Noctium.Expr.cast (source := .uint $rightBound) (.uint $leftBound) $part)
        `(Noctium.Expr.usub (m := $leftBound) (n := $rightBound)
          (Noctium.Expr.select $condition $whole $least) $part)
    | _, _ => throwErrorAt term "expected a subtraction with literal bounds"
  | `(Noctium.Expr.letE $name $value $body) =>
    let value ← inside scope value
    let environment ← getEnv
    let covers := match name.raw.isStrLit? with
      | some binder => scope.covers.filter (!termMentions environment binder ·.condition)
      | none => []
    `(Noctium.Expr.letE $name $value $(← inside {scope with covers} body))
  | `(Noctium.GuardedExpression.totalize $guard $value) =>
    `(Noctium.GuardedExpression.totalize $(← inside scope guard)
      $(← inside (scope.within guard) value))
  | `(Noctium.Expr.disclose $span $value) =>
    let hidden := {scope with hidden := _root_.Bool.true}
    `(Noctium.Expr.disclose $span $(← inside hidden value))
  | _ => match term with
    | .node info kind children =>
      return .node info kind (← children.mapM (protectWithin height scope))
    | _ => return term

private def protectSubtractions (scope : CoverScope) (term : Term) : CommandElabM Term :=
  (⟨·⟩) <$> protectWithin (height term) scope term

/-- Returns the entry in which each `assert` covers the subtractions below it. -/
def coverSubtractions (info : CircuitInfo) (state : EntryEffects) : CommandElabM EntryEffects := do
  let environment ← getEnv
  let received := state.usedLocalNames.filter (·.startsWith "noctium_result_")
  let privateNames := received ++
    (info.inputs.filter fun input => !info.publicInputs.contains input).map Prod.fst
  let mut covers := []
  let mut state := state
  let mut sites := #[]
  for index in [0:state.terms.size] do
    let original := state.terms[index]!
    let guard ← match state.guards[index]? with
      | some guard => pure guard
      | none => `(none)
    let scope : CoverScope := {covers}
    let scope := match guard with
      | `(some $condition) => scope.within condition
      | _ => scope
    let hidden := match original with
      | `(Noctium.Effect.require $_) => _root_.Bool.true
      | _ => _root_.Bool.false
    let term ← protectSubtractions {scope with hidden} original
    if index < state.guards.size then
      let guard ← protectSubtractions {covers} guard
      state := {state with guards := state.guards.set! index guard}
    state := {state with terms := state.terms.set! index term}
    if let `(Noctium.CallContinuation.claim $site) := term then sites := sites.push site
    if let `(none) := guard then
      if let `(Noctium.Effect.require $stated) := original then
        if let `(Noctium.Effect.require $condition) := term then
          covers := covers ++ coversOf environment privateNames stated condition
  let returns ← state.returns.mapM (protectSubtractions {covers})
  return {state with sites, returns}

end Noctium.Frontend.Core.Internal
