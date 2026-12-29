import proofs.EitherKeyRules
import Lean

namespace EitherKeyRulesTest

open EitherKeyRules Lean

def fields : List Noctium.StateDecl :=
  [{name := "A", kind := .cell (.bytes 32), sealed := true},
    {name := "B", kind := .cell (.bytes 32), sealed := true},
    {name := "stopped", kind := .cell .bool}]

theorem compiler_encoding {state : Noctium.LedgerState} {s : Switch} (stores : Stores state s) :
    (Noctium.EffectCall.encodeState fields state).map
      (fun slots => Noctium.EffectCall.holding [] slots []) = some (machine s) := by
  obtain ⟨A, B, stopped⟩ := stores
  have encodes (b : Bytes32) : Noctium.EffectCall.encodeTree (.scalar (.bytes 32))
      (.scalar b.value) = some (bytesCell b) := by
    simp only [Bytes32.value, Noctium.EffectCall.encodeTree, Noctium.EffectCall.encodeValue,
      b.length, true_and, bytesCell]
    rw [ite_eq_left b.small]
    rfl
  simp only [Noctium.EffectCall.encodeState, fields, List.mapM_cons, List.mapM_nil,
    Noctium.EffectCall.declShape, Noctium.EffectCall.stored, A, B, stopped, Option.bind_some,
    Option.map_some, encodes]
  rfl

private def content (environment : Environment) (info : ConstantInfo) : UInt64 :=
  let own (info : ConstantInfo) := mixHash info.type.hash
    ((info.value? (allowOpaque := true)).elim 0 (·.hash))
  match info with
  | .inductInfo type => type.ctors.foldl (fun sum name =>
      mixHash sum (mixHash name.hash ((environment.find? name).elim 0 own))) (own info)
  | _ => own info

private def vocabulary (environment : Environment) (root : Name) : List String := Id.run do
  let mut seen : NameSet := {}
  let mut found : List String := []
  let mut left := [root]
  while !left.isEmpty do
    let name := left.head!
    left := left.tail!
    if seen.contains name then continue
    seen := seen.insert name
    let some index := environment.getModuleIdxFor? name | continue
    let module := environment.header.moduleNames[index]!
    if [`Init, `Lean, `Std].contains module.getRoot then continue
    let some info := environment.find? name | continue
    left := info.type.getUsedConstants.toList ++
      (info.value? (allowOpaque := true)).toList.flatMap (·.getUsedConstants.toList) ++ left
    if let .inductInfo type := info then left := type.ctors ++ left
    match info with
    | .ctorInfo _ | .recInfo _ | .thmInfo _ => pure ()
    | _ => found := s!"{module} {privateToUserName name} {content environment info}" :: found
  return (found.toArray.qsort (· < ·)).toList

run_cmd do
  let environment ← getEnv
  let found := vocabulary environment ``Rules
  let pinned := ((include_str "either-key-vocabulary.txt").splitOn "\n").filter (· ≠ "")
  if (← IO.getEnv "EITHER_KEY_PRINT").isSome then
    IO.println ("\n".intercalate found)
  else
    unless found == pinned do
      let more := (found.filter (!pinned.contains ·)).take 12
      let fewer := (pinned.filter (!found.contains ·)).take 12
      throwError "the rules use other definitions, more: {more}, fewer: {fewer}"
  for line in found do
    unless ["Noctium", "proofs."].any (fun (home : String) => line.startsWith home) do
      throwError "the rules depend on a contract: {line}"
  for root in [``Rules, ``exact, ``same_view, ``stops_once_for_good, ``compiler_encoding] do
    for used in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains used do
        throwError "unapproved axiom {used} in {root}"

end EitherKeyRulesTest
