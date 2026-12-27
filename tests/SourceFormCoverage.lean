import Noctium.Compiler
import Noctium.Frontend

open Lean Elab Command
open scoped Noctium
open Noctium

noctium_circuit whenInputs where
  public enabled : Bool
  public owner : Native
  public group : Native
  public item : Native
  public flag : Bool
  public amount : UInt 16
  public position : UInt 64
  public account : Bytes 32
  public isContract : Bool
  public less : UInt 128
  public more : UInt 128
  public past : UInt 64
  public later : UInt 64
  public narrow : UInt 16
  public mintAmount : UInt 64
end

-- One entry for each `when` form of the effect grammar. The checks below find a missing one.
noctium_contract WhenForms where
  cell total : Native
  map scores : Native => Native
  set tags : Native
  numberedSet rounds : Native
  counter visits
  list queue : Native
  list notes : struct Note {
    active : Bool
    size : UInt 16
  }
  set rootKeys : struct RootKey {
    active : Bool
    size : UInt 16
  }
  tree rootScores : struct ScoreKey {
    active : Bool
    size : UInt 16
  } => Native
  tree rootNotes : struct NoteKey {
    active : Bool
    size : UInt 16
  } => struct NoteValue {
    active : Bool
    size : UInt 16
  }
  tree groupKeys : Native => Set struct GroupKey {
    active : Bool
    size : UInt 16
  }
  tree groupScores : Native => struct GroupScoreKey {
    active : Bool
    size : UInt 16
  } => Native
  tree groupNotes : Native => struct GroupNoteKey {
    active : Bool
    size : UInt 16
  } => struct GroupNoteValue {
    active : Bool
    size : UInt 16
  }
  tree deepScores : Native => Native => struct DeepScoreKey {
    active : Bool
    size : UInt 16
  } => Native
  tree deepNotes : Native => Native => struct DeepNoteKey {
    active : Bool
    size : UInt 16
  } => struct DeepNoteValue {
    active : Bool
    size : UInt 16
  }
  merkleTree hashes : 3
  historicMerkleTree pastHashes : 3

  entry update uses whenInputs where
    when enabled mintShielded(account, mintAmount)
  end
  entry readCell uses whenInputs where
    when enabled read total as value
  end
  entry readRecordKey uses whenInputs where
    when enabled read rootScores[fields(eq(owner, owner), 1)] as value
  end
  entry readGroupRecordKey uses whenInputs where
    when enabled read groupScores[owner][fields(eq(owner, owner), 1)] as value
  end
  entry readDeepRecordKey uses whenInputs where
    when enabled read deepScores[owner][group][fields(eq(owner, owner), 1)] as value
  end
  entry readOwnAddress uses whenInputs where
    when enabled readSelf as value
  end
  entry readCallerAddress uses whenInputs where
    when enabled readCaller as (present, fromContract, contractId, userId)
  end
  entry memberPath uses whenInputs where
    when enabled member scores[owner] as value
  end
  entry memberRecordKey uses whenInputs where
    when enabled member rootKeys[fields(eq(owner, owner), 1)] as value
  end
  entry memberGroupRecordKey uses whenInputs where
    when enabled member groupKeys[owner][fields(eq(owner, owner), 1)] as value
  end
  entry memberDeepRecordKey uses whenInputs where
    when enabled member deepScores[owner][group][fields(eq(owner, owner), 1)] as value
  end
  entry checkTreeRoot uses whenInputs where
    when enabled checkRoot pastHashes against 0 as value
  end
  entry balance uses whenInputs where
    when enabled tokenBalance(account, flag) as value
  end
  entry balanceBelow uses whenInputs where
    when enabled tokenBalanceLt(account, flag, more) as value
  end
  entry balanceAbove uses whenInputs where
    when enabled tokenBalanceGt(account, flag, less) as value
  end
  entry counterBelow uses whenInputs where
    when enabled counterLessThan visits against later as value
  end
  entry collectionSize uses whenInputs where
    when enabled size scores as value
  end
  entry listHead uses whenInputs where
    when enabled headOrDefault queue as (present, value)
  end
  entry timeBefore uses whenInputs where
    when enabled blockTimeBefore(later) as value
  end
  entry timeAfter uses whenInputs where
    when enabled blockTimeAfter(past) as value
  end
  entry timeAtOrAfter uses whenInputs where
    when enabled blockTimeAtOrAfter(later) as value
    return reached : Bool := value
  end
  entry timeAtOrBefore uses whenInputs where
    when enabled blockTimeAtOrBefore(past) as value
    return reached : Bool := value
  end
  entry requirement uses whenInputs where
    when enabled assert eq(owner, group), "owner does not match group"
  end

  entry writeCell uses whenInputs where
    when enabled write total := item
  end
  entry insertScalarMap uses whenInputs where
    when enabled insert scores[item] := owner
  end
  entry insertRecordKey uses whenInputs where
    when enabled insert rootScores[fields(flag, amount)] := owner
  end
  entry insertRecordKeyRecord uses whenInputs where
    when enabled insert rootNotes[fields(flag, amount)] := fields(flag, amount)
  end
  entry insertGroupRecordKey uses whenInputs where
    when enabled insert groupScores[owner][fields(flag, amount)] := item
  end
  entry insertGroupRecordKeyRecord uses whenInputs where
    when enabled insert groupNotes[owner][fields(flag, amount)] := fields(flag, amount)
  end
  entry insertDeepRecordKey uses whenInputs where
    when enabled insert deepScores[owner][group][fields(flag, amount)] := item
  end
  entry insertDeepRecordKeyRecord uses whenInputs where
    when enabled insert deepNotes[owner][group][fields(flag, amount)] := fields(flag, amount)
  end
  entry insertRound uses whenInputs where
    when enabled insert rounds[item] keepingNumber
  end
  entry insertSet uses whenInputs where
    when enabled insert tags[item]
  end
  entry insertRecordSet uses whenInputs where
    when enabled insert rootKeys[fields(flag, amount)]
  end
  entry insertGroupRecordSet uses whenInputs where
    when enabled insert groupKeys[owner][fields(flag, amount)]
  end
  entry insertDefaultPath uses whenInputs where
    when enabled insertDefault groupScores[item]
  end
  entry insertDefaultRecordKey uses whenInputs where
    when enabled insertDefault rootScores[fields(flag, amount)]
  end
  entry insertDefaultGroupRecordKey uses whenInputs where
    when enabled insertDefault groupScores[owner][fields(flag, amount)]
  end
  entry insertDefaultDeepRecordKey uses whenInputs where
    when enabled insertDefault deepScores[owner][group][fields(flag, amount)]
  end
  entry removePath uses whenInputs where
    when enabled remove scores[owner]
  end
  entry removeRecordKey uses whenInputs where
    when enabled remove rootKeys[fields(eq(owner, owner), 1)]
  end
  entry removeGroupRecordKey uses whenInputs where
    when enabled remove groupKeys[owner][fields(eq(owner, owner), 1)]
  end
  entry removeDeepRecordKey uses whenInputs where
    when enabled remove deepScores[owner][group][fields(eq(owner, owner), 1)]
  end
  entry incrementCounter uses whenInputs where
    when enabled increment visits by narrow
  end
  entry decrementCounter uses whenInputs where
    when enabled decrement visits by narrow
  end
  entry raiseCounter uses whenInputs where
    when enabled raise visits to later
  end
  entry lowerCounter uses whenInputs where
    when enabled lower visits to position
  end
  entry resetPath uses whenInputs where
    when enabled reset scores
  end
  entry resetTreeHistory uses whenInputs where
    when enabled resetHistory pastHashes
  end
  entry insertTreeHash uses whenInputs where
    when enabled insertHash hashes := account
  end
  entry insertTreeField uses whenInputs where
    when enabled insertField hashes := item
  end
  entry insertTreeHashIndex uses whenInputs where
    when enabled insertHashIndex hashes at position := account
  end
  entry insertTreeFieldIndex uses whenInputs where
    when enabled insertFieldIndex hashes at position := item
  end
  entry insertTreeLeaf uses whenInputs where
    when enabled insertLeaf hashes := item
  end
  entry insertTreeLeafIndex uses whenInputs where
    when enabled insertLeafIndex hashes at position := item
  end
  entry insertTreeLeafDefault uses whenInputs where
    when enabled insertLeafDefault hashes at position
  end
  entry pushList uses whenInputs where
    when enabled pushFront queue := item
  end
  entry pushRecordList uses whenInputs where
    when enabled pushFront notes := fields(flag, amount)
  end
  entry popList uses whenInputs where
    when enabled popFront queue
  end
  entry mintTo uses whenInputs where
    when enabled mintUnshieldedTo(account, mintAmount, isContract, account) as value
  end
  entry seed uses whenInputs where
    insert scores[owner] := item
    insert tags[owner]
    increment visits by 5
    pushFront queue := item
    insert rootKeys[fields(eq(owner, owner), 1)]
    insertDefault groupKeys[owner]
    insert groupKeys[owner][fields(eq(owner, owner), 1)]
    insert rootScores[fields(eq(owner, owner), 1)] := item
    insertDefault groupScores[owner]
    insert groupScores[owner][fields(eq(owner, owner), 1)] := item
    insertDefault groupNotes[owner]
    insertDefault deepScores[owner]
    insertDefault deepScores[owner][group]
    insert deepScores[owner][group][fields(eq(owner, owner), 1)] := item
    insertDefault deepNotes[owner]
    insertDefault deepNotes[owner][group]
    insertField hashes := item
    insertField pastHashes := item
    insertField pastHashes := owner
  end
end

private def yes : _root_.Bool := _root_.Bool.true
private def no : _root_.Bool := _root_.Bool.false

private def account : List Nat := List.replicate 32 7

/-- The toy hashes suffice, because no expected result depends on a hash value. -/
private def context : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused"
  transientHash := fun values =>
    .ok (values.foldl (fun sum value => (31 * sum + value + 1) % Field.modulus) 0)
  persistentHash32 := fun bytes => .ok (List.replicate 32 (bytes.sum % 251))
  caller := some (.user account)
  ownContractAddress := some account
  shieldedBalances := [(account, 6)]
  blockTimeSeconds := some 50
}

private def inputs (enabled : _root_.Bool) : EvalEnv := [
  ("enabled", .bool enabled), ("owner", .native 1), ("group", .native 2), ("item", .native 9),
  ("flag", .bool no), ("amount", .uint 65535 5), ("position", .uint (2 ^ 64 - 1) 3),
  ("account", .bytes 32 account), ("isContract", .bool no), ("less", .uint (2 ^ 128 - 1) 4),
  ("more", .uint (2 ^ 128 - 1) 8), ("past", .uint (2 ^ 64 - 1) 10),
  ("later", .uint (2 ^ 64 - 1) 90), ("narrow", .uint 65535 1),
  ("mintAmount", .uint (2 ^ 64 - 1) 6)]

private def deployed : LedgerState := {
  cells := [("total", .native 3)]
  maps := [("scores", [])]
  trees := [("rounds", .map [(.uint 255 0, .scalar (.uint (2 ^ 64 - 1) 0)), (.uint 255 1, .map [])]),
    ("tags", .map []), ("visits", .scalar (.uint (2 ^ 64 - 1) 0)), ("queue", .list []),
    ("notes", .list []), ("rootKeys", .map []), ("rootScores", .map []), ("rootNotes", .map []),
    ("groupKeys", .map []), ("groupScores", .map []), ("groupNotes", .map []),
    ("deepScores", .map []), ("deepNotes", .map []), ("hashes", .merkleTree 3 0),
    ("pastHashes", LedgerValue.emptyHistoricMerkleTree 3)]
}

/-- Run the effects of one entry and keep the values that they bind. -/
private def run (form : Entrypoint) (enabled : _root_.Bool) (state : LedgerState) :
    Except String (EvalEnv × LedgerState) :=
  runEffectsWithGuardsAndEnv context form.effects form.effectGuards (inputs enabled) state

/-- A false condition binds only defaults and keeps the state. A true condition gives another
result, so an entry whose condition is lost cannot pass. -/
private def conditionHolds (form : Entrypoint) (state : LedgerState) : Except String Unit := do
  let (bound, after) ← run form no state
  unless after == state do throw s!"{form.name}: a false condition changed the state"
  if let .ok (active, changed) := run form yes state then
    let sameValues := active.length == bound.length &&
      active.all fun (name, value) => name == "enabled" || bound.lookup name == some value
    if sameValues && changed == state then
      throw s!"{form.name}: a true condition had no effect, so this entry checks nothing"

#eval show CommandElabM Unit from do
  let some seed := WhenForms.entrypoints.find? (·.name == "seed") | throwError "missing seed"
  let (_, state) ← ofExcept (run seed yes deployed)
  for form in WhenForms.entrypoints do
    unless form.name == "seed" do ofExcept (conditionHolds form state)

-- These two forms bind the opposite of the comparison, which must stay false without a condition.
#guard ["timeAtOrAfter", "timeAtOrBefore"].all fun name =>
  match WhenForms.entrypoints.find? (·.name == name) with
  | none => no
  | some form => match form.run context (inputs no) deployed with
    | .ok (outputs, _) => outputs.lookup "reached" == some (.bool no)
    | .error _ => no

/-- Collect the grammar forms that start with a word. -/
private partial def formsWith (word : String) (stx : Syntax) : List Name :=
  let nested := stx.getArgs.toList.flatMap (formsWith word)
  if stx[0].isToken word then stx.getKind :: nested else nested

/-- Parse one contract of this file again. -/
private def contractSyntax (contract : String) : CommandElabM Syntax := do
  let text := (← getFileMap).source
  let some start := (text.splitOn s!"\nnoctium_contract {contract} ")[1]?
    | throwError "missing contract {contract}"
  let source := s!"noctium_contract {contract} " ++ (start.splitOn "\nend\n")[0]! ++ "\nend"
  ofExcept (Parser.runParserCategory (← getEnv) `command source)

/-- Give a form the positions of a quotation: each part has the position of the macro call. -/
private partial def withQuotationInfo (info : SourceInfo) : Syntax → Syntax
  | .node _ kind children => .node info kind (children.map (withQuotationInfo info))
  | .atom _ value => .atom info value
  | .ident _ raw value resolved => .ident info raw value resolved
  | .missing => .missing

/-- Elaborate one contract of this file a second time, as the output of a macro. -/
elab "repeat_from_macro " contract:ident : command => do
  let stx ← contractSyntax contract.getId.toString
  let scope := mkIdent `FromMacro
  elabCommand (← `(namespace $scope))
  elabCommand (withQuotationInfo (SourceInfo.fromRef (← getRef)) stx)
  elabCommand (← `(end $scope))

/-- Everything that the compiler emits for a contract, without the namespace in type names. -/
private def artifacts (contract : Contract) : Except String (List String) :=
  contract.entrypoints.mapM fun form => do
    let form := Passes.pruneEntrypoint form
    let (plan, circuit) ←
      (Backend.Zkir.lowerPrunedEntrypoint contract.state form).mapError (·.message)
    let plan ← Compiler.nativePlanJsonChecked .current `Repeated contract.state
      contract.constructor form plan
    pure ((circuit.compress ++ plan.compress).replace "\"FromMacro." "\"")

private def sameArtifacts (direct fromMacro : Contract) : _root_.Bool :=
  match artifacts direct, artifacts fromMacro with
  | .ok left, .ok right => !left.isEmpty && left == right
  | .error _, _ | _, .error _ => no

/-- Require one contract of this file to use every form of a category that starts with a word. -/
private def checkEveryForm (word category contract : String) : CommandElabM Unit := do
  let environment ← getEnv
  let stx ← contractSyntax contract
  let some grammar := (Parser.parserExtension.getState environment).categories.find? category.toName
    | throwError "missing syntax category {category}"
  let declared := (grammar.tables.leadingTable.get? word.toName).getD []
  let used := (formsWith word stx).eraseDups
  unless declared.length == used.length && used.all grammar.kinds.contains do
    throwError "{contract} covers {used.length} of {declared.length} `{word}` forms of {category}"

#eval checkEveryForm "when" "nleffect" "WhenForms"

repeat_from_macro WhenForms
#guard sameArtifacts WhenForms FromMacro.WhenForms

-- One statement for each `when` form of the constructor grammar.
noctium_contract WhenConstructor where
  map scores : Native => Native
  set tags : Native
  counter visits
  list queue : Native
  list notes : struct Note {
    active : Bool
    size : UInt 16
  }
  set rootKeys : struct RootKey {
    active : Bool
    size : UInt 16
  }
  tree profiles : Bytes 32 => struct Profile {
    active : Bool
    size : UInt 16
  }
  tree rootScores : struct ScoreKey {
    active : Bool
    size : UInt 16
  } => Native
  tree rootNotes : struct NoteKey {
    active : Bool
    size : UInt 16
  } => struct NoteValue {
    active : Bool
    size : UInt 16
  }

  constructor(enabled : Bool, item : Native, size : UInt 16, account : Bytes 32) where
    when enabled insert scores[item] := item
    when enabled insert tags[item]
    when enabled increment visits by size
    when enabled pushFront queue := item
    when enabled pushFront notes := fields(enabled, size)
    when enabled insert rootKeys[fields(enabled, size)]
    when enabled insert profiles[account] := fields(enabled, size)
    when enabled insert rootScores[fields(enabled, size)] := item
    when enabled insert rootNotes[fields(enabled, size)] := fields(enabled, size)
  end

  entry touch uses whenInputs where
    increment visits by 1
  end
end

private def isCondition : Option (Expr .bool) → _root_.Bool
  | some (.ref "enabled") => yes
  | some _ | none => no

private def actionHasCondition : ConstructorAction → _root_.Bool
  | .mapInsert action => isCondition action.guard
  | .insertRecordKeyMap insertion => isCondition insertion.guard
  | .insertRecordMap _ _ _ guard | .pushRecordList _ _ guard | .insertRecordSet _ _ guard =>
    isCondition guard
  | .step _ guard => isCondition guard
  | .counterIncrement action => isCondition action.guard
  | .initializeNestedMap .. | .insertNestedScalarMap .. | .initializeCellFromMapMember .. |
    .merkleInsert .. | .initializeRecordCell .. | .initializeCellFromCounter .. => no

#guard match WhenConstructor.constructor with
  | none => no
  | some ctor =>
    ctor.actions.length + ctor.counterIncrements.length + ctor.listPushes.length +
        ctor.setInserts.length == 9 &&
      ctor.actions.all actionHasCondition &&
      ctor.counterIncrements.all (isCondition ·.guard) &&
      ctor.listPushes.all (isCondition ·.guard) && ctor.setInserts.all (isCondition ·.guard)

#eval checkEveryForm "when" "nlconstructorinit" "WhenConstructor"

repeat_from_macro WhenConstructor
#guard sameArtifacts WhenConstructor FromMacro.WhenConstructor

-- One declaration for each `sealed` form of the state grammar.
noctium_contract SealedForms where
  sealed cell total : Native
  sealed cell note : struct Note {
    active : Bool
    size : UInt 16
  }
  sealed map scores : Native => Native
  sealed tree deepScores : Native => Native => Native
  sealed set tags : Native
  sealed set rootKeys : struct RootKey {
    active : Bool
    size : UInt 16
  }
  sealed counter visits
  sealed list queue : Native

  constructor(item : Native, size : UInt 16) where
    initialize total := item
    initialize note := fields(eq(item, item), size)
  end

  entry inspect uses whenInputs where
    read total as value
  end
end

#guard SealedForms.state.length == 8 && SealedForms.state.all (·.sealed)
#eval checkEveryForm "sealed" "nlstate" "SealedForms"

repeat_from_macro SealedForms
#guard sameArtifacts SealedForms FromMacro.SealedForms

-- A new `when` form whose condition is not its second part is refused.
local syntax (name := lateCondition) "when" ident "applies" nlexpr nlupdate : nleffect

/-- error: a `when` form needs its condition directly after `when` -/
#guard_msgs in
noctium_contract LateCondition where
  counter visits
  entry update uses whenInputs where
    when limit applies enabled mintShielded(account, mintAmount)
  end
end

/-! The same source as the output of a real macro. -/

set_option hygiene false in
/-- A small contract with each condition, under a given name. -/
macro "make_guarded_contract " name:ident : command => `(
  noctium_contract $name where
    sealed cell owner : Native
    cell total : Native
    counter visits
    constructor(enabled : Bool, item : Native) where
      initialize owner := item
      when enabled increment visits by 7
    end
    entry update uses whenInputs where
      when enabled write total := item
      when eq(owner, group) increment visits by 1
    end
  end)

make_guarded_contract GuardedByMacro

#guard GuardedByMacro.entrypoints.all (·.effectGuards.all (·.isSome))
#guard GuardedByMacro.state.map (·.sealed) == [yes, no, no]
#guard GuardedByMacro.constructor.any (·.counterIncrements.all (isCondition ·.guard))

/-! A macro gives nested lazy expressions one position. The binder of an inner expression must not
capture the condition of an outer one. -/

noctium_circuit nestedConditions where
  public a : Bool
  public b : Bool
  public n : UInt 8
  output chosen : UInt 8 := ite(a, ite(b, 1, sub(n, 1)), 7)
  output reached : Bool := andThen(a, orElse(b, eq(sub(n, 1), 3)))
  output last : UInt 8 := ite(a, 7, ite(b, 1, ite(eq(n, 0), 2, sub(n, 1))))
end

set_option hygiene false in
/-- The same circuit under a given name. -/
macro "make_nested_conditions " name:ident : command => `(
  noctium_circuit $name where
    public a : Bool
    public b : Bool
    public n : UInt 8
    output chosen : UInt 8 := ite(a, ite(b, 1, sub(n, 1)), 7)
    output reached : Bool := andThen(a, orElse(b, eq(sub(n, 1), 3)))
    output last : UInt 8 := ite(a, 7, ite(b, 1, ite(eq(n, 0), 2, sub(n, 1))))
  end)

make_nested_conditions nestedByMacro

/-- The same circuit without any source position. -/
elab "make_unplaced_conditions " name:ident : command => do
  let stx ← `(make_nested_conditions $name)
  let some expansion ← liftMacroM (expandMacro? stx) | throwError "missing macro"
  elabCommand (withQuotationInfo .none expansion)

make_unplaced_conditions nestedWithoutPosition

private def nestedInputs (a b : _root_.Bool) (n : Nat) : EvalEnv :=
  [("a", .bool a), ("b", .bool b), ("n", .uint 255 n)]

private def sameResults (left right : Circuit) (inputs : EvalEnv) : _root_.Bool :=
  match left.run context inputs, right.run context inputs with
  | .ok left, .ok right => left == right
  | .error left, .error right => left == right
  | .ok _, .error _ | .error _, .ok _ => no

#guard [nestedByMacro, nestedWithoutPosition].all fun circuit =>
  [yes, no].all fun a => [yes, no].all fun b => [0, 4].all fun n =>
    sameResults nestedConditions circuit (nestedInputs a b n)

#guard match nestedConditions.run context (nestedInputs yes no 4) with
  | .ok outputs => outputs.map (·.2) == [.uint 255 3, .bool yes, .uint 255 7]
  | .error _ => no

/-! A name must also be free in an expression constant that an operand refers to, such as a logical
circuit output. No source output binds a generated name today, so this checks the search itself. -/

private def bindsLazyName : Expr .bool := .letE "$lazyBool0" (.bool no) (.ref "$lazyBool0")
private def readsInput : Expr .bool := .ref "enabled"
private def namesOnly : String := "$lazyBool0"

#eval show CommandElabM Unit from do
  let environment ← getEnv
  let mentions (term : Term) : _root_.Bool := termMentions environment "$lazyBool0" term
  let hit ← `(Expr.boolXor $(mkCIdent ``readsInput) $(mkCIdent ``bindsLazyName))
  let miss ← `(Expr.boolXor $(mkCIdent ``readsInput) $(mkCIdent ``readsInput))
  unless mentions hit && mentions (mkIdent ``bindsLazyName) do
    throwError "missed a binder inside a constant"
  if mentions miss || mentions (mkCIdent ``namesOnly) then throwError "found an absent name"

run_cmd do
  if (← getEnv).contains `Noctium.Verification.Payout.Rule then
    throwError "the frontend loads the payout rule of the guide"
