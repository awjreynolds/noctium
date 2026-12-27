import Noctium.Frontend

/-! A name in a source program means its nearest binder. These random programs use few names, so
most binders hide another one. The expected result comes from a separate evaluator, which knows the
source scopes and no lowered expression. -/

open Lean Elab Command
open Noctium
open scoped Noctium

namespace BinderScopes

private abbrev yes := _root_.Bool.true
private abbrev no := _root_.Bool.false

mutual
/-- A Native source value. -/
private inductive Value where
  | name (name : String)
  | literal (value : Nat)
  | add (left right : Value)
  /-- A checked cast that fails above 7. -/
  | narrow (value : Value)
  | bind (name : String) (value body : Value)
  | lazy (condition : Condition) (yes no : Value)
  /-- Only the readable frontend has these. -/
  | fold (accumulator item : String) (initial first second body : Value)
  | call (function : String) (left right : Value)

/-- A Bool source value. -/
private inductive Condition where
  | eq (left right : Value)
  | andThen (left right : Condition)
  | orElse (left right : Condition)
end

private instance : Inhabited Value := ⟨.literal 0⟩
private instance : Inhabited Condition := ⟨.eq (.literal 0) (.literal 0)⟩

/-- Parameters, bindings in order, a loop with an index and one binding, and the result. -/
private structure Function where
  name : String
  parameters : String × String
  bindings : List (String × Value)
  loop : String × String × Value
  result : Value
  deriving Inhabited

/-! ## The expected result -/

private abbrev Scope := List (String × Nat)

mutual
private partial def evaluate (functions : List Function) (scope : Scope) : Value → Option Nat
  | .name name => scope.lookup name
  | .literal value => some value
  | .add left right => return (← evaluate functions scope left) + (← evaluate functions scope right)
  | .narrow value => do
    let value ← evaluate functions scope value
    if value ≤ 7 then some value else none
  | .bind name value body => do
    evaluate functions ((name, ← evaluate functions scope value) :: scope) body
  | .lazy condition yes no => do
    if ← holds functions scope condition then evaluate functions scope yes
    else evaluate functions scope no
  | .fold accumulator item initial first second body => do
    let initial ← evaluate functions scope initial
    let first ← evaluate functions scope first
    let second ← evaluate functions scope second
    let next ← evaluate functions ((item, first) :: (accumulator, initial) :: scope) body
    evaluate functions ((item, second) :: (accumulator, next) :: scope) body
  | .call name left right => do
    let left ← evaluate functions scope left
    let right ← evaluate functions scope right
    let function ← functions.find? (·.name == name)
    let scope ← bindAll functions [(function.parameters.1, left), (function.parameters.2, right)]
      function.bindings
    for index in [0, 1] do
      discard <| evaluate functions ((function.loop.1, index) :: scope) function.loop.2.2
    evaluate functions scope function.result

private partial def holds (functions : List Function) (scope : Scope) :
    Condition → Option _root_.Bool
  | .eq left right => return (← evaluate functions scope left) == (← evaluate functions scope right)
  | .andThen left right => do
    if ← holds functions scope left then holds functions scope right else no
  | .orElse left right => do
    if ← holds functions scope left then yes else holds functions scope right

private partial def bindAll (functions : List Function) (scope : Scope)
    (bindings : List (String × Value)) : Option Scope :=
  bindings.foldlM (init := scope) fun scope (name, value) =>
    return (name, ← evaluate functions scope value) :: scope
end

/-! ## Random programs -/

private abbrev Random := StateM Nat

private def below (bound : Nat) : Random Nat :=
  modifyGet fun state =>
    let state := (state * 1103515245 + 12345) % 2 ^ 31
    (state / 2 ^ 12 % bound, state)

private def oneOf (values : List α) [Inhabited α] : Random α :=
  return values[← below values.length]!

/-- The names in scope, the functions that a value may call, and the forms of a frontend. -/
private structure Forms where
  names : List String
  functions : List String := []
  lets : _root_.Bool := yes
  sequences : _root_.Bool := no

mutual
private partial def randomValue (forms : Forms) (depth : Nat) : Random Value := do
  if depth == 0 then
    if (← below 6) == 0 then return .literal (← below 4)
    return .name (← oneOf forms.names)
  let value := randomValue forms (depth - 1)
  match ← below (if forms.sequences then 11 else if forms.functions.isEmpty then 9 else 10) with
  | 0 => randomValue forms 0
  | 1 | 2 => return .add (← value) (← value)
  | 3 => return .narrow (← value)
  | 4 | 5 | 6 =>
    if forms.lets then return .bind (← oneOf forms.names) (← value) (← value) else value
  | 7 | 8 => return .lazy (← randomCondition forms (depth - 1)) (← value) (← value)
  | 9 =>
    if forms.functions.isEmpty then value
    else return .call (← oneOf forms.functions) (← value) (← value)
  | _ =>
    let accumulator ← oneOf forms.names
    let item ← oneOf (forms.names.filter (· != accumulator))
    return .fold accumulator item (← value) (← value) (← value) (← value)

private partial def randomCondition (forms : Forms) (depth : Nat) : Random Condition := do
  if depth == 0 || (← below 3) == 0 then
    return .eq (← randomValue forms (depth - 1)) (← randomValue forms (depth - 1))
  let left ← randomCondition forms (depth - 1)
  let right ← randomCondition forms (depth - 1)
  return if (← below 2) == 0 then .andThen left right else .orElse left right
end

/-! ## The source text -/

mutual
private partial def valueSyntax : Value → CommandElabM (TSyntax `nlexpr)
  | .name name => `(nlexpr| $(identifier name):ident)
  | .literal value => `(nlexpr| cast(Native, $(quote value):num))
  | .add left right => do `(nlexpr| add($(← valueSyntax left), $(← valueSyntax right)))
  | .narrow value => do `(nlexpr| cast(Native, cast(UInt 3, $(← valueSyntax value))))
  | .bind name value body => do
    `(nlexpr| let $(identifier name):ident := $(← valueSyntax value) in $(← valueSyntax body))
  | .lazy condition yes no => do
    `(nlexpr| ite($(← conditionSyntax condition), $(← valueSyntax yes), $(← valueSyntax no)))
  | .fold accumulator item initial first second body => do
    `(nlexpr| fold($(← valueSyntax initial), [vector($(← valueSyntax first):nlexpr,
      $(← valueSyntax second):nlexpr)], fun $(identifier accumulator) $(identifier item) =>
        $(← valueSyntax body)))
  | .call function left right => do
    `(nlexpr| invoke($(identifier function), [$(← valueSyntax left), $(← valueSyntax right)]))

private partial def conditionSyntax : Condition → CommandElabM (TSyntax `nlexpr)
  | .eq left right => do `(nlexpr| eq($(← valueSyntax left), $(← valueSyntax right)))
  | .andThen left right => do
    `(nlexpr| andThen($(← conditionSyntax left), $(← conditionSyntax right)))
  | .orElse left right => do
    `(nlexpr| orElse($(← conditionSyntax left), $(← conditionSyntax right)))

private partial def identifier (name : String) : Ident := mkIdent (.mkSimple name)
end

/-! ## The compiled result -/

private def context : EvalContext := {
  modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "not used"}

private def inputNames : List String := ["a", "b", "c"]

private def environment (inputs : Scope) : EvalEnv :=
  inputs.map fun (name, value) => (name, .native value)

private def nativeValues (values : List (String × _root_.Noctium.Value)) : Option (List Nat) :=
  values.mapM fun (_, value) => match value with
    | .native value => some value
    | _ => none

private def outputsOf (circuit : Circuit) (inputs : Scope) : Option (List Nat) := do
  nativeValues (← (circuit.run context (environment inputs)).toOption)

private def storedBy (contract : Contract) (inputs : Scope) (stored : Nat) : Option Nat := do
  let form ← contract.entrypoints.head?
  let (_, state) ← (form.run context (environment inputs)
    {cells := [("total", .native stored)]}).toOption
  let [value] ← nativeValues state.cells | none
  some value

/-- Every input for which the results differ. -/
private def differences (expected actual : Scope → Option α) [BEq α] [Repr α] :
    List String := Id.run do
  let mut found := []
  for a in [0, 3] do
    for b in [1, 5] do
      for c in [0, 2] do
        let inputs := [("a", a), ("b", b), ("c", c)]
        unless expected inputs == actual inputs do
          found := found ++
            [s!"a={a} b={b} c={c}: expected {repr (expected inputs)}, got {repr (actual inputs)}"]
  return found

/-! ## Programs of the ordinary frontend

A circuit binds `d`, and gives `e` and `f` to an entry. The entry reads a cell as `g`. -/

private def randomPrograms (count seed : Nat) (program : Random α) : List α :=
  ((List.range count).mapM fun _ => program).run seed |>.1

private structure OrdinaryProgram where
  bindD : Value
  outputE : Value
  outputF : Value
  condition : Option Condition
  update : Value

private def ordinaryProgram : Random OrdinaryProgram := do
  let circuitForms : Forms := {names := inputNames ++ ["d"]}
  let entryForms : Forms := {names := inputNames ++ ["e", "f", "g"]}
  let mut condition := none
  if (← below 2) == 0 then condition := some (← randomCondition entryForms 2)
  return {
    condition
    bindD := ← randomValue {names := inputNames} 3
    outputE := ← randomValue circuitForms 3
    outputF := ← randomValue circuitForms 4
    update := ← randomValue entryForms 4 }

private def OrdinaryProgram.outputs (program : OrdinaryProgram) (inputs : Scope) :
    Option (List Nat) := do
  let scope := ("d", ← evaluate [] inputs program.bindD) :: inputs
  return [← evaluate [] scope program.outputE, ← evaluate [] scope program.outputF]

/-- The cell after the entry. An inactive write leaves it. -/
private def OrdinaryProgram.stored (program : OrdinaryProgram) (stored : Nat) (inputs : Scope) :
    Option Nat := do
  let [e, f] ← program.outputs inputs | none
  let scope := [("e", e), ("f", f), ("g", stored)] ++ inputs
  let active ← program.condition.elim (some yes) (holds [] scope)
  if active then evaluate [] scope program.update else some stored

private unsafe def evaluateConstant (α : Type) (type name : Name) : CommandElabM α := do
  liftCoreM (Lean.Core.withCurrHeartbeats (evalConstCheck α type name))

set_option hygiene false in
private unsafe def runOrdinary (count seed : Nat) : CommandElabM Unit := do
  for (program, index) in (randomPrograms count seed ordinaryProgram).zipIdx do
    let circuit := mkIdent (.mkSimple s!"ordinary{index}")
    let contract := mkIdent (.mkSimple s!"Ordinary{index}")
    elabCommand (← `(noctium_circuit $circuit where
      public a : Native
      public b : Native
      public c : Native
      let d : Native := $(← valueSyntax program.bindD)
      output e : Native := $(← valueSyntax program.outputE)
      output f : Native := $(← valueSyntax program.outputF)
    end))
    let update ← valueSyntax program.update
    let effect ← match program.condition with
      | none => `(nleffect| write total := $update:nlexpr)
      | some condition =>
        `(nleffect| when $(← conditionSyntax condition) write total := $update:nlexpr)
    elabCommand (← `(noctium_contract $contract where
      cell total : Native
      entry store uses $circuit where
        read total as g
        $effect:nleffect
      end
    end))
    if (← get).messages.hasErrors then throwError "ordinary program {index} is refused"
    let compiled ← evaluateConstant Circuit ``Circuit ((← getCurrNamespace) ++ circuit.getId)
    let entries ← evaluateConstant Contract ``Contract ((← getCurrNamespace) ++ contract.getId)
    let wrong := differences program.outputs (outputsOf compiled) ++
      differences (program.stored 6) (storedBy entries · 6)
    unless wrong.isEmpty do
      throwError "ordinary program {index}: {wrong}\n{← valueSyntax program.bindD}\n{
        ← valueSyntax program.outputE}\n{← valueSyntax program.outputF}\n{effect}"

/-! ## Helper programs

Each function may call the ones before it, with the same few names. A nested block may bind a name
again. A generic function may not, so its bindings get other names than its parameters. -/

private def randomFunctions (again : _root_.Bool) : Random (List Function) := do
  let mut functions := []
  for name in ["first", "second"] do
    let parameters ← oneOf [("a", "b"), ("b", "a"), ("c", "a"), ("b", "c")]
    let mut names := [parameters.1, parameters.2]
    let forms : Forms := {names, functions := functions.map Function.name, lets := no}
    let next (names : List String) : Random String :=
      if again then oneOf inputNames
      else oneOf ((inputNames ++ ["d", "e", "f"]).filter (!names.contains ·))
    let mut bindings := []
    let hidden := if again then [] else inputNames
    for _ in [0, 1] do
      let binding := (← next names, ← randomValue {forms with names} 2)
      bindings := bindings ++ [binding]
      names := binding.1 :: names
    let index ← next names
    let loop := (index, ← oneOf ((inputNames ++ ["g"]).filter (!(index :: hidden).contains ·)),
      ← randomValue {forms with names := index :: names} 1)
    let result ← randomValue {forms with names} 2
    functions := functions ++ [⟨name, parameters, bindings, loop, result⟩]
  return functions

mutual
private partial def helperTerm : Value → Helpers.Term
  | .name name => .ref name
  | .literal value => .native value
  | .add left right => .binary .add (helperTerm left) (helperTerm right)
  | .narrow value => .cast .native (.cast (.uint 7) (helperTerm value))
  | .lazy condition yes no => .ite (helperCondition condition) (helperTerm yes) (helperTerm no)
  | .call name left right => .call name [helperTerm left, helperTerm right]
  | .bind .. | .fold .. => panic! "a helper term has no binder"

private partial def helperCondition : Condition → Helpers.Term
  | .eq left right => .eq (helperTerm left) (helperTerm right)
  | .andThen left right => .andThen (helperCondition left) (helperCondition right)
  | .orElse left right => .orElse (helperCondition left) (helperCondition right)

private partial def genericTerm (target : String → Helpers.DeclarationId) :
    Value → Helpers.Specialization.Term
  | .name name => .ref name
  | .literal value => .native value
  | .add left right => .binary .add (genericTerm target left) (genericTerm target right)
  | .narrow value => .cast .native (.cast (.uint (.literal 7)) (genericTerm target value))
  | .lazy condition yes no =>
    .ite (genericCondition target condition) (genericTerm target yes) (genericTerm target no)
  | .call name left right =>
    .call (target name) [.type .native] [genericTerm target left, genericTerm target right]
  | .bind .. | .fold .. => panic! "a helper term has no binder"

private partial def genericCondition (target : String → Helpers.DeclarationId) :
    Condition → Helpers.Specialization.Term
  | .eq left right => .eq (genericTerm target left) (genericTerm target right)
  | .andThen left right => .andThen (genericCondition target left) (genericCondition target right)
  | .orElse left right => .orElse (genericCondition target left) (genericCondition target right)
end

private def identity (functions : List Function) (name : String) : Helpers.DeclarationId :=
  ⟨0, functions.findIdx (·.name == name)⟩

private def Function.inputs (function : Function) : List String :=
  [function.parameters.1, function.parameters.2]

/-- One block binds a name once, so each binding opens a block. -/
private def helperProgram (functions : List Function) : Helpers.Program := {
  declarations := functions.map fun function =>
    let (index, name, value) := function.loop
    let last := [.forRange index 0 2 [.bind name (.scalar .native) (helperTerm value),
        .assert (.eq (.ref name) (.ref name))],
      .return (some (helperTerm function.result))]
    { id := identity functions function.name, name := function.name, result := .scalar .native
      parameters := function.inputs.map fun name => ⟨name, .native⟩
      body := function.bindings.foldr (init := last) fun (name, value) rest =>
        [.branch (.bool yes) (.bind name (.scalar .native) (helperTerm value) :: rest)
          [.return (some (.native 0))]] }
  exports := functions.map fun function => {
    name := function.name, target := identity functions function.name
    inputs := function.inputs.map fun name => {name, ty := .native, visibility := .public} } }

/-- The same functions over a type parameter. Each call gives it Native. -/
private def genericProgram (functions : List Function) : Helpers.Specialization.Program := {
  declarations := functions.map fun function =>
    let term := genericTerm (identity functions)
    let (index, name, value) := function.loop
    { id := identity functions function.name, name := function.name, parameters := [⟨"T", .type⟩]
      values := function.inputs.map fun name => (name, .parameter "T"), result := .parameter "T"
      body := function.bindings.map (fun (name, value) => .bind name (.parameter "T") (term value))
        ++ [.forRange index (.literal 0) (.literal 2)
            [.bind name (.parameter "T") (term value), .assert (.eq (.ref name) (.ref name))],
          .return (some (term function.result))] }
  exports := functions.map fun function => {
    name := function.name, target := identity functions function.name, arguments := [.type .native]
    inputs := function.inputs.map fun name => {name, type := .native, visibility := .public} } }

private def checkFunctions (functions : List Function)
    (compile : String → Except Diagnostic Circuit) : Except String Unit := do
  for function in functions do
    let circuit ← (compile function.name).mapError (·.message)
    let call := .call function.name (.name function.parameters.1) (.name function.parameters.2)
    let wrong := differences (fun inputs => return [← evaluate functions inputs call])
      fun inputs => outputsOf circuit (inputs.filter (function.inputs.contains ·.1))
    unless wrong.isEmpty do throw s!"{function.name}: {wrong}\n{repr (helperProgram functions)}"

#eval show CommandElabM Unit from do
  for (functions, index) in (randomPrograms 40 1 (randomFunctions yes)).zipIdx do
    let compiled := Helpers.compile (helperProgram functions)
    if let .error message := checkFunctions functions compiled then
      throwError "helper program {index}: {message}"
  for (functions, index) in (randomPrograms 40 2 (randomFunctions no)).zipIdx do
    let compile name := do
      let result ← Helpers.Specialization.specialize (genericProgram functions) name
      Helpers.compile result.program result.exportName
    if let .error message := checkFunctions functions compile then
      throwError "generic program {index}: {message}"

/-! ## Programs of the readable frontend -/

/-- Two functions that call no other one. -/
private def surfaceFunctions : List Function :=
  (randomPrograms 2 7 (randomFunctions yes)).zip ["first", "second"] |>.map fun (functions, name) =>
    {functions.head! with name}
private def surfaceHelpers : Helpers.Program := {helperProgram surfaceFunctions with exports := []}

/-- `for index in 0 ..< 2 do let bound := value  if condition then let inner := checked
assert eq(inner, inner), "inner must match itself" end end` -/
private structure Block where
  index : String
  bound : String
  value : Value
  condition : Condition
  inner : String
  checked : Value

private structure ReadableProgram where
  first : Value
  second : Value
  block : Block
  outputE : Value
  outputF : Value
  update : Value

private def readableProgram : Random ReadableProgram := do
  let forms : Forms := {
    names := inputNames, functions := surfaceFunctions.map (·.name), sequences := yes}
  let inner := {forms with names := inputNames ++ ["d", "g"]}
  let plain : Forms := {names := inner.names}
  let index ← oneOf inner.names
  let block : Block := {
    index
    bound := ← oneOf (inner.names.filter (· != index))
    value := ← randomValue plain 2
    condition := ← randomCondition plain 1
    inner := ← oneOf inner.names
    checked := ← randomValue plain 2 }
  return {
    block
    first := ← randomValue forms 2
    second := ← randomValue forms 2
    outputE := ← randomValue inner 2
    outputF := ← randomValue inner 2
    update := ← randomValue {names := inputNames ++ ["e", "f"]} 3 }

private def Block.run (block : Block) (scope : Scope) : Option Unit := do
  for index in [0, 1] do
    let scope := (block.index, index) :: scope
    let scope := (block.bound, ← evaluate surfaceFunctions scope block.value) :: scope
    if ← holds surfaceFunctions scope block.condition then
      discard <| evaluate surfaceFunctions scope block.checked

private def ReadableProgram.outputs (program : ReadableProgram) (inputs : Scope) :
    Option (List Nat) := do
  let value := evaluate surfaceFunctions
  let scope := [("d", ← value inputs program.first), ("g", ← value inputs program.second)] ++ inputs
  program.block.run scope
  return [← value scope program.outputE, ← value scope program.outputF]

private def ReadableProgram.stored (program : ReadableProgram) (inputs : Scope) : Option Nat := do
  let [e, f] ← program.outputs inputs | none
  evaluate [] ([("e", e), ("f", f)] ++ inputs) program.update

set_option hygiene false in
private unsafe def runReadable (count seed : Nat) : CommandElabM Unit := do
  for (program, index) in (randomPrograms count seed readableProgram).zipIdx do
    let circuit := mkIdent (.mkSimple s!"readable{index}")
    let contract := mkIdent (.mkSimple s!"Readable{index}")
    let block := program.block
    let inner := identifier block.inner
    let source ← `(noctium_witness_circuit $circuit with surfaceHelpers where
      public a : Native
      public b : Native
      public c : Native
      let [d, g] := tuple($(← valueSyntax program.first):nlexpr,
        $(← valueSyntax program.second):nlexpr)
      for $(identifier block.index):ident in 0 ..< 2 do
        let $(identifier block.bound):ident := $(← valueSyntax block.value)
        if $(← conditionSyntax block.condition) then
          let $inner:ident := $(← valueSyntax block.checked)
          assert eq($inner:ident, $inner:ident), "check failed: eq(inner:ident, inner:ident)"
        end
      end
      output e : Native := $(← valueSyntax program.outputE)
      output f : Native := $(← valueSyntax program.outputF)
    end)
    elabCommand source
    let update ← valueSyntax program.update
    elabCommand (← `(noctium_contract $contract where
      cell total : Native
      entry store uses $circuit where
        write total := $update:nlexpr
      end
    end))
    if (← get).messages.hasErrors then throwError "readable program {index} is refused\n{source}"
    let compiled ← evaluateConstant Circuit ``Circuit ((← getCurrNamespace) ++ circuit.getId)
    let entries ← evaluateConstant Contract ``Contract ((← getCurrNamespace) ++ contract.getId)
    let wrong := differences program.outputs (outputsOf compiled) ++
      differences program.stored (storedBy entries · 6)
    unless wrong.isEmpty do throwError "readable program {index}: {wrong}\n{source}\n{update}"

-- Most programs give values, so an evaluator that refuses everything would fail.
#guard ((randomPrograms 20 1 ordinaryProgram).countP fun program =>
  (program.stored 6 [("a", 0), ("b", 1), ("c", 2)]).isSome) ≥ 15
#guard ((randomPrograms 60 1 readableProgram).countP fun program =>
  (program.stored [("a", 0), ("b", 1), ("c", 2)]).isSome) ≥ 40

#eval runOrdinary 20 1
#eval runReadable 60 1

/-! ## One example for each let form, and names that the frontend chooses

Here `n` hides an input that `y` reads. The result is the input, as in Compact 0.36.1. -/

noctium_uint_type Amount := UInt 8
noctium_field_type Label := Field

noctium_circuit hiddenInputs where
  public n : UInt 8
  public label : Native
  public n_local0 : UInt 8
  let y : UInt 8 := sub(n, 1)
  let amount : Amount := cast(Amount, n)
  let tag : Label := cast(Label, label)
  output plain : UInt 8 := let n := cast(UInt 8, 9) in y
  output both : UInt 16 := let n := cast(UInt 8, 9) in cast(UInt 16, add(y, n))
  output nominal : Amount := let n := cast(Amount, 9) in amount
  output field : Label := let label := cast(Label, 9) in tag
  output free : UInt 8 := let n := cast(UInt 8, 9) in let n_local0 := y in n_local0
  output taken : UInt 16 := let n := cast(UInt 8, 9) in cast(UInt 16, add(y, n_local0))
end

#guard (hiddenInputs.run context [("n", .uint 255 4), ("label", .native 6),
    ("n_local0", .uint 255 2)]).toOption.map (·.map (·.2)) ==
  some [.uint 255 3, .uint 65535 12, .uint 255 4, .native 6, .uint 255 3, .uint 65535 5]

-- Two statements may bind the same name inside their values.
noctium_witness_circuit twoLets where
  public a : Native
  let doubled := let x := a in add(x, x)
  output first : Native := let x := doubled in x
  output second : Native := let x := add(doubled, a) in x
end

#guard outputsOf twoLets [("a", 4)] == some [8, 12]

noctium_contract HiddenOutput where
  cell total : Native
  entry store uses twoLets where
    write total := let a := cast(Native, 9) in first
  end
end

#guard storedBy HiddenOutput [("a", 4)] 6 == some 8

/-! A call commitment binds its fields to generated names. Inputs may already have those names. -/

noctium_circuit calleeInputs where
  private first : UInt 8
  private second : UInt 8
end

noctium_contract Callee where
  cell total : UInt 8
  entry store uses calleeInputs arguments [first, second] where
    write total := disclose(first)
  end
end

noctium_circuit commitment where
  public opening : Native
  public _noctium_call_0_0 : UInt 8
  public _noctium_call_1_0 : UInt 8
  output result : Native := callCommitment(Callee, "store", opening,
    [_noctium_call_0_0, _noctium_call_1_0], [])
end

-- The stand-in hash writes the hashed fields as decimal digits.
#guard (commitment.run
    {context with transientHash := fun fields => .ok (fields.foldl (10 * · + ·) 0)}
    [("opening", .native 7), ("_noctium_call_0_0", .uint 255 5),
      ("_noctium_call_1_0", .uint 255 6)]).toOption.map (·.map (·.2)) == some [.native 756]

/-! The equality of empty byte strings binds both operands, and an operand may contain another. -/

noctium_circuit nestedEquality where
  public x : Bytes 0
  public y : Bytes 0
  output same : Bool := eq(ite(eq(x, y), x, y), ite(eq(y, x), y, x))
end

#guard (nestedEquality.run context [("x", .bytes 0 []), ("y", .bytes 0 [])]).toOption.map
  (·.map (·.2)) == some [.bool yes]

end BinderScopes
