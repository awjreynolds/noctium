import Noctium.Frontend
import Noctium.Verification.HelperCertificate

/-!
Pure helpers and readable circuits checked against their compiled circuits. The
programs cover aggregate construction, projection, equality and defaults, vector
indexing, early return and folds. The runs evaluate source and circuit.
-/

open scoped Noctium
open Noctium Noctium.Helpers
open Noctium.Verification HelperCertificate

namespace HelperLoweringPure

abbrev small : Ty := .uint 255

private def limits : Types.CompositeType := .structure "Limits"
private def nothing : Types.CompositeType := .structure "Nothing"
private def nested : Types.CompositeType := .structure "Nested"
private def maybe : Types.CompositeType := .enumeration "Maybe"
private def either : Types.CompositeType := .enumeration "Either"

private def shapes : Types.CompositeEnv := {
  structures := [
    {id := "Limits", fields := [{name := "count", type := .scalar small},
      {name := "enabled", type := .scalar .bool}, {name := "memo", type := .bytes 4}]},
    {id := "Nothing", fields := [{name := "unit", type := .unit},
      {name := "items", type := .vector 0 (.scalar .native)}]},
    {id := "Nested", fields := [{name := "limits", type := limits},
      {name := "empty", type := nothing}, {name := "side", type := either}]}],
  enumerations := [
    {id := "Maybe", variants := [{name := "none", fields := []},
      {name := "some", fields := [{name := "value", type := .scalar small}]}]},
    {id := "Either", variants := [
      {name := "left", fields := [{name := "value", type := .scalar .native}]},
      {name := "right", fields := [{name := "flag", type := .scalar .bool},
        {name := "extra", type := .scalar (.uint 3)}]}]}]}

private def scalars : List (String × ResultType) → List (String × Ty) :=
  List.filterMap fun
    | (name, .scalar ty) => some (name, ty)
    | _ => none

private def aggregates : List (String × ResultType) → List (String × Types.CompositeType) :=
  List.filterMap fun
    | (name, .composite type) => some (name, type)
    | (name, .unit) => some (name, .unit)
    | _ => none

private def pure (parameters : List (String × ResultType)) (result : ResultType)
    (body : List Statement) (helpers : List Declaration := []) : Helpers.Program := {
  composites := shapes,
  declarations := {
    id := ⟨0, 0⟩, name := "main", result, body,
    parameters := parameters.map fun (name, type) =>
      ⟨name, match type with | .scalar ty => ty | _ => .native⟩,
    compositeParameters := aggregates parameters} :: helpers,
  exports := [{
    name := "main", target := ⟨0, 0⟩,
    inputs := (scalars parameters).map fun (name, ty) => {name, ty, visibility := .public},
    compositeInputs := (aggregates parameters).map fun (name, type) =>
      {name, type, visibility := .public}}]}

private def compiled (program : Helpers.Program) : Circuit :=
  match Helpers.compile program "main" with
  | .ok circuit => circuit
  | .error _ => {name := ""}

private def refusal (source : Helpers.Program) (circuit : Circuit) : String :=
  match inspectCircuit source "main" circuit with
  | .ok _ => "accepted"
  | .error reason => reason

private def hash : HelperSource.Hash := fun domain left right =>
  .ok ((domain + 3 * left + 5 * right) % Field.modulus)

/-- Run source and circuit. `none` is a rejection by both. -/
private def execute (program : Helpers.Program) (values : EvalEnv) (name : String := "main")
    (circuit : Circuit := compiled program) : Except String (Option (List Nat)) :=
  let context : EvalContext := {modulus := Field.modulus, poseidon2 := hash}
  match HelperSource.run program name hash values {}, circuit.run context values with
  | .ok (result, _), .ok outputs =>
    if outputs == named (shape circuit.outputs) result.leaves then .ok (some result.leaves)
    else .error "different results"
  | .error (.failed _), .error _ => .ok none
  | .error (.unsupported message), _ | .ok _, .error message
  | .error (.failed message), .ok _ => .error message

/-- Check a program, then run it on one number per circuit input. -/
private def gives (program : Helpers.Program) (numbers : List Nat) (wanted : Option (List Nat)) :
    _root_.Bool :=
  let circuit := compiled program
  refusal program circuit == "accepted" && circuit.inputs.length == numbers.length &&
    match execute program (named (shape' circuit) numbers) with
    | .ok found => found == wanted
    | .error _ => _root_.Bool.false
where
  shape' (circuit : Circuit) := circuit.inputs.map fun input => (input.name, input.ty)

/-! ### Projection, construction and nesting -/

private def count := pure [("x", .composite limits)] (.scalar small)
  [.return (some (.project (.ref "x") (.field "count")))]

#guard gives count [255, 1, 1, 2, 3, 4] (some [255])
#guard gives count [256, 1, 1, 2, 3, 4] none
-- Leaves the helper does not read are still checked.
#guard gives count [5, 2, 1, 2, 3, 4] none
#guard gives count [5, 1, 1, 2, 3, 256] none

private def build := pure [("a", .scalar small), ("b", .scalar .bool)] (.composite limits)
  [.return (some (.composite limits
    [.ref "a", .ref "b", .native 0, .native 1, .native 2, .native 255]))]

#guard gives build [7, 1] (some [7, 1, 0, 1, 2, 255])
#guard gives build [256, 1] none

private def echo := pure [("x", .composite nested)] (.composite nested) [.return (some (.ref "x"))]

#guard gives echo [1, 0, 0, 0, 0, 0, 0, 9, 0] (some [1, 0, 0, 0, 0, 0, 0, 9, 0])
#guard gives echo [1, 0, 0, 0, 0, 0, 1, 1, 3] (some [1, 0, 0, 0, 0, 0, 1, 1, 3])
#guard gives echo [1, 0, 0, 0, 0, 0, 1, 1, 4] none
-- A `left` value with something in the second payload leaf.
#guard gives echo [1, 0, 0, 0, 0, 0, 0, 9, 1] none

/-! ### Equality and aggregates without leaves -/

private def same := pure [("x", .composite limits), ("y", .composite limits)] (.scalar .bool)
  [.return (some (.eq (.ref "x") (.ref "y")))]

#guard gives same [1, 0, 1, 2, 3, 4, 1, 0, 1, 2, 3, 4] (some [1])
#guard gives same [1, 0, 1, 2, 3, 4, 1, 0, 1, 2, 3, 5] (some [0])
#guard gives same [1, 0, 1, 2, 3, 4, 1, 2, 1, 2, 3, 4] none

private def empty := pure [("x", .composite nothing), ("y", .composite nothing)] (.scalar .bool)
  [.return (some (.eq (.ref "x") (.ref "y")))]

#guard gives empty [] (some [1])
#guard gives (pure [("x", .composite nested)] (.composite nothing)
  [.return (some (.project (.ref "x") (.field "empty")))]) [1, 0, 0, 0, 0, 0, 0, 9, 0] (some [])
#guard gives (pure [("x", .unit)] .unit [.return none]) [] (some [])

/-! ### Enums and their defaults -/

private def some' := pure [("a", .scalar small)] (.composite maybe)
  [.return (some (.composite maybe [.native 1, .cast .native (.ref "a")]))]

private def none' (payload : Term) := pure [("a", .scalar small)] (.composite maybe)
  [.return (some (.composite maybe [.native 0, payload]))]

#guard gives some' [255] (some [1, 255])
#guard gives (none' (.native 0)) [255] (some [0, 0])
-- An empty variant with a payload fails in both.
#guard gives (none' (.cast .native (.ref "a"))) [255] none
#guard gives (none' (.cast .native (.ref "a"))) [0] (some [0, 0])

private def left := pure [("x", .composite either)] (.scalar .native) [.return (some
  (.ite (.eq (.project (.ref "x") .enumTag) (.native 0))
    (.project (.ref "x") (.enumField "left" "value")) (.native 9)))]

#guard gives left [0, 5, 0] (some [5])
#guard gives left [1, 1, 3] (some [9])
#guard gives left [2, 0, 0] none
-- Without the tag test, reading the wrong variant fails.
#guard gives (pure [("x", .composite either)] (.scalar .native)
  [.return (some (.project (.ref "x") (.enumField "left" "value")))]) [1, 1, 3] none

-- The payload leaf holds the asserted number, so only the tag makes this fail.
private def asserted (result : ResultType) (value : Term) :=
  pure [("x", .composite either)] result [
    .assert (.eq (.project (.ref "x") (.enumField "left" "value")) (.native 1)),
    .return (some value)]

#guard gives (asserted (.scalar .native) (.native 7)) [0, 1, 0] (some [7])
#guard gives (asserted (.scalar .native) (.native 7)) [1, 1, 0] none
#guard gives (asserted (.composite either) (.ref "x")) [0, 1, 0] (some [0, 1, 0])
#guard gives (asserted (.composite either) (.ref "x")) [1, 1, 0] none

-- An argument that fails, for a helper that ignores it.
private def ignored := pure [("x", .composite either)] (.scalar .native)
  [.return (some (.call "seven" [.project (.ref "x") (.enumField "left" "value")]))]
  [{id := ⟨0, 1⟩, name := "seven", parameters := [⟨"value", .native⟩],
    result := .scalar .native, body := [.return (some (.native 7))]}]

#guard gives ignored [0, 1, 0] (some [7])
#guard gives ignored [1, 1, 0] none

/-! ### Vector indexes and early return -/

private def pick := pure [("v", .composite (.vector 3 (.scalar small))), ("i", .scalar .native)]
  (.scalar small) [.return (some (.index (.ref "v") (.ref "i")))]

#guard gives pick [2, 10, 20, 30] (some [30])
#guard gives pick [3, 10, 20, 30] none

private def early := pure [("a", .scalar .native), ("b", .scalar .bool)] (.scalar .native) [
  .branch (.ref "b") [.return (some (.ref "a"))] [.assert (.eq (.ref "a") (.native 3))],
  .return (some (.native 9))]

#guard gives early [4, 1] (some [4])
#guard gives early [3, 0] (some [9])
#guard gives early [4, 0] none

#guard gives (pure [("a", .scalar .native), ("b", .scalar .native)] (.scalar .native)
  [.return (some (.poseidon2 7 (.ref "a") (.binary .mul (.ref "a") (.ref "b"))))])
  [2, 5] (some [63])

/-! ### Local scopes and loops of assertions -/

-- One declaration cannot bind a name twice in one scope, so only calls shadow.
#guard match Helpers.compile (pure [("a", .scalar small)] (.scalar small)
    [.bind "a" (.scalar small) (.uint 255 1), .return (some (.ref "a"))]) "main" with
  | .error diagnostic => diagnostic.message == "duplicate helper value 'a'"
  | .ok _ => _root_.Bool.false

private def locals := pure [("a", .scalar small)] (.scalar small) [
  .branch (.eq (.ref "a") (.uint 255 9)) [.bind "x" (.scalar small) (.uint 255 0)]
    [.bind "x" (.scalar small) (.uint 255 1), .assert (.eq (.ref "x") (.uint 255 1))],
  .bind "x" (.scalar small) (.cast small (.binary .add (.ref "a") (.uint 255 1))),
  .return (some (.ref "x"))]

#guard gives locals [9] (some [10])
#guard gives locals [4] (some [5])
#guard gives locals [255] none

-- A loop that only asserts keeps its own lowering instead of being expanded.
private def asserts (start stop : Nat) := pure [("a", .scalar .native)] (.scalar .native) [
  .forRange "i" start stop [.assert (.eq (.eq (.ref "a") (.ref "i")) (.bool _root_.Bool.false))],
  .return (some (.ref "a"))]

#guard [0, 4].all fun value => gives (asserts 1 4) [value] (some [value])
#guard [1, 2, 3].all fun value => gives (asserts 1 4) [value] none
#guard gives (asserts 3 3) [3] (some [3])

/-! ### Another program's circuit is refused -/

#guard refusal count (compiled (pure [("x", .composite limits)] (.scalar small)
  [.return (some (.cast small (.project (.ref "x") (.field "enabled"))))])) ==
  "returned values differ"
#guard refusal same (compiled (pure [("x", .composite limits), ("y", .composite limits)]
  (.scalar .bool) [.return (some (.eq (.project (.ref "x") (.field "count"))
    (.project (.ref "y") (.field "count"))))])) ==
  "returned values differ"
#guard refusal empty (compiled (pure [("x", .composite nothing), ("y", .composite nothing)]
  (.scalar .bool) [.return (some (.bool _root_.Bool.false))])) ==
  "returned values differ"
#guard refusal some' (compiled (none' (.native 0))) ==
  "returned values differ"
#guard refusal left (compiled (pure [("x", .composite either)] (.scalar .native)
  [.return (some (.project (.ref "x") (.enumField "left" "value")))])) ==
  "only the target fails: circuit constraint failed"
#guard refusal pick {compiled pick with constraints := []} ==
  "only the source fails: value exceeds its unsigned bound"
#guard refusal echo {compiled echo with constraints := []} ==
  "only the source fails: value exceeds its unsigned bound"

/-! ### Readable circuits -/

private def steps : Helpers.Program := {
  declarations := [{
    id := ⟨0, 0⟩, name := "step", parameters := [⟨"acc", small⟩, ⟨"part", small⟩],
    result := .scalar small,
    body := [.return (some (.cast small (.binary .add (.ref "acc") (.ref "part"))))]}]}

noctium_witness_circuit total with steps where
  public a : UInt 8
  public b : UInt 8
  public c : UInt 8
  let first : UInt 8 := uint(0)
  let parts := vector(a, b, c)
  let sum : UInt 8 := fold(first, [parts], fun acc part => invoke(step, [acc, part]))
  output total : UInt 8 := disclose(sum)
end

private def totalName := "noctium.witness-circuit.HelperLoweringPure.total.v1"

#guard (inspectCircuit total.__program totalName total).isOk

private def totalOf (a b c : Nat) : Except String (Option (List Nat)) :=
  execute total.__program (named [("a", small), ("b", small), ("c", small)] [a, b, c])
    totalName total

#guard totalOf 1 2 3 matches .ok (some [6])
#guard totalOf 100 100 55 matches .ok (some [255])
-- The last step of the fold overflows.
#guard totalOf 100 100 56 matches .ok none

end HelperLoweringPure
