import Noctium.Compiler

namespace HostLimits
open Noctium Noctium.Helpers

private def native : ResultType := .scalar .native
private def byte : ResultType := .scalar (.uint 255)
private def wide : ResultType := .scalar (.uint 65535)
private def input : List Parameter := [{name := "x", ty := .uint 255}]
private def seven : Statement := .return (some (.native 7))

private def helper (number : Nat) (body : List Statement) (result : ResultType := native)
    (parameters : List Parameter := input) : Declaration :=
  {id := ⟨0, number⟩, name := s!"g{number}", parameters, result, body}

private def provider (number : Nat) (parameters : List WitnessParameter := [])
    (result : ResultType := .unit) (capability : String := "private") : WitnessSignature :=
  {name := s!"w{number}", operation := s!"test.w{number}.v1", capability, parameters, result}

/-- Returns a program whose export has these statements after its helpers. -/
private def program (helpers : List Declaration) (body : List Statement)
    (witnesses : List WitnessSignature := []) (parameters : List Parameter := input) : Program :=
  let number := helpers.length
  {witnesses, declarations := helpers ++ [helper number (body ++ [seven]) native parameters]
   exports := [{name := "run", target := ⟨0, number⟩, inputs := parameters.map fun parameter =>
     {name := parameter.name, ty := parameter.ty, visibility := .«private»}}]}

private def calls (number count : Nat) : List Statement :=
  (List.range count).map fun index => .bind s!"y{index}" native (.call s!"g{number}" [.ref "x"])

private def nest (depth : Nat) (wrap : Helpers.Term → Helpers.Term) (value : Helpers.Term) :
    Helpers.Term :=
  (List.range depth).foldl (fun value _ => wrap value) value

private def nesting (depth : Nat) : Program :=
  program [helper 0 [.return (some (.ref "x"))] byte]
    [.bind "y" byte (nest depth (fun value => .call "g0" [value]) (.ref "x"))]

private def expandedDepth (casts : Nat) : Program :=
  let value := nest casts (.cast .native)
  program [helper 0 [.return (some (value (.ref "x")))],
      helper 1 [.return (some (value (.call "g0" [.ref "x"])))]]
    [.branch (.bool .true) (calls 1 1) (calls 1 1)]

private def added (leaf : Helpers.Term) : Nat → Helpers.Term
  | 0 => leaf
  | depth + 1 => .binary .add (added leaf depth) (added leaf depth)

private def expandedNodes (count : Nat) : Program :=
  let sum := fun number depth =>
    Statement.return (some (added (.call s!"g{number}" [.ref "x"]) depth))
  program [helper 0 [seven] native [{name := "x", ty := .uint 65535}], helper 1 [sum 0 5],
    helper 2 [sum 1 2]] (calls 2 count)

private def analysis (count : Nat) : Program :=
  let sums := (List.range 4).map fun index =>
    Statement.bind s!"s{index}" native (added (.native 1) 7)
  let chain := (List.range 4).map fun index => helper (index + 2)
    [.branch (.bool .true) (calls (index + 1) 1) [], seven]
  program (helper 0 (sums ++ [seven]) :: helper 1 (calls 0 count ++ [seven]) :: chain) (calls 5 1)

private def literal (size : Nat) : Helpers.Term :=
  .bytes (.bytesLiteral size (List.replicate size 0)) []

private def planBytes (count : Nat) : Program :=
  program [] ((List.range count).map fun index =>
    .bind s!"b{index}" (.scalar (.bytes 16384)) (literal 16384))

private def longText (count : Nat) : Program :=
  let bytes : ResultType := .scalar (.bytes 16384)
  let same := helper 0 [.return (some (.ref "b"))] bytes [{name := "b", ty := .bytes 16384}]
  program [same] ((List.range count).map fun index =>
    .bind s!"b{index}" bytes (nest 40 (fun value => .call "g0" [value]) (literal 16384)))

private def ask (count : Nat) : Statement :=
  .forRange "index" 0 count [.evaluate (.witnessCall "ask" "w0" [.ref "index"])]

private def store (number : Nat) : Statement :=
  .stage s!"store{number}" s!"noctium/cells/{number}" byte (.ref "x")

private def requests (count : Nat) (stored : Nat := 0) : Program :=
  program [] (ask count :: (List.range stored).map store)
    [provider 0 [{name := "index", type := native}]]

private def stagedCells (count : Nat) : Program := program [] ((List.range count).map store)

private def arguments (count : Nat) : Program :=
  let parameters := (List.range count).map fun index =>
    ({name := s!"p{index}", type := byte} : WitnessParameter)
  program [] [.evaluate (.witnessCall "ask" "w0" (List.replicate count (.ref "x")))]
    [provider 0 parameters]

private def witnesses (count : Nat) : Program :=
  program [] (.stage "private" "noctium/cells/0" byte (.ref "x") ::
    (List.range count).map fun index => .evaluate (.witnessCall s!"ask{index}" s!"w{index}" []))
    ((List.range count).map fun index => provider index)

private def argumentBytes (size : Nat) : Program :=
  program [] [.evaluate (.witnessCall "ask" "w0" [.ref "b"])]
    [provider 0 [{name := "value", type := .scalar (.bytes size)}]]
    [{name := "b", ty := .bytes size}]

private def resultBytes (size : Nat) : Program :=
  program [] [.evaluate (.witnessCall "ask" "w0" [])] [provider 0 [] (.scalar (.bytes size))]

private def stagedBytes (size : Nat) : Program :=
  program [] [.stage "store" "noctium/cells/0" (.scalar (.bytes size)) (.ref "b")] []
    [{name := "b", ty := .bytes size}]

private structure Row where
  name : String
  below : Program
  above : Program
  message : String

private def ofHost (name : String) (program : Nat → Program) (limit : Nat) (message : String) :
    Row := ⟨name, program limit, program (limit + 1), message⟩

private def rows : List Row := [
  ofHost "nesting" nesting 60 "the host limit of 127 nested JSON values",
  ofHost "plan-text" longText 5 "and the host limit is 8388608 bytes",
  ofHost "plan-bytes" planBytes 31 "byte limit exceeded",
  ofHost "expanded-depth" expandedDepth 32 "helper resource limit exceeded: expanded depth",
  ofHost "expanded-nodes" expandedNodes 20 "helper resource limit exceeded: expanded nodes",
  ofHost "analysis" analysis 20 "helper resource limit exceeded: expanded depth",
  ofHost "requests" requests 1201 "more often than the host limit of 1201 requests",
  ofHost "requests-and-store" (requests · 1) 1200
    "with the store of its staged cells it asks the wallet more often",
  ofHost "staged-cells" stagedCells 64 "more private cells than the host limit of 64",
  ofHost "arguments" arguments 64 "helper resource limit exceeded",
  ofHost "witnesses" witnesses 32 "helper resource limit exceeded: typed witness declarations",
  ⟨"argument-bytes", argumentBytes 32450, argumentBytes 32700, "the host limit is 65536 bytes"⟩,
  ⟨"result-bytes", resultBytes 32750, resultBytes 32760, "the host limit is 65536 bytes"⟩,
  ⟨"staged-bytes", stagedBytes 32450, stagedBytes 32700, "the host limit is 65536 bytes"⟩]

/-- Returns the text of the control plan that the compiler gives the host. -/
private def text (program : Program) : Except Diagnostic String := do
  HostLimits.planText (← Witness.compile program "run" "run").plan

private def check (directory : System.FilePath) (row : Row) : IO Unit := do
  match text row.below with
  | .error error => throw <| IO.userError s!"{row.name}: refused below the limit: {error.message}"
  | .ok text => IO.FS.writeFile (directory / s!"{row.name}.control.json") text
  match text row.above with
  | .ok _ => throw <| IO.userError s!"{row.name}: accepted above the limit"
  | .error error =>
    unless (error.message.splitOn row.message).length == 2 do
      throw <| IO.userError s!"{row.name}: refused for another reason: {error.message}"

/-- Writes one plan just below each limit and refuses one just above it. -/
def run (directory : System.FilePath) : IO Unit := do
  let mut wrong := #[]
  for row in rows do
    try check directory row catch error => wrong := wrong.push error.toString
  unless wrong.isEmpty do throw <| IO.userError ("\n".intercalate wrong.toList)
  IO.println s!"{rows.length} limits"

end HostLimits

def main : List String → IO Unit
  | [directory] => HostLimits.run directory
  | _ => throw <| IO.userError "give one directory"
