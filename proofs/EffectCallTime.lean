import proofs.EffectCallDecides

namespace Noctium.EffectCall

open Verification NativeRelation
open OpenZeppelinPort.ConfidentialTokenNative (Coordinates)
open Backend.Impact (expressionNames)

/-- Reports whether a later guard, assertion or effect operand uses the comparison. -/
private def usesTime (name : String) (item : Conditional) : _root_.Bool :=
  item.2.any (fun e => (expressionNames e).contains name) ||
    match item.1 with
    | .require e => (expressionNames e).contains name
    | .requireAbsent _ _ key => (expressionNames key).contains name
    | effect => (operands effect).any fun e => (expressionNames e.2).contains name

/-- Requires a later use of every block comparison result. -/
def usesComparisons (call : Entrypoint) : _root_.Bool :=
  let items := conditional call
  items.zipIdx.all fun (item, i) => match item.1 with
    | .blockTimeCompare name .. =>
      (items.drop (i + 1)).any (usesTime name) ||
        call.returns.any fun out => (expressionNames out.value).contains name
    | _ => Bool.true

/-- Allows only used block time comparisons to read the query context. -/
def timed (call : Entrypoint) : _root_.Bool :=
  usesComparisons call && (conditional call).all fun item => match item.1 with
    | .blockTimeCompare .. => Bool.true
    | effect => !contextual effect

/-- Checks the circuit for every ledger second, including calls with no time reads. -/
def checkAt (decls : List StateDecl) (call : Entrypoint) (circuit : ArtifactBytes.Bytes) :
    _root_.Bool :=
  checkIn decls call circuit && timed call

/-- Places the ledger second in slot two of the weak query array below the effects. -/
def queryAt (ctx : EvalContext) (second : Fin (2 ^ 64)) (effects indices : Node)
    (rest : List Node) : List (_root_.Bool × Node) :=
  [(Bool.false, effects),
    (Bool.false, .array (addressNode ctx :: indices :: .cell (countCell second.val) :: rest))]

variable {decls : List StateDecl} {call : Entrypoint} {circuit : ArtifactBytes.Bytes}
  {ctx : EvalContext} {state : LedgerState} {xs : List Node} {out : Outcome}

private theorem checked_in (checked : checkAt decls call circuit = Bool.true) :
    checkIn decls call circuit = Bool.true := by
  rw [checkAt, Bool.and_eq_true] at checked
  exact checked.1

private theorem surrounds_at (second : Fin (2 ^ 64)) (effects indices : Node) (rest : List Node) :
    Surrounds { ctx with blockTimeSeconds := some second.val }
      (queryAt ctx second effects indices rest) := by
  refine ⟨_, _, _, _, rfl, rfl, ?_⟩
  simp [timeNode, timeAt, second.isLt]

/-- At every block second the circuit and the typed source accept exactly the same outcomes. -/
theorem iff_source_at (checked : checkAt decls call circuit = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState decls state = some xs)
    (second : Fin (2 ^ 64)) (effects indices : Node) (rest : List Node) :
    let atBlock := { ctx with blockTimeSeconds := some second.val }
    AcceptedIn circuit atBlock hash (queryAt ctx second effects indices rest) xs state.events out ↔
      Called decls call atBlock state out :=
  iff_source_in (ctx := { ctx with blockTimeSeconds := some second.val })
    (checked_in checked) modulus law hash
    (surrounds_at (ctx := ctx) second effects indices rest) encoded

/-- For fixed caller arguments, only the outcome at the ledger second is accepted. -/
theorem decides_at {env : EvalEnv} (checked : checkAt decls call circuit = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState decls state = some xs) (offered : offers call.circuit.inputs env = Bool.true)
    (second : Fin (2 ^ 64)) (effects indices : Node) (rest : List Node) :
    let atBlock := { ctx with blockTimeSeconds := some second.val }
    (Passes call env out.streams ∧
      AcceptedIn circuit atBlock hash (queryAt ctx second effects indices rest) xs state.events out) ↔
      outcome decls call atBlock state env = some out :=
  decides_in (ctx := { ctx with blockTimeSeconds := some second.val })
    (checked_in checked) modulus law hash
    (surrounds_at (ctx := ctx) second effects indices rest) encoded offered

end Noctium.EffectCall
