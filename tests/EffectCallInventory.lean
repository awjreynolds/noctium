import proofs.HelperCalls
import tests.CompositionInventory

/-! Mark the rows of the composition inventory that the whole-call theorems about state effects and
compiled helpers cover. Each entrypoint is lowered with the default options, and a row cites a
theorem only when its executable checks accept those bytes.
`scripts/check-compositions.py --effect-calls` compares the result with the recorded rows. -/

open Noctium (Entrypoint LedgerValueType StateDecl Ty)
open CompositionInventory

namespace EffectCallInventory

def claim : Claim := {
  id := "effect-call", direction := "both", scope := "default entrypoint artifact"
  cited := [cite% Noctium.EffectCall.iff_source, cite% Noctium.EffectCall.decides,
    cite% Noctium.EffectCall.check_applicable]}

/-- The source of this statement is the helper program, not the typed IR. -/
def helperClaim : Claim := {
  id := "helper-call", direction := "both", scope := "default artifact of a ledger helper"
  cited := [cite% Noctium.HelperCalls.bytes_follow_helper]}

/-- A call that reads the block time or the contract address. -/
def contextClaim : Claim := {
  id := "effect-call-context", direction := "both", scope := "default entrypoint artifact"
  cited := [cite% Noctium.EffectCall.iff_source_in, cite% Noctium.EffectCall.decides_in]
  openPremises := ["the ledger puts the block time and contract address of the source context \
    below the contract state"]}

def types (fields : Except String (List (String × Ty))) : Option (List Ty) :=
  (fields.map fun found => found.map Prod.snd).toOption

/-- The records of a state have the fields that the compiler lists. -/
def sameFields : LedgerValueType → Bool
  | .composite env type | .recordSet env type
  | .recordMapKey env type _ => same env type
  | .recordMapComposite keyEnv key valueEnv value => same keyEnv key && same valueEnv value
  | .list env type => compare env type (LedgerValueType.listElementFields env type)
  | .map _ value => sameFields value
  | .scalar _ | .counter | .set _ | .numberedSet _ | .merkleTree .. => true
where
  compare env type found :=
    Noctium.EffectCall.recordTypes env type == types found
  same env type := compare env type (LedgerValueType.cellRecordFields env type)

#guard sameFields (.numberedSet .native)

/-- The mark of a state whose record fields differ. One such row stops the producer. -/
def otherFields : String := "other-record-fields"

/-- The bytes of the default artifact. -/
def shipped (state : List StateDecl) (entry : Entrypoint) :
    Except Noctium.Diagnostic (List UInt8) :=
  (Noctium.Backend.Zkir.lowerEntrypoint state entry .rangeAndAssertions).map artifactBytes

def cite (claim : Claim) (covered : Bool) (unchanged : Bool) : Outcome :=
  .admitted (if covered then [claim.id] else []) unchanged

def judge (state : List StateDecl) (entry : Entrypoint) : Outcome :=
  match entrypointOutcome state entry, shipped state entry with
  | .refused message, _ => .refused message
  | .admitted _ unchanged, .ok bytes =>
    if Noctium.EffectCall.checkIn state entry bytes then
      let cited := if Noctium.EffectCall.check state entry bytes then claim else contextClaim
      if state.all fun d => d.kind.pathSchema.all sameFields then cite cited true unchanged
      else .admitted [otherFields] unchanged
    else cite claim false unchanged
  | .admitted .., .error diagnostic => .refused diagnostic.message

def helperJudge (program : Noctium.Helpers.Program) : List (String × Outcome) :=
  [("ledger helper", match ledgerOutcome program, ledgerEntrypoint program with
    | .refused message, _ => .refused message
    | .admitted _ unchanged, .ok entry =>
      let followed := Noctium.Verification.HelperCertificate.inspect program "main" entry
      match followed, shipped program.ledger entry with
      | .ok _, .ok bytes =>
        cite helperClaim (Noctium.EffectCall.check program.ledger entry bytes) unchanged
      | _, _ => cite helperClaim false unchanged
    | .admitted .., .error diagnostic => .refused diagnostic.message)]

def cites (id : String) (row : Row) : Bool :=
  match row.outcome with
  | .admitted claims _ => claims.contains id
  | .refused _ => false

def rows : Except String (List Row) := do
  let judged := parallel (← expressions) (expressionRows · judge) ++ (← allEffectRows judge) ++
    (← allHelperRows helperJudge)
  if let some row := judged.find? (cites otherFields) then
    throw s!"{row.toJson.compress}: the effect proofs and the compiler list other record fields"
  return judged.filter fun row => [claim, contextClaim, helperClaim].any (cites ·.id row)

#eval show IO Unit from do
  let some path ← IO.getEnv "EFFECT_CALL_ROWS"
    | throw (IO.userError "EFFECT_CALL_ROWS must name the output file")
  let lines := (← IO.ofExcept rows).map (·.toJson.compress)
  let claims := #[claim.toJson, contextClaim.toJson, helperClaim.toJson]
  let head := Lean.Json.mkObj [("claims", .arr claims)]
  IO.FS.writeFile path <| String.intercalate "\n" (head.compress :: lines.eraseDups) ++ "\n"

end EffectCallInventory
