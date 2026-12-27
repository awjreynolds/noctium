import scripts.proofs.FoundationSourceSyntax
import proofs.PrivateClaimElaboration
import proofs.BoundedScalarsElaboration

/-! Independent interpretation of the two reviewed source fragments.
The grammar and expression forms below are limited to these fixtures. -/
namespace Noctium.FoundationSourceBridge

open FoundationSourceSyntax

private def ident : Lean.Name → Option String
  | .str .anonymous s => some s
  | _ => none

private def ty : TypeSyntax → Option Ty
  | .native => some .native
  | .bool => some .bool
  | .uint 8 => some (.uint (2 ^ 8 - 1))
  | .uintRange 511 => some (.uint (511 - 1))
  | _ => none

private def field : StateField → Option StateDecl
  | .cell name type => do return { name := ← ident name, kind := .cell (← ty type) }
  | .map name key value => do return { name := ← ident name, kind := .map (← ty key) (← ty value) }
  | .claimConstructor => none

private abbrev Locals := List (Lean.Name × Expr .native)

private def nativeRef (locals : Locals) (ref : Lean.Name) : Option (Expr .native) := do
  if let some e := locals.lookup ref then return e
  return .ref (← ident ref)

private def native (locals : Locals) : Expression → Option (Expr .native)
  | .reference ref => nativeRef locals ref
  | .poseidon domain (.reference a) (.reference b) => do
    return .poseidon2 domain (← nativeRef locals a) (← nativeRef locals b)
  | .select (.reference c) (.reference a) (.reference b) => do
    return .select (.ref (← ident c)) (← nativeRef locals a) (← nativeRef locals b)
  | _ => none

private structure Builder where
  circuit : Circuit
  locals : Locals := []
  sum : Option (Lean.Name × Expr (.uint 510)) := none

private def append (b : Builder) (stmt : CircuitStatement) : Option Builder := do
  let c := b.circuit
  match stmt with
  | .input visible name type =>
    let arg : Input := ⟨← ident name, ← ty type, if visible then .«public» else .«private», {}⟩
    return { b with circuit := { c with inputs := c.inputs ++ [arg] } }
  | .binding name .native rhs =>
    return { b with locals := (name, ← native b.locals rhs) :: b.locals }
  | .binding name (.uintRange 511) (.add (.reference left) (.reference right)) =>
    let sum := Expr.uadd (Expr.ref (← ident left) : Expr (.uint 255))
      (Expr.ref (← ident right) : Expr (.uint 255))
    return { b with sum := some (name, sum), circuit := { c with constraints := c.constraints ++ [.eq sum sum] } }
  | .assertion (.equal (.reference left) (.reference right)) =>
    let check : Expr .bool ← match b.sum with
      | some (variableName, sum) => do
        guard (variableName == left)
        pure (.eq sum (.ref (← ident right)))
      | none => do pure (.eq (← nativeRef b.locals left) (← nativeRef b.locals right))
    return { b with circuit := { c with constraints := c.constraints ++ [check] } }
  | .result name type (.reference value) =>
    let resultDecl : Output := ⟨← ident name, ← ty type, .ref (← ident value), {}⟩
    return { b with circuit := { c with outputs := c.outputs ++ [resultDecl] } }
  | _ => none

private def ledger (fields : List StateDecl) : LedgerEffect → Option Effect
  | .read name destination => do
    let key ← ident name
    let some decl := fields.find? (·.name == key) | none
    let .cell t := decl.kind | none
    return .readCell key (← ident destination) t
  | .require (.equal (.reference left) (.reference right)) => do
    return .require (.eq (.ref (← ident left) : Expr .native) (.ref (← ident right)))
  | .require (.equal (.reference name) (.number n)) => do
    return .require (.eq (.ref (← ident name) : Expr (.uint 510)) (.uint 510 n))
  | .write name (.reference value) => do
    return .writeCell (← ident name) (.uint 510) (.ref (← ident value))
  | .absent name (.reference key) => do
    return .requireAbsent (← ident name) .native (.ref (← ident key))
  | .insert name (.reference key) .trueLiteral => do
    return .writeMap (← ident name) .native .bool (.ref (← ident key)) (.bool Bool.true)
  | _ => none

def interpret (p : Program) : Option Contract := do
  guard (p.entryCircuit == p.circuitName)
  let (declarations, ctor) : List StateField × Constructor := match p.fields.reverse with
    | .claimConstructor :: rest => (rest.reverse, {
        parameters := [⟨"root", .scalar .native⟩, ⟨"campaign", .scalar .native⟩]
        initializers := [
          ⟨"acceptedRoot", .scalar .native, .scalar (.ref (ty := .native) "root")⟩,
          ⟨"campaignId", .scalar .native, .scalar (.ref (ty := .native) "campaign")⟩] })
    | _ => (p.fields, {})
  let state ← declarations.mapM field
  let b ← p.statements.foldlM append { circuit := { name := ← ident p.circuitName } }
  let effects ← p.effects.mapM (ledger state)
  let op : Entrypoint := { name := ← ident p.entryName, circuit := b.circuit, effects, effectGuards := List.replicate effects.length none }
  return { name := ← ident p.contractName, state, «constructor» := some ctor, entrypoints := [op] }

set_option maxRecDepth 8192 in
theorem bounded : interpret boundedScalars = some (BoundedScalarsElaboration.eraseLocations BoundedScalars) := by
  rw [BoundedScalarsElaboration.exact_declaration]
  with_unfolding_all rfl

set_option maxRecDepth 8192 in
theorem claim : interpret privateClaim = some (PrivateClaimElaboration.eraseLocations PrivateClaim) := by
  rw [PrivateClaimElaboration.exact_declaration]
  with_unfolding_all rfl

end Noctium.FoundationSourceBridge
