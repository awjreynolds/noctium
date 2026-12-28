import proofs.SDKConstructorInspectPolicy

/-! Dedicated source obligations for the constructor embedded in the inspect
plan. There is no constructor Entrypoint.run or separate constructor circuit.
The source domain is one UInt16 parameter carrying an arbitrary natural,
including noncanonical values. Host parsing is a separate boundary. -/
namespace Noctium.SDKInitializerVerification

open SDKConstructorInspectVerification (subject inputs ledger result initial)

/-- Bind the complete constructor, including the explicit disclosure node
and absence of collection actions and witnesses. Ignore only the source span. -/
def Declared : Prop :=
  ConstructorPreflight.name = "ConstructorPreflight" ∧
  ConstructorPreflight.state.map (fun s => (s.name, s.kind, s.sealed)) =
    [("initialAmount", .cell (.uint 65535), Bool.true), ("spent", .cell .bool, Bool.false)] ∧
  ∃ span : SourceSpan, ConstructorPreflight.constructor = some {
    parameters := [⟨"seedValue", .scalar (.uint 65535)⟩]
    initializers := [
      ⟨"initialAmount", .scalar (.uint 65535),
        .scalar (.disclose span (.ref (ty := .uint 65535) "seedValue"))⟩,
      ⟨"spent", .scalar .bool, .scalar (.bool Bool.false)⟩] }

def initializeContract (contract : Contract) (ctx : EvalContext) (env : EvalEnv) :
    Except String LedgerState := do
  let some ctor := contract.constructor | throw "missing constructor"
  ctor.run ctx env contract.state

def evaluate (ctx : EvalContext) (seed : Nat) : Except String LedgerState :=
  initializeContract ConstructorPreflight ctx [("seedValue", .uint 65535 seed)]

/-- Successful initialization discloses the whole seed. An out-of-range
input releases a common rejection outcome and no amount. -/
def release (seed : Nat) : Option Nat := if seed ≤ 65535 then some seed else none

def Functional : Prop :=
  Declared ∧ ∀ (ctx : EvalContext), ctx.modulus = Field.modulus →
    (∀ (seed : Nat) (after : LedgerState),
      evaluate ctx seed = .ok after ↔
        ∃ n : Fin 65536, seed = n.val ∧ after = ledger n Bool.false) ∧
    (∀ seed : Nat, 65535 < seed →
      evaluate ctx seed = .error "noncanonical value 'seedValue'") ∧
    (∀ (seed : Fin 65536) (after : LedgerState), evaluate ctx seed.val = .ok after →
      initial after ∧
      subject.entry.run ctx (inputs Bool.true) after = .ok (result seed, ledger seed Bool.true) ∧
      subject.entry.run ctx (inputs Bool.true) (ledger seed Bool.true) =
        .error "state transition guard failed")

/-- Compare complete source outcomes, including failures. This boundary
does not cover host input parsing, logs, proofs, deployment or settlement. -/
def Privacy : Prop :=
  ∀ (ctx : EvalContext), ctx.modulus = Field.modulus →
  ∀ left right : Nat, evaluate ctx left = evaluate ctx right ↔ release left = release right

end Noctium.SDKInitializerVerification
