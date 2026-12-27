import Noctium.Target
import Noctium.Verification.NativeState
import Noctium.Verification.NativeRelationJson
import Noctium.Verification.ImpactExpressionEvaluation

namespace Noctium.SDKInitializerRelation

open Lean Verification NativeRelation NativeState NativeRelationJson

/-- Decoded host expressions for the fixed UInt16 and Bool slots. No CALL
or proof preimage exists for this initializer. -/
structure Plan where
  parameter : String
  amountReference : String
  spentLiteral : _root_.Bool
  deriving DecidableEq

def plan : Plan := ⟨"seedValue", "seedValue", Bool.false⟩

private def slot (raw : Json) (name ty : String) (isSealed : _root_.Bool) : Except String Unit := do
  exactFields raw (if isSealed then ["name", "kind", "sealed"] else ["name", "kind"])
  ensure ((← stringField raw "name") == name) "initializer slot name"
  let kind ← raw.getObjVal? "kind"
  exactFields kind ["cell"]
  ensure ((← stringField kind "cell") == ty) "initializer slot type"
  if isSealed then ensure (← raw.getObjValAs? Bool "sealed") "initializer slot seal"

private def expression (raw : Json) (name ty : String) : Except String ImpactExpressionNode.Node := do
  exactFields raw ["state", "type", "value"]
  ensure ((← stringField raw "state") == name && (← stringField raw "type") == ty)
    "initializer target"
  let value ← raw.getObjVal? "value"
  exactFields value ["kind", "expression"]
  ensure ((← stringField value "kind") == "scalarExpression") "initializer expression kind"
  ImpactExpressionNode.decode (← value.getObjVal? "expression")

/-- Check the carrier identity and decode every constructor and state field.
The inspect entrypoint's operations and return semantics are separate. -/
def decode (raw : Json) : Except String Plan := do
  exactFields raw ["circuit", "constructor", "contractName", "entrypoint", "guards",
    "nativeCircuitFile", "operations", "reads", "returns", "schemaVersion", "state",
    "stateLayout", "target", "targetProfile"]
  ensure ((← naturalField raw "schemaVersion") == 1 &&
    (← stringField raw "contractName") == "ConstructorPreflight" &&
    (← stringField raw "entrypoint") == "inspect" &&
    (← stringField raw "nativeCircuitFile") == "ConstructorPreflight.inspect.zkir" &&
    (← stringField raw "target") == TargetProfile.current.name &&
    (← raw.getObjVal? "targetProfile") == toJson TargetProfile.current &&
    NativeRelationJson.currentLayout raw) "initializer carrier"
  let #[amount, spent] ← arrayField raw "state" | throw "initializer state layout"
  slot amount "initialAmount" "UIntRange<65536>" Bool.true
  slot spent "spent" "Bool" Bool.false
  let ctor ← raw.getObjVal? "constructor"
  exactFields ctor ["parameters", "initializers"]
  let #[arg] ← arrayField ctor "parameters" | throw "initializer parameter count"
  exactFields arg ["name", "type"]
  ensure ((← stringField arg "type") == "UIntRange<65536>") "initializer parameter type"
  let #[a, b] ← arrayField ctor "initializers" | throw "initializer count"
  let .reference source ← expression a "initialAmount" "UIntRange<65536>" | throw "initializer reference"
  let .bool flag ← expression b "spent" "Bool" | throw "initializer flag"
  return ⟨← stringField arg "name", source, flag⟩

def checked (raw : Json) : Bool :=
  match decode raw with
  | .ok p => decide (p = plan)
  | .error _ => false

theorem decode_checked {raw : Json} (ok : checked raw = true) :
    decode raw = .ok plan := by
  cases decoded : decode raw with
  | error reason => simp [checked, decoded] at ok
  | ok p =>
    have eq : p = plan := by simpa [checked, decoded] using ok
    rw [eq]

/-- Members of the parsed constructor argument map. The parser's treatment
of duplicate JSON object keys is outside the model. -/
abbrev Arguments := List (String × Json)

def arguments (seed : Nat) : Arguments := [("seedValue", .str (toString seed))]

def readSeed (name : String) : Arguments → Option (Fin 65536)
  | [(key, .str text)] =>
    if key = name then do
      let n ← ImpactDecimal.parseCanonical text
      if h : n < 65536 then some ⟨n, h⟩ else none
    else none
  | _ => none

private theorem canonical_iff (text : String) (n : Nat) :
    ImpactDecimal.parseCanonical text = some n ↔ text = toString n := by
  constructor
  · unfold ImpactDecimal.parseCanonical
    cases h : text.toNat? with
    | none => simp
    | some k =>
      simp
      rintro rfl rfl
      rfl
  · rintro rfl
    exact ImpactDecimal.parseCanonical_toString n

theorem readSeed_iff (args : Arguments) (n : Fin 65536) :
    readSeed plan.parameter args = some n ↔ args = arguments n.val := by
  constructor
  · intro parsed
    rcases args with _ | ⟨⟨key, value⟩, tail⟩
    · contradiction
    cases tail with
    | cons => cases value <;> contradiction
    | nil =>
      cases value <;> try contradiction
      rename_i text
      by_cases named : key = "seedValue"
      · cases h : ImpactDecimal.parseCanonical text with
        | none => simp [readSeed, plan, named, h] at parsed
        | some k =>
          have spelling := (canonical_iff text k).mp h
          by_cases bound : k < 65536
          · simp [readSeed, plan, named, h, bound] at parsed
            subst n
            rw [named, spelling]
            rfl
          · simp [readSeed, plan, named, h, bound] at parsed
      · simp [readSeed, plan, named] at parsed
  · rintro rfl
    unfold arguments
    rw [readSeed, ite_eq_left (show "seedValue" = plan.parameter by rfl),
      ImpactDecimal.parseCanonical_toString]
    simp [n.isLt]

def slots (seed : Fin 65536) : Machine :=
  ⟨[.vector [.cell (sized 2 (scalar seed.val)), .cell (boolean false)]], []⟩

/-- Resolve the decoded reference in the typed parameter environment and
store each value in the bytes of its type, in declaration order. -/
def execute (p : Plan) (args : Arguments) : Option Machine := do
  let seed ← readSeed p.parameter args
  let env : EvalEnv := [(p.parameter, .uint 65535 seed.val)]
  let some (.uint 65535 amount) := ImpactExpressionEvaluation.evaluateReference
      Field.modulus env p.amountReference | none
  return ⟨[.vector [.cell (sized 2 (scalar amount)), .cell (boolean p.spentLiteral)]], []⟩

def initializeState (raw : Json) (args : Arguments) : Option Machine := do
  let p ← (decode raw).toOption
  execute p args

theorem initialize_iff (raw : Json) (ok : checked raw = true) (args : Arguments) (after : Machine) :
    initializeState raw args = some after ↔
      ∃ n : Fin 65536, args = arguments n.val ∧ after = slots n := by
  have evaluated (n : Fin 65536) :
      ImpactExpressionEvaluation.evaluateReference Field.modulus
        [(plan.parameter, .uint 65535 n.val)] plan.amountReference = some (.uint 65535 n.val) := by
    have below := Nat.lt_trans n.isLt (show 65536 < Field.modulus by decide)
    simp [ImpactExpressionEvaluation.evaluateReference, plan, List.lookup,
      ImpactScalarPrimitives.canonical, Nat.le_of_lt_succ n.isLt, below,
      show 65535 ≤ ScalarPolicy.maxUint by decide]
  unfold initializeState
  rw [decode_checked ok]
  change execute plan args = some after ↔ _
  cases h : readSeed plan.parameter args with
  | none =>
    constructor
    · simp [execute, h]
    · rintro ⟨n, good, _⟩
      rw [(readSeed_iff args n).mpr good] at h
      cases h
  | some n =>
    have good := (readSeed_iff args n).mp h
    have exec : execute plan args = some (slots n) := by
      unfold execute
      rw [h]
      simp only [evaluated]
      rfl
    rw [exec]
    constructor
    · intro eq
      exact ⟨n, good, (Option.some.inj eq).symm⟩
    · rintro ⟨other, parsed, rfl⟩
      rw [(readSeed_iff args other).mpr parsed] at h
      rw [Option.some.inj h]

theorem malformed (raw : Json) (ok : checked raw = true) (args : Arguments)
    (bad : ∀ n : Fin 65536, args ≠ arguments n.val) : initializeState raw args = none := by
  cases result : initializeState raw args with
  | none => rfl
  | some after =>
    obtain ⟨n, good, _⟩ := (initialize_iff raw ok args after).mp result
    exact False.elim (bad n good)

theorem overflow (raw : Json) (ok : checked raw = true) (seed : Nat)
    (large : 65535 < seed) : initializeState raw (arguments seed) = none := by
  apply malformed raw ok
  intro n eq
  have text : toString seed = toString n.val := by
    simpa [arguments] using eq
  have same := congrArg String.toNat? text
  simp at same
  exact (Nat.not_lt.mpr (Nat.le_of_lt_succ n.isLt)) (same ▸ large)

end Noctium.SDKInitializerRelation
