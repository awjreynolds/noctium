import proofs.SDKScalarABI

/-! Project ordinary, stable own properties before the ScalarWitness frame
check. Absent objects include arrays and primitives. Getters, proxies,
transport authentication and executing the callback are outside this model.
The trace carries each returned value, site and private key. The subsequent
ABI decoder checks the complete route, including operation and capability. -/
namespace Noctium.SDKScalarHostInputs

open SDKScalarVerification SDKScalarABI

inductive FieldValue where
  | bigint (n : Int)
  | text (s : String)
  | callback
  | other
  deriving DecidableEq

/-- Own fields only. Additional fields have no encoding. -/
abbrev Fields := String → Option FieldValue
abbrev ObjectInput := Option Fields

def own (obj : ObjectInput) (key : String) : Option FieldValue :=
  obj.bind (· key)

def encodeByte (v : Option FieldValue) : Option String := do
  let some (.bigint n) := v | none
  guard (0 ≤ n && n < 256)
  return toString n.toNat

theorem encode_iff (v : Option FieldValue) (n : Fin 256) :
    encodeByte v = some (decimal n) ↔ v = some (.bigint n.val) := by
  rcases v with _ | (_ | _ | _ | _) <;> try simp [encodeByte]
  rename_i i
  have eq : toString i.toNat = decimal n ↔ i.toNat = n.val := by
    constructor
    · intro h
      have parsed := congrArg Verification.ImpactDecimal.parseCanonical h
      rw [decimal, Verification.ImpactDecimal.parseCanonical_toString, Verification.ImpactDecimal.parseCanonical_toString] at parsed
      exact Option.some.inj parsed
    · intro h
      rw [h]; rfl
  by_cases h : 0 ≤ i ∧ i < 256
  · simp [guard, h, Pure.pure]
    change toString i.toNat = decimal n ↔ i = ↑n.val
    rw [eq]
    omega
  · simp [guard, h, failure]
    omega

/-- Check the encoder's own boundary before any downstream decimal parser. -/
theorem bigint_refused_iff (i : Int) :
    encodeByte (some (.bigint i)) = none ↔ i < 0 ∨ 256 ≤ i := by
  by_cases h : 0 ≤ i ∧ i < 256
  · simp [encodeByte, guard, h, Pure.pure]
  · simp [encodeByte, guard, h, failure]
    omega

def seedArg (fields : Fields) : Option Record := do
  let some (.text raw) := fields "seed" | none
  let n ← parseByte raw
  return [("seed", decimal n)]

theorem seed_iff (fields : Fields) (n : Fin 256) :
    seedArg fields = some [("seed", decimal n)] ↔ fields "seed" = some (.text (decimal n)) := by
  constructor
  · unfold seedArg
    split
    next raw he =>
      cases parsed : parseByte raw with
      | none => simp
      | some b =>
        simp only [Bind.bind, Option.bind, Pure.pure, Option.some.injEq, List.cons.injEq,
          Prod.mk.injEq, true_and, and_true]
        intro same
        rw [he, (parse_iff raw b).mp parsed, same]
    next => simp
  · intro h
    simp [seedArg, h, parse_decimal]

structure Reply where
  site : String
  name : String
  operation : String
  capability : String
  privateKey : Option String
  arguments : ObjectInput
  result : FieldValue

/-- A cache call uses the empty record codec. Only lookup decodes a seed.
A different name never passes the downstream frame check. -/
def projectReply (a : Reply) : Option (Route × String) := do
  let fields ← a.arguments
  let args ← if a.name = "lookup" then seedArg fields else some []
  let x ← encodeByte (some a.result)
  return (⟨a.site, a.name, a.operation, a.capability, a.privateKey, args⟩, x)

inductive Expected where
  | cache (site : String) (value : Fin 256)
  | lookup (seed value : Fin 256)

def wire : Expected → Route × String
  | .cache site n => (route (site, "cache", .key "cache/last"), decimal n)
  | .lookup seed n => (route ("fetch-value", "lookup", .seed seed), decimal n)

def Matches (a : Reply) : Expected → Prop
  | .cache site n =>
    a.site = site ∧ a.name = "cache" ∧ a.operation = "private_state.read.v1" ∧
    a.capability = "private" ∧ a.privateKey = some "cache/last" ∧
    a.arguments.isSome ∧ a.result = .bigint n.val
  | .lookup seed n =>
    a.site = "fetch-value" ∧ a.name = "lookup" ∧ a.operation = "noctium.lookup.v1" ∧
    a.capability = "lookup" ∧ a.privateKey = none ∧
    own a.arguments "seed" = some (.text (decimal seed)) ∧ a.result = .bigint n.val

theorem reply_iff (a : Reply) (e : Expected) :
    projectReply a = some (wire e) ↔ Matches a e := by
  cases h : a.arguments with
  | none => cases e <;> simp [projectReply, h, Matches, own]
  | some f =>
    by_cases lookup : a.name = "lookup"
    · cases e <;>
        simp [projectReply, h, lookup, wire, route, Matches, own, Bind.bind, Pure.pure,
          Option.bind_eq_some_iff, encode_iff]
      rename_i seed n
      rw [← seed_iff f seed]
      exact ⟨fun ⟨_, hs, hr, h1, h2, h3, h4, rfl⟩ => ⟨h1, h2, h3, h4, hs, hr⟩,
        fun ⟨h1, h2, h3, h4, hs, hr⟩ => ⟨_, hs, hr, h1, h2, h3, h4, rfl⟩⟩
    · cases e <;>
        simp [projectReply, h, lookup, wire, route, Matches, own, Bind.bind, Pure.pure,
          Option.bind_eq_some_iff, encode_iff]
      exact ⟨fun ⟨hr, h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5, hr⟩,
        fun ⟨h1, h2, h3, h4, h5, hr⟩ => ⟨hr, h1, h2, h3, h4, h5⟩⟩

def Ordered : List Reply → List Expected → Prop
  | [], [] => True
  | a :: replies, e :: rest => Matches a e ∧ Ordered replies rest
  | _, _ => False

theorem ordered_iff (replies : List Reply) (expected : List Expected) :
    replies.mapM projectReply = some (expected.map wire) ↔ Ordered replies expected := by
  induction replies generalizing expected with
  | nil => cases expected <;> simp [Ordered]
  | cons a replies ih =>
    cases expected <;>
      simp [Ordered, List.mapM_cons, Bind.bind, Option.bind_eq_some_iff, Pure.pure, reply_iff, ih]

structure Invocation where
  publicFields : ObjectInput
  privateFields : ObjectInput
  witnesses : ObjectInput
  replies : List Reply

def project (h : Invocation) : Option Frame := do
  guard (own h.witnesses "cache" = some .callback ∧ own h.witnesses "lookup" = some .callback)
  let x ← encodeByte (own h.publicFields "expected")
  let key ← encodeByte (own h.privateFields "seed")
  return ⟨[("expected", x)], [("seed", key)], ← h.replies.mapM projectReply⟩

def trace (r : Request) : List Expected :=
  [.cache "read-after-stage" r.staged, .cache "read-cache" r.firstRead,
   .lookup r.seed r.firstLookup, .cache "read-cache" r.secondRead, .lookup r.seed r.secondLookup]

def Conforms (h : Invocation) (r : Request) : Prop :=
  (own h.witnesses "cache" = some .callback ∧ own h.witnesses "lookup" = some .callback) ∧
  own h.publicFields "expected" = some (.bigint r.expected.val) ∧
  own h.privateFields "seed" = some (.bigint r.seed.val) ∧ Ordered h.replies (trace r)

/-- Unrestricted extra fields never enter the frame. The two named fields,
two own callbacks and all five ordered results are necessary and sufficient. -/
theorem project_iff (h : Invocation) (r : Request) :
    project h = some (encode r) ↔ Conforms h r := by
  have layout : encode r =
      ⟨[("expected", decimal r.expected)], [("seed", decimal r.seed)], (trace r).map wire⟩ := rfl
  rw [layout]
  unfold project Conforms
  by_cases callbacks : own h.witnesses "cache" = some .callback ∧
      own h.witnesses "lookup" = some .callback
  · simp [guard, callbacks, Bind.bind, Option.bind_eq_some_iff, Pure.pure]
    rw [← encode_iff, ← encode_iff, ← ordered_iff]
    exact ⟨fun ⟨_, x, _, y, _, z, rfl, rfl, rfl⟩ => ⟨x, y, z⟩,
      fun ⟨x, y, z⟩ => ⟨_, x, _, y, _, z, rfl, rfl, rfl⟩⟩
  · simp [guard, callbacks, failure]

theorem decode_iff (h : Invocation) (r : Request) :
    (project h >>= decode) = some r ↔ Conforms h r := by
  simp only [Bind.bind, Option.bind_eq_some_iff, SDKScalarABI.decode_iff]
  simp [project_iff]

open Verification NativeRelation SDKScalarImpact in
theorem native_iff (plan call : Lean.Json) (matched : SDKScalarImpact.Matches plan)
    (checked : SDKScalarRelation.checked call = Bool.true) (hash : Hash)
    (h : Invocation) (r : Request) (old : Fin 256) (given proposed : Scalar)
    (after : NativeState.Machine) :
    ((project h >>= decode) = some r ∧
      Accepted plan call hash (embed r.expected) (embed old) given proposed
        r.privateFields after) ↔
      Conforms h r ∧ r.valid ∧ given = embed r.expected ∧ proposed = embed r.expected ∧
        after = successor (embed r.expected) := by
  rw [decode_iff, SDKScalarVerification.native_iff plan call matched checked]

end Noctium.SDKScalarHostInputs
