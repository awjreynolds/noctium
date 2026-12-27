import proofs.SDKPairCallerRelation
import Noctium.Target

namespace Noctium.SDKPairCallerImpact

open Lean Verification NativeRelation SDKPairCallerRelation
open NativeRelationJson (littleEndianValue)

/-- This operation reads a Bytes32 route and records a claim. It has no
scalar state update or call dispatch. The scalar Impact decoder excludes
both bytes32 and claimcontractcall, so match the entire dedicated plan. -/
inductive Argument where
  | opening | amount | flag | expected
  deriving DecidableEq

def order : List Argument := [.opening, .amount, .flag, .expected]

private def Argument.input : Argument → String
  | .opening => "opening"
  | .amount => "requestAmount"
  | .flag => "requestOkay"
  | .expected => "expected"

private def Argument.ty : Argument → String
  | .opening => "Native"
  | .flag => "Bool"
  | _ => "UIntRange<256>"

private def Argument.binding : Argument → String
  | .opening => "_noctium_call_0_0"
  | .amount => "_noctium_call_1_0"
  | .flag => "_noctium_call_2_0"
  | .expected => "_noctium_call_3_0"

private def ref (name : String) : Json := json% {"tag":"reference","name":$(name)}

private def Argument.expression (arg : Argument) : Json :=
  if arg = .opening then ref arg.binding
  else json% {"tag":"cast","type":"Native","value":$(ref arg.binding)}

private def claimRow : Json :=
  let bindings := order.map (fun a => (a.binding, ref a.input))
  json% {"op":"claimcontractcall","address":$(ref "target"),
    "entryPointHash":{"tag":"bytes32Literal","values":$(toJson selectorBytes)},
    "commitment":{"tag":"lets","bindings":$(toJson bindings),
      "body":{"tag":"transientHash","values":$(toJson (order.map Argument.expression))}}}

def referencePlan : Json :=
  let limb := "UIntRange<" ++ toString (2^248 : Nat) ++ ">"
  let inputs := order.map fun a => json% {"name":$(a.input),"type":$(a.ty),"visibility":"private"}
  json% {"schemaVersion":2,"target":"midnight-ledger-10-zkir-4.0.0-rc.2",
    "targetProfile":$(toJson TargetProfile.current),
    "contractName":"TypedWitness.PairCaller","entrypoint":"forward",
    "nativeCircuitFile":"TypedWitness.PairCaller.forward.zkir",
    "stateLayout":$(NativeRelationJson.checkedLayout),
    "constructor":{"parameters":[{"type":"Bytes<32>","name":"route"}],
      "initializers":[{"state":"route","type":"Bytes<32>",
        "value":{"kind":"scalarExpression","expression":$(ref "route")}}]},
    "state":[{"kind":{"cell":"Bytes<32>"},"name":"route"}],
    "circuit":{"sharedBindings":[],"name":"TypedWitness.pairClaimInputs","inputs":$(toJson inputs),"outputs":[],"constraints":[]},
    "guards":[],
    "reads":[{"name":"target","type":"Bytes<32>","projections":[
      {"name":"_noctium_bytes_target_0","type":"UIntRange<256>"},
      {"name":"_noctium_bytes_target_1","type":$(limb)}]}],
    "operations":[{"op":"dup"},{"op":"index","pushPath":false,"slot":0},
      {"op":"popeq","alignment":"bytes32","expression":$(ref "target")},$(claimRow)]}

def matchesPlan (raw : Json) : _root_.Bool := raw.compress == referencePlan.compress
def Matches (raw : Json) : Prop := matchesPlan raw = Bool.true

def high (bytes : List Nat) : Scalar := scalar (bytes[31]?.getD 0)
def low (bytes : List Nat) : Scalar := scalar (littleEndianValue (bytes.take 31))

private def unpack : Nat → Nat → List Nat
  | _, 0 => []
  | n, k+1 => n % 256 :: unpack (n / 256) k

def recover (hi lo : Scalar) := unpack lo.val 31 ++ [hi.val]

private theorem byteEncoding (bytes : List Nat) (ok : ∀ b ∈ bytes, b ≤ 255) :
    littleEndianValue bytes < 256 ^ bytes.length ∧
    unpack (littleEndianValue bytes) bytes.length = bytes := by
  induction bytes with
  | nil => exact ⟨by decide, rfl⟩
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ok
    obtain ⟨bounded, roundtrip⟩ := ih ok.2
    have small : x < 256 := Nat.lt_succ_of_le ok.1
    rw [littleEndianValue, List.length_cons, Nat.pow_succ]
    constructor
    · omega
    · simp only [unpack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small,
        Nat.add_mul_div_left _ _ (by decide : 0 < 256), Nat.div_eq_of_lt small, Nat.zero_add, roundtrip]

def Bytes32 (bytes : List Nat) : Prop := bytes.length = 32 ∧ ∀ x ∈ bytes, x ≤ 255

theorem encoding {bytes : List Nat} (ok : Bytes32 bytes) :
    (high bytes).val < 256 ∧ (low bytes).val < 2 ^ 248 ∧
    recover (high bytes) (low bytes) = bytes := by
  have len : 31 < bytes.length := by rw [ok.1]; decide
  have hi : bytes[31] < 256 := Nat.lt_succ_of_le (ok.2 _ (List.getElem_mem _))
  obtain ⟨lo, unpacked⟩ := byteEncoding (bytes.take 31) (fun b h => ok.2 b (List.mem_of_mem_take h))
  have n : (bytes.take 31).length = 31 := by simp [ok.1]
  rw [n] at lo unpacked
  unfold high low recover
  rw [List.getElem?_eq_getElem len, Option.getD_some,
    scalar_no_wrap _ (Nat.lt_trans hi (by decide : 256 < Field.modulus)),
    scalar_no_wrap _ (Nat.lt_trans lo (by decide : 256^31 < Field.modulus))]
  refine ⟨hi, lo, ?_⟩
  rw [unpacked, ← List.take_succ_eq_append_getElem]
  exact List.take_of_length_le (by rw [ok.1]; decide)

theorem selector_encoding :
    high selectorBytes = scalar 138 ∧ low selectorBytes = selectorLow := by
  refine ⟨rfl, Fin.ext ?_⟩
  unfold low
  rw [← selector_exact.1, scalar_no_wrap _ selectorLow.isLt]

theorem selector_valid : Bytes32 selectorBytes := by
  have small : selectorBytes.all (fun x => decide (x ≤ 255)) = Bool.true := by decide +kernel
  exact ⟨rfl, fun b h => of_decide_eq_true (List.all_eq_true.mp small b h)⟩

/-- Public read limbs and claim operands may be proposed independently.
The read references the initial route cell. No foreign contract runs. -/
structure Trace where
  hi : Scalar
  lo : Scalar
  target : List Nat
  selector : List Nat
  commitment : Scalar

def trace (route : List Nat) (digest : Scalar) : Trace :=
  ⟨high route, low route, route, selectorBytes, digest⟩

/-- The three route operations produce three groups. The one claim expands
to nine more. Its target and selector each occupy two ordered limbs. -/
def transcript (route target selector : List Nat) (digest : Scalar) : List (List Scalar) :=
  let marker := scalar (Field.modulus - 2)
  [[scalar 48], [scalar 80, one, one, zero],
   [scalar 12, one, scalar 32, high route, low route],
   [scalar 64], [scalar 128, one, one, scalar 3], [scalar 48], [scalar 4],
   [scalar 16, one, scalar 3, scalar 32, scalar 32, marker,
    high target, low target, high selector, low selector, digest],
   [scalar 23, scalar 160], [scalar 16, zero], [scalar 162], [scalar 64]]

/-- The fixed claim plan reads the route once. Its lets bind the opening
and three typed values whose canonical Native casts preserve their fields. -/
def evaluatePlan (raw : Json) (hash : Hash) (route : List Nat)
    (opening amount flag expected : Scalar) : Option (List (List Scalar)) :=
  let read : Argument → Scalar := fun
    | .opening => opening
    | .amount => amount
    | .flag => flag
    | .expected => expected
  if matchesPlan raw then some (transcript route route selectorBytes (hash (order.map read))) else none

theorem evaluate (raw : Json) (matched : Matches raw) (hash : Hash) (route : List Nat)
    (opening amount flag expected : Scalar) :
    evaluatePlan raw hash route opening amount flag expected =
      some (groups (high route) (low route) (hash [opening, amount, flag, expected])) := by
  simp only [evaluatePlan, show matchesPlan raw = Bool.true from matched, ite_true]
  unfold transcript
  rw [selector_encoding.1, selector_encoding.2]
  rfl

theorem transcript_iff (route : List Nat) (ok : Bytes32 route)
    (obs : Trace) (address : Bytes32 obs.target) (selector : Bytes32 obs.selector) (digest : Scalar) :
    transcript route obs.target obs.selector obs.commitment = groups obs.hi obs.lo digest ↔
      obs = trace route digest := by
  constructor
  · intro eq
    simp only [transcript, groups, List.cons.injEq, and_true, true_and] at eq
    obtain ⟨⟨hi, lo⟩, ah, al, sh, sl, d⟩ := eq
    have targetEq : obs.target = route := by
      rw [← (encoding address).2.2, ah, al, ← hi, ← lo, (encoding ok).2.2]
    have selectorEq : obs.selector = selectorBytes := by
      rw [← (encoding selector).2.2, sh, sl, ← selector_encoding.1, ← selector_encoding.2,
        (encoding selector_valid).2.2]
    cases obs
    simp_all only [trace]
  · rintro rfl
    simp only [trace, transcript, groups, selector_encoding.1, selector_encoding.2]

/-- Require both the decoded circuit and the concrete four-operation
plan to produce the same public groups on one assignment. -/
def Accepted (raw call : Json) (hash : Hash) (route : List Nat)
    (opening amount flag expected : Scalar) (obs : Trace) : Prop :=
  Bytes32 obs.target ∧ Bytes32 obs.selector ∧
  ∃ p w, NativeRelationJson.decode call = .ok p ∧
    CircuitSatisfies hash p (streams opening amount flag expected obs.hi obs.lo) w
      (transcript route obs.target obs.selector obs.commitment) ∧
    evaluatePlan raw hash route opening amount flag expected = some (p.groups w) ∧
    p.skips w = List.replicate 12 none ∧ p.returns w = []

theorem accepted_iff (raw call : Json) (matched : Matches raw) (decoded : checked call = Bool.true)
    (hash : Hash) (route : List Nat) (ok : Bytes32 route)
    (opening amount flag expected : Scalar) (obs : Trace) :
    Accepted raw call hash route opening amount flag expected obs ↔
      Valid amount flag expected (high route) (low route) ∧
      obs = trace route (hash [opening, amount, flag, expected]) := by
  have decode := decode_checked decoded
  constructor
  · rintro ⟨addr, sel, p, w, eq, sat, _⟩
    rw [decode] at eq
    cases eq
    obtain ⟨valid, reflected⟩ := sound sat
    have same := (transcript_iff route ok obs addr sel _).mp reflected
    subst obs
    exact ⟨valid, rfl⟩
  · rintro ⟨valid, rfl⟩
    obtain ⟨w, sat⟩ := complete hash opening amount flag expected _ _ valid
    have reflected := (transcript_iff route ok (trace route (hash [opening, amount, flag, expected]))
      ok selector_valid _).mpr rfl
    refine ⟨ok, selector_valid, _, w, decode, ?_, ?_, (dimensions w).2.1, (dimensions w).2.2.1⟩
    · rw [reflected]
      exact sat
    · rw [evaluate raw matched, sat.groups]

end Noctium.SDKPairCallerImpact
