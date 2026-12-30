import proofs.EitherKeyRules
import proofs.EffectCallState
import Noctium.Verification.EntryAcceptTactic
import Noctium.Verification.EntryTactic

namespace CellTrace

open Noctium (EvalContext EvalEnv LedgerState LedgerValue StateDecl StateKind Ty Value)
open Noctium.Verification
open Noctium.Verification.NativeRelation (bit scalar)
open Noctium.EffectCall
open EitherKeyRules (Bytes32)
open OpenZeppelinPort.ConfidentialTokenMintCreditCompleteness (high low)

inductive Held where
  | bool (value : Bool)
  | uint (maximum value : Nat)
  | native (value : Nat)
  | bytes (value : Bytes32)
  | map (key value : Ty) (entries : List (Value × Value)) (node : Node)

def Held.kind : Held → StateKind
  | .bool _ => .cell .bool
  | .uint maximum _ => .cell (.uint maximum)
  | .native _ => .cell .native
  | .bytes _ => .cell (.bytes 32)
  | .map key value .. => .map key value

def Held.node : Held → Node
  | .bool value => .cell ⟨[scalar 1], [bit value]⟩
  | .uint maximum value => .cell ⟨[wordTag maximum], [scalar value]⟩
  | .native value => .cell ⟨[fieldTag], [scalar value]⟩
  | .bytes value => .cell ⟨[scalar 32], [scalar (high value.bytes), scalar (low value.bytes)]⟩
  | .map _ _ _ node => node

def Held.Fits : Held → Prop
  | .uint maximum value => maximum ≤ Noctium.ScalarPolicy.maxUint ∧ value ≤ maximum
  | .native value => value < Noctium.Field.modulus
  | .map key value entries node =>
    encodeTree (.map (.scalar key) (.scalar value)) (.map (lifted entries)) = some node
  | _ => True

def Held.In (state : LedgerState) (name : String) : Held → Prop
  | .bool value => state.cells.lookup name = some (.bool value)
  | .uint maximum value => state.cells.lookup name = some (.uint maximum value)
  | .native value => state.cells.lookup name = some (.native value)
  | .bytes value => state.cells.lookup name = some (.bytes 32 value.bytes)
  | .map _ _ entries _ => state.maps.lookup name = some entries

abbrev Fields := List (String × Held)

def Fields.nodes (fields : Fields) : List Node := fields.map (·.2.node)

def Fields.Fit (fields : Fields) : Prop := ∀ field ∈ fields, field.2.Fits

def Fields.In (fields : Fields) (state : LedgerState) : Prop :=
  ∀ field ∈ fields, field.2.In state field.1

def Fields.Declared (fields : Fields) (decls : List StateDecl) : Prop :=
  decls.map (fun d => (d.name, d.kind)) = fields.map fun f => (f.1, f.2.kind)

theorem encode_field {state : LedgerState} {d : StateDecl} {held : Held}
    (kind : d.kind = held.kind) (fits : held.Fits) (stored_ : held.In state d.name) :
    ((declShape d).bind fun s => (stored state d).bind (encodeTree s)) = some held.node := by
  cases held with
  | bool value =>
    simp only [Held.In] at stored_
    simp only [declShape, stored, kind, Held.kind, stored_, Option.map_some, Option.bind_some,
      encodeTree, encodeValue, Held.node]
  | uint maximum value =>
    simp only [Held.In] at stored_
    simp only [declShape, stored, kind, Held.kind, stored_, Option.map_some, Option.bind_some,
      encodeTree, encodeValue, Held.node, fits.1, fits.2, and_self, ite_true]
  | native value =>
    simp only [Held.In] at stored_
    simp only [Held.Fits] at fits
    simp only [declShape, stored, kind, Held.kind, stored_, Option.map_some, Option.bind_some,
      encodeTree, encodeValue, Held.node, fits, ite_true]
  | bytes value =>
    simp only [Held.In] at stored_
    have good : value.bytes.length = 32 ∧ ∀ b ∈ value.bytes, b < 256 := ⟨value.length, value.small⟩
    simp only [declShape, stored, kind, Held.kind, stored_, Option.map_some, Option.bind_some,
      encodeTree, encodeValue, Held.node]
    rw [ite_eq_left good]
    rfl
  | map key value entries node =>
    simp only [Held.In] at stored_
    simp only [declShape, stored, kind, Held.kind, stored_, Option.map_some, Option.bind_some]
    exact fits

theorem encode_fields {decls : List StateDecl} {state : LedgerState} {fields : Fields}
    (declared : fields.Declared decls)
    (fit : fields.Fit) (stored_ : fields.In state) :
    encodeState decls state = some fields.nodes := by
  induction fields generalizing decls with
  | nil => cases decls <;> first | rfl | cases declared
  | cons field rest ih =>
    cases decls with
    | nil => cases declared
    | cons d decls =>
      obtain ⟨name, held⟩ := field
      simp only [Fields.Declared, List.map_cons, List.cons.injEq, Prod.mk.injEq] at declared
      obtain ⟨⟨rfl, kind⟩, declared⟩ := declared
      have here := encode_field kind (fit _ List.mem_cons_self) (stored_ _ List.mem_cons_self)
      have more := ih declared (fun f inside => fit f (List.mem_cons_of_mem _ inside))
        (fun f inside => stored_ f (List.mem_cons_of_mem _ inside))
      unfold encodeState at more ⊢
      rw [List.mapM_cons, here, more]
      rfl

theorem hashed (H : EitherKeyRules.CodeHash) (code : Bytes32) :
    (EitherKeyRules.context H).persistentHash32 code.bytes = .ok (H code).bytes :=
  dite_eq_left ⟨code.length, code.small⟩

theorem fits_code (ctx : EvalContext) (code : Bytes32) :
    Entry.Fits ctx (.bytes 32) code.bytes :=
  Entry.fits_bytes.mpr ⟨code.length, fun byte inside => Nat.le_of_lt_succ (code.small byte inside)⟩

theorem fits_number {ctx : EvalContext} (field : ctx.modulus = Noctium.Field.modulus)
    {maximum value : Nat} (small : value ≤ maximum)
    (wide : maximum ≤ Noctium.ScalarPolicy.maxUint) :
    Entry.Fits ctx (.uint maximum) value := by
  refine Entry.fits_uint.mpr ⟨wide, small, ?_⟩
  rw [field]
  exact Nat.lt_of_le_of_lt (Nat.le_trans small wide) (by decide)

theorem code_of {ctx : EvalContext} {bytes : List Nat} (fits : Entry.Fits ctx (.bytes 32) bytes) :
    ∃ code : Bytes32, code.bytes = bytes :=
  have good := Entry.fits_bytes.mp fits
  ⟨⟨bytes, good.1, fun byte inside => Nat.lt_succ_of_le (good.2 byte inside)⟩, rfl⟩

theorem one_code {entry : Noctium.Entrypoint} {ctx : EvalContext} {name : String}
    {inputs : EvalEnv} {state : LedgerState} {result : EvalEnv × LedgerState}
    (single : entry.circuit.inputs.map (fun input => (input.name, input.ty)) = [(name, .bytes 32)])
    (ran : entry.run ctx inputs state = .ok result) :
    ∃ code : Bytes32, inputs = [(name, .bytes 32 code.bytes)] := by
  obtain ⟨bytes, rfl, fits⟩ := Entry.run_single (ty := .bytes 32) single ran
  obtain ⟨code, rfl⟩ := code_of fits
  exact ⟨code, rfl⟩

theorem no_inputs {entry : Noctium.Entrypoint} {ctx : EvalContext} {inputs : EvalEnv}
    {state : LedgerState} {result : EvalEnv × LedgerState} (none_ : entry.circuit.inputs = [])
    (ran : entry.run ctx inputs state = .ok result) : inputs = [] := by
  have named := (Entry.run_named ran).2
  rw [none_] at named
  cases inputs with
  | nil => rfl
  | cons first _ => cases named first List.mem_cons_self

end CellTrace
