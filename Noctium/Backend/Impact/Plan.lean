import Noctium.Backend.Impact.StoredSizes

namespace Noctium.Backend.Impact

structure Read where
  name : String
  ty : Ty
  components : List (String × Ty) := []
  schema : Option Lean.Json := none
  /-- Source guard for a conditionally bound read. Inactive reads use a canonical default. -/
  guard : Option (Expr .bool) := none

private def foreignReadDefault : (kind : Foreign.Kind) → Expr (.foreign kind)
  | .base curve => .foreignBase curve 0
  | .scalar curve => .foreignScalar curve 0
  | .point curve => .foreignIdentity curve

def Read.jubjubPointCoordinateName (name : String) (index : Nat) : String :=
  s!"_noctium_jubjub_read_{name}_{index}"

private def Read.byteChunkName (name : String) (index : Nat) : String :=
  s!"_noctium_bytes_{name}_{index}"

def Read.inactiveDefaultConstraint (read : Read) : Option (Expr .bool) :=
  if !read.components.isEmpty then none else
  match read.ty, read.guard with
  | .bytes _, _ | _, none => none
  | .opaqueBytes, some guard => some (.eq (.opaqueBytesProjection (.ref read.name))
      (.select guard (.opaqueBytesProjection (.ref read.name)) (.native 0)))
  | .opaqueString, some guard => some (.eq (.opaqueStringProjection (.ref read.name))
      (.select guard (.opaqueStringProjection (.ref read.name)) (.native 0)))
  | .jubjubScalar, some guard => some (.eq
      (.jubjubScalarToNative (.ref read.name))
      (.select guard (.jubjubScalarToNative (.ref read.name)) (.native 0)))
  | .jubjubPoint, some _ => none
  | .foreign kind, some guard => some (.eq (.ref read.name)
      (.select guard (.ref read.name) (foreignReadDefault kind)))
  | .native, some guard => some (.eq (.ref read.name) (.select guard (.ref read.name) (.native 0)))
  | .bool, some guard => some (.eq (.ref read.name) (.select guard (.ref read.name) (.bool false)))
  | .uint maximum, some guard => some (.eq (.ref read.name)
      (.select guard (.ref read.name) (.uint maximum 0)))

def Read.scalarReads (read : Read) : List Read :=
  if read.components.isEmpty then [read]
  else read.components.map fun (name, ty) => {name, ty, guard := read.guard}

private def Read.scalarBindings (read : Read) : List (String × Ty) :=
  match read.ty with
  | .bytes length =>
    let count := alignedByteChunkCount length
    (List.range count).map fun index =>
      let lowChunkIndex := count - index - 1
      let width := alignedByteChunkWidth length lowChunkIndex
      (Read.byteChunkName read.name index, .uint (2 ^ (width * 8) - 1))
  | .jubjubPoint =>
    [(Read.jubjubPointCoordinateName read.name 0, .native),
      (Read.jubjubPointCoordinateName read.name 1, .native)]
  | _ => [(read.name, read.ty)]

def Read.bindings (read : Read) : List (String × Ty) :=
  read.scalarReads.flatMap Read.scalarBindings

private def Read.scalarInactiveDefaultConstraints (read : Read) : List (Expr .bool) :=
  if read.ty == .jubjubPoint then
    match read.guard with
    | none => []
    | some guard =>
      let point : Expr .jubjubPoint := .ref read.name
      [.eq (.jubjubCoordinate point 0)
          (.select guard (.jubjubCoordinate point 0) (.native 0)),
        .eq (.jubjubCoordinate point 1)
          (.select guard (.jubjubCoordinate point 1) (.native 1))]
  else read.inactiveDefaultConstraint.toList

def Read.inactiveDefaultConstraints (read : Read) : List (Expr .bool) :=
  read.scalarReads.flatMap Read.scalarInactiveDefaultConstraints

structure Plan where
  operations : List Op := []
  /-- Optional source activity guard per opcode group. Empty means all groups
  are active, preserving historical plans. -/
  activityGuards : List (Option (Expr .bool)) := []
  reads : List Read := []
  guards : List (Expr .bool) := []

def Plan.fields (plan : Plan) : List Scalar := plan.operations.flatMap Op.fields

def Plan.fieldGroups (plan : Plan) : List (List Scalar) :=
  plan.operations.flatMap Op.fieldGroups

abbrev Plan.Aligned (plan : Plan) : Prop :=
  plan.activityGuards.isEmpty = Bool.true ∨ plan.activityGuards.length = plan.operations.length

def Plan.checkSizes (plan : Plan) : Except String Unit :=
  if plan.operations.all Op.sizesFit then .ok ()
  else .error s!"operation {plan.operations.findIdx (!·.sizesFit)} stores a value of 2^32 or more bytes or fields"

def Plan.checkOperands (plan : Plan) : Except String Unit := do
  plan.checkSizes
  if !plan.operations.all (fun op => !op.fieldGroups.isEmpty) then
    .error s!"operation {plan.operations.findIdx (·.fieldGroups.isEmpty)} has no ledger instruction"
  else if plan.fieldGroups.all (fun group => !group.isEmpty) then .ok ()
  else .error s!"storage path at instruction {plan.fieldGroups.findIdx List.isEmpty} exceeds the native operand limit of 15"

theorem Plan.sizes_fit {plan : Plan} (valid : plan.checkOperands = .ok ()) :
    ∀ op ∈ plan.operations, op.sizesFit = true := by
  unfold Plan.checkOperands Plan.checkSizes at valid
  split at valid
  · rename_i all
    exact List.all_eq_true.mp all
  · cases valid

theorem Plan.groups_nonempty {plan : Plan} (valid : plan.checkOperands = .ok ()) :
    ∀ group ∈ plan.fieldGroups, group ≠ [] := by
  unfold Plan.checkOperands Plan.checkSizes at valid
  split at valid
  · change (if !plan.operations.all (fun op => !op.fieldGroups.isEmpty) then _ else
      if plan.fieldGroups.all (fun group => !group.isEmpty) then _ else _) = _ at valid
    split at valid
    · cases valid
    · split at valid
      · rename_i all
        simpa using List.all_eq_true.mp all
      · cases valid
  · cases valid

def jubjubScalarProjectionName (input : String) : String :=
  s!"_noctium_jubjub_scalar_{input}"

def jubjubPointProjectionName (input : String) (index : Nat) : String :=
  s!"_noctium_jubjub_point_{input}_{index}"

def publicInputReadCount (inputs : List Input) : Nat :=
  inputs.foldl (fun count input =>
    if input.visibility != .«public» then count
    else count + match input.ty with
      | .bytes 0 => 0
      | .bytes _ => 1
      | .jubjubPoint => 2
      | .foreign kind => kind.encodedFieldCount
      | _ => 1) 0

/-- Source and physical bindings contributed by a lowered read. -/
def Read.typeBindings (read : Read) : TypeEnv :=
  read.scalarReads.flatMap fun scalarRead =>
    (match scalarRead.ty with
      | .bytes _ | .opaqueBytes | .opaqueString | .jubjubPoint => [(scalarRead.name, scalarRead.ty)]
      | _ => []) ++ scalarRead.bindings

/-- Types available to expressions emitted in a native plan. -/
def Plan.typeEnvironment (plan : Plan) (entry : Entrypoint) : TypeEnv :=
  let publicCount := publicInputReadCount entry.circuit.inputs
  entry.circuit.inputs.map (fun input => (input.name, input.ty)) ++
    entry.circuit.outputs.map (fun output => (output.name, output.ty)) ++
    (plan.reads.drop publicCount).flatMap Read.typeBindings

def nativeRead (ty : Ty) (name : String) : Except String Scalar :=
  match ty with
  | .native => pure (.ref name)
  | .bool => pure (.cast .native (.ref name : Expr .bool))
  | .uint maximum => pure (.cast .native (.ref name : Expr (.uint maximum)))
  | .bytes _ => throw "Bytes32 is read through byte alignment"
  | .opaqueBytes => pure (.opaqueBytesProjection (.ref name))
  | .opaqueString => pure (.opaqueStringProjection (.ref name))
  | .jubjubScalar | .jubjubPoint | .foreign _ => throw "opaque inputs use reserved Native projections"

theorem exceptBindOk {ε α β : Type} {first : Except ε α}
    {next : α → Except ε β} {result : β} :
    (first >>= next) = .ok result ↔
      ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

end Noctium.Backend.Impact
