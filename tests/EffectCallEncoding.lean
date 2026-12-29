import Noctium.Backend.Zkir
import Noctium.Frontend
import proofs.EffectCallExact

open scoped Noctium
open Noctium EffectCall

noctium_circuit deposit where
  public amount : UInt 64
end

noctium_contract Tally where
  cell total : UInt 64
  map marks : Native => Bytes 33
  entry raise uses deposit where
    write total := amount
  end
end

noctium_contract Plain where
  cell total : UInt 64
  entry raise uses deposit where
    write total := amount
  end
end

noctium_circuit query where
  public key : Native
end

noctium_contract Points where
  map points : Native => JubjubPoint
  entry seen uses query where
    member points[key] as known
  end
end

noctium_contract Numbers where
  map points : Native => Native
  entry seen uses query where
    member points[key] as known
  end
end

namespace TallyEncoding

abbrev Flag := _root_.Bool

def raise (entries : List Entrypoint) : Entrypoint :=
  (entries.find? (·.name == "raise")).getD {name := "missing", circuit := {name := "missing"}}

def bytes (decls : List StateDecl) (call : Entrypoint) : List UInt8 :=
  match Backend.Zkir.lowerEntrypoint decls call .rangeAndAssertions with
  | .ok json => (json.pretty ++ "\n").toUTF8.data.toList
  | .error _ => []

def admits (decls : List StateDecl) (entries : List Entrypoint) : Flag :=
  check decls (raise entries) (bytes decls (raise entries))

def marked : LedgerState where
  cells := [("total", .uint (2 ^ 64 - 1) 0)]
  maps := [("marks", [(.native 5, .bytes 33 (List.replicate 33 1))])]

def context : EvalContext where
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused"

theorem marks_declaration :
    Tally.state.map (fun d => (d.name, d.kind)) =
      [("total", .cell (.uint (2 ^ 64 - 1))), ("marks", .map .native (.bytes 33))] := rfl

theorem marked_has_no_encoding : encodeState Tally.state marked = none := by
  decide +kernel

theorem marked_is_typed : TypedState context Tally.state marked := by
  intro d inside
  rcases List.mem_cons.mp inside with rfl | inside
  · exact ⟨_, _, rfl, rfl, 0, rfl, rfl⟩
  · cases List.mem_singleton.mp inside
    exact ⟨_, _, rfl, rfl, List.forall_mem_singleton.mpr
      ⟨⟨5, rfl, by decide⟩, List.replicate 33 1, rfl, rfl⟩⟩

#guard admits Plain.state Plain.entrypoints
#guard !(bytes Tally.state (raise Tally.entrypoints)).isEmpty
#guard check (Tally.state.take 1) (raise Tally.entrypoints)
  (bytes Tally.state (raise Tally.entrypoints))
#guard !admits Tally.state Tally.entrypoints

def queried (decls : List StateDecl) (entries : List Entrypoint) : Flag :=
  entries.any fun call => check decls call (bytes decls call)

#guard Points.entrypoints.any fun call => !(bytes Points.state call).isEmpty
#guard queried Numbers.state Numbers.entrypoints
#guard !queried Points.state Points.entrypoints

example {decls : List StateDecl} {call : Entrypoint} {circuit : List UInt8} {state : LedgerState}
    (checked : check decls call circuit = Bool.true) (typed : TypedState context decls state) :
    ∃ slots, encodeState decls state = some slots :=
  (check_encodes checked rfl).mpr typed

def held : List Ty :=
  [.native, .bool, .uint 0, .uint 255, .uint ScalarPolicy.maxUint, .bytes 32]

def unheld : List Ty :=
  [.uint (ScalarPolicy.maxUint + 1), .bytes 0, .bytes 31, .bytes 33, .bytes 64, .opaqueBytes,
    .opaqueString, .jubjubScalar, .jubjubPoint, .foreign (.base .secp256k1),
    .foreign (.scalar .secp256r1), .foreign (.point .curve25519)]

def places (ty : Ty) : List StateKind :=
  let pair : Types.CompositeType := .tuple [.scalar .native, .scalar ty]
  let plain : Types.CompositeType := .scalar .native
  let trees : List LedgerValueType := [.scalar ty, .set ty, .map ty (.scalar .native),
    .map .native (.scalar ty), .map .native (.map ty .counter), .map ty (.set .native),
    .map .native (.set ty), .composite {} pair, .map .native (.composite {} pair),
    .list {} pair, .map .native (.list {} pair), .recordSet {} pair,
    .recordMapKey {} pair .native, .recordMapKey {} plain ty,
    .recordMapComposite {} pair {} plain, .recordMapComposite {} plain {} pair]
  [.cell ty, .map ty .native, .map .native ty] ++ trees.map .tree

def holdsBeside (kind : StateKind) : Flag :=
  check (Plain.state ++ [{name := "beside", kind}]) (raise Plain.entrypoints)
    (bytes Plain.state (raise Plain.entrypoints))

#guard held.all fun ty => (places ty).all holdsBeside
#guard unheld.all fun ty => (places ty).all (!holdsBeside ·)
#guard [StateKind.opaqueString, .merkleTree 4, .historicMerkleTree 4, .tree (.merkleTree 4 Bool.false),
  .tree (.numberedSet .native)].all (!holdsBeside ·)

end TallyEncoding
