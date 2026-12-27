import Noctium.Backend.Migration
import Noctium.Frontend
import Noctium.Verification.Migration

/-! A migration reads the prior cells with their own types and writes the next cells with theirs. -/

open scoped Noctium
open Noctium

namespace MigrationDeclaration

noctium_uint_type Cents := UInt 8
noctium_uint_type Total := UInt 16

noctium_interface Vault where
  entry deposit accepts [amount : UInt 8] yields []
end

noctium_migration Widen where
  prior count : UInt 8
  prior active : Bool
  prior owner : Native
  prior label : Bytes 32

  next count : UInt 16 := count
  next flags : UInt 8 := ite(active, uint(1), uint(0))
  next owner : Bytes 32 := toBytes(owner, 32)
  next label : Bytes 32 := label
end

noctium_migration NamedTypes where
  prior price : Cents
  prior vault : ContractRef Vault

  next price : Total := cast(Total, price)
  next vault : ContractRef Vault := vault
end

noctium_migration LargestNarrowNumber where
  prior total : UInt 9
  prior version : UInt 9

  next total : UInt 16 := total
  next version : UInt 16 := uint(512)
end

noctium_migration PriorAndNextAreNames where
  prior prior : UInt 8
  prior next : Bool

  next prior : UInt 16 := prior
  next next : Bool := next
end

def context : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

def refusal : Except String α → Option String
  | .error message => some message
  | .ok _ => none

def label : Value := .bytes 32 (List.replicate 32 7)

def widened : List Value := [.uint 65535 255, .uint 255 1,
  .bytes 32 (5 :: List.replicate 31 0), label]

#guard (Widen.run context [.uint 255 255, .bool Bool.true, .native 5, label]).toOption == some widened
#guard refusal (Widen.run context widened) == some "the stored form of the cell differs"
#guard refusal (Widen.run context [.uint 65535 255, .bool Bool.true, .native 5, label]) ==
  some "the stored form of the cell differs"
#guard refusal (Widen.run context [.uint 255 256, .bool Bool.true, .native 5, label]) ==
  some "noncanonical value 'count'"
#guard refusal (Widen.run context [.uint 255 255, .bool Bool.true, .native 5]) ==
  some "the contract has another number of cells"
#guard refusal (Widen.run context [.uint 255 255, .bool Bool.true, .native 5, label, label]) ==
  some "the contract has another number of cells"

#guard (LargestNarrowNumber.run context [.uint 511 3, .uint 511 511]).toOption ==
  some [.uint 65535 3, .uint 65535 512]
#guard refusal (LargestNarrowNumber.run context [.uint 65535 3, .uint 65535 512]) ==
  some "the cell does not fit its declared type"
#guard (LargestNarrowNumber.run context [.uint 65535 3, .uint 65535 511]).isOk

#guard (Value.readStored (.bytes 1) (.uint 255 7)).toOption == some (.bytes 1 [7])
#guard (Value.readStored .bool (.bytes 1 [1])).toOption == some (.bool Bool.true)
#guard refusal (Value.readStored .bool (.uint 255 2)) ==
  some "the cell does not fit its declared type"
#guard refusal (Value.readStored .native (.uint 255 7)) ==
  some "the stored form of the cell differs"

/-- The alignments that the ledger compares at each read and stores at each write. -/
def storedForms (migration : Migration) : Option (List String × List String) := do
  let plan ← migration.lowerPlan.toOption
  let form := fun (value : Backend.Impact.Aligned) => match value with
    | .field _ => "field"
    | .sized width _ => s!"bytes:{width}"
    | .bytes32 _ => "bytes:32"
    | .bytes length _ => s!"bytes:{length}"
    | _ => "other"
  let reads := plan.operations.filterMap fun operation => match operation with
    | .popeq value => some (form value)
    | _ => none
  let writes := plan.operations.filterMap fun operation => match operation with
    | .push value Bool.true => some (form value)
    | _ => none
  return (reads, writes)

#guard storedForms Widen == some (["bytes:1", "bytes:1", "field", "bytes:32"],
  ["bytes:2", "bytes:1", "bytes:32", "bytes:32"])
#guard Widen.lower.isOk
#guard NamedTypes.lower.isOk
#guard LargestNarrowNumber.lower.isOk
#guard PriorAndNextAreNames.lower.isOk

example (before after : List Value) (first : Widen.run context before = .ok after) :
    ∃ message, Widen.run context after = .error message :=
  Migration.run_twice_fails context Widen (by decide) before after first

/-- this migration could run on its own result -/
#guard_msgs (substring := true) in
noctium_migration SameForms where
  prior total : UInt 9
  next total : UInt 16 := total
end

/-- this migration could run on its own result -/
#guard_msgs (substring := true) in
noctium_migration NumberThatTheOldTypeHolds where
  prior version : UInt 9
  next version : UInt 16 := uint(511)
end

/-- this migration could run on its own result -/
#guard_msgs (substring := true) in
noctium_migration OnlyRenamed where
  prior low : UInt 8
  prior high : UInt 8
  next first : UInt 8 := low
  next second : UInt 8 := high
end

/-- this migration could run on its own result -/
#guard_msgs (substring := true) in
noctium_migration ByteBesideUInt8 where
  prior tag : UInt 8
  next tag : Bytes 1 := toBytes(tag, 1)
end

/-- a migration keeps the number of cells: 2 prior, 1 next -/
#guard_msgs (substring := true) in
noctium_migration FewerCells where
  prior low : UInt 8
  prior high : UInt 8
  next sum : UInt 16 := cast(UInt 16, add(low, mul(high, uint(256))))
end

/-- a migration keeps the number of cells: 1 prior, 2 next -/
#guard_msgs (substring := true) in
noctium_migration MoreCells where
  prior low : UInt 8
  next low : UInt 16 := low
  next layout : UInt 16 := uint(512)
end

/-- a migration needs at least one prior cell -/
#guard_msgs (substring := true) in
noctium_migration NoCells where
end

/-- declare every prior cell before the next cells -/
#guard_msgs (substring := true) in
noctium_migration MixedOrder where
  prior low : UInt 8
  next low : UInt 16 := low
  prior high : UInt 8
  next high : UInt 16 := high
end

/-- unknown Noctium value 'amount' -/
#guard_msgs (substring := true) in
noctium_migration NoInputs where
  prior low : UInt 8
  next low : UInt 16 := amount
end

/-- unknown Noctium value 'sum' -/
#guard_msgs (substring := true) in
noctium_migration NextCellIsNotReadable where
  prior low : UInt 8
  prior high : UInt 8
  next sum : UInt 16 := low
  next copy : UInt 16 := sum
end

/-- Noctium expression type mismatch; use an explicit narrowing cast -/
#guard_msgs (substring := true) in
noctium_migration NeedsACast where
  prior total : UInt 16
  next total : UInt 8 := total
end

/-- nominal UInt values require an explicit cast and must match the target type -/
#guard_msgs (substring := true) in
noctium_migration NamedTypeNeedsACast where
  prior price : Cents
  next price : Total := price
end

/-- duplicate Noctium value 'low' -/
#guard_msgs (substring := true) in
noctium_migration SamePriorName where
  prior low : UInt 8
  prior low : UInt 8
  next first : UInt 16 := low
  next second : UInt 16 := low
end

/-- duplicate state declaration -/
#guard_msgs (substring := true) in
noctium_migration SameNextName where
  prior low : UInt 8
  prior high : UInt 8
  next sum : UInt 16 := low
  next sum : UInt 16 := high
end

/-- a migration cannot add or drop the last OpaqueBytes cell -/
#guard_msgs (substring := true) in
noctium_migration DropsTheLastOpaqueBytes where
  prior note : OpaqueBytes
  next note : Bool := true
end

#guard Value.ofStoredNumber? (.bytes 1) 256 == none
#guard Value.ofStoredNumber? (.bytes 1) 255 == some (.bytes 1 [255])
#guard Value.ofStoredNumber? (.bytes 2) 513 == some (.bytes 2 [1, 2])
#guard !Migration.marks {name := "bit", ty := .bool}
  {name := "version", ty := .uint 255, value := .uint 255 1}
#guard match Widen.entrypoint.effects with
  | [.readCell "count" .., .readCell "active" .., .readCell "owner" .., .readCell "label" ..,
     .writeCell "count" .., .writeCell "flags" .., .writeCell "owner" .., .writeCell "label" ..] => Bool.true
  | _ => Bool.false

end MigrationDeclaration
