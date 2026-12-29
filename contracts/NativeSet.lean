import Noctium.Frontend

open scoped Noctium

noctium_circuit setInputs where
  public bucket : Native
  public tag : Bytes32
  public adding : Bool
  public removing : Bool
  public clearing : Bool
end

noctium_circuit setInspection where
  private bucket : Native
  public enabled : Bool
end

noctium_contract NativeSet where
  set registered : Bytes32
  tree groups : Native => Set Bytes32
  entry update uses setInputs where
    member groups[bucket] as initialized
    when eq(initialized, false) reset groups[bucket]
    when adding insert registered[tag]
    when adding insert groups[bucket][tag]
    when removing remove registered[tag]
    when removing remove groups[bucket][tag]
    when clearing reset registered
    when clearing reset groups[bucket]
    member registered[tag] as present
    member groups[bucket][tag] as inGroup
    size registered as total
    size groups[bucket] as groupSize
    return containsTag : Bool := present
    return groupContainsTag : Bool := inGroup
    return totalTags : UInt 64 := total
    return groupTags : UInt 64 := groupSize
    return isEmpty : Bool := eq(total, uint(0))
  end
  entry inspect uses setInspection where
    isEmpty registered as noTags
    isEmpty groups as noGroups
    when enabled isEmpty groups[disclose(bucket)] as groupEmpty
    return registeredEmpty : Bool := noTags
    return groupsEmpty : Bool := noGroups
    return selectedEmpty : Bool := groupEmpty
  end
end
