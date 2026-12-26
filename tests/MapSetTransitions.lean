import Noctium.Frontend

open scoped Noctium

noctium_circuit collectionPath where
  public owner : Native
  public bucket : Native
  public item : UInt 8
  public enabled : Bool
end

-- Keep guarded operations separate so an earlier read cannot mask a missing
-- ancestor or cause an inactive operation to resolve its path.
noctium_contract MapSetTransitions where
  tree routes : Native => struct RouteKey {
    active : Bool
    index : UInt 8
  } => Native
  tree members : Native => Native => Set UInt 8

  entry clearRoutes uses collectionPath where
    when enabled reset routes[owner]
    member routes[owner] as initialized
    return hasOwner : Bool := initialized
  end
  entry put uses collectionPath where
    when enabled insert routes[owner][fields(true, item)] := bucket
    when enabled read routes[owner][fields(true, item)] as destination
    return stored : Native := destination
  end
  entry follow uses collectionPath where
    when enabled read routes[owner][fields(true, item)] as destination
    when enabled insert members[owner][destination][item]
    return selected : Native := destination
  end
  entry hasRoute uses collectionPath where
    when enabled member routes[owner][fields(true, item)] as present
    return found : Bool := present
  end
  entry routesEmpty uses collectionPath where
    when enabled isEmpty routes[owner] as vacant
    return empty : Bool := vacant
  end
  entry countRoutes uses collectionPath where
    when enabled size routes[owner] as count
    return selectedCount : UInt 64 := count
  end

  entry openOwner uses collectionPath where
    insertDefault members[owner]
  end
  entry clearMembers uses collectionPath where
    when enabled reset members[owner][bucket]
  end
  entry addMember uses collectionPath where
    when enabled insert members[owner][bucket][item]
  end
  entry dropMember uses collectionPath where
    when enabled remove members[owner][bucket][item]
  end
  entry countMembers uses collectionPath where
    when enabled size members[owner][bucket] as count
    return selectedCount : UInt 64 := count
  end
  entry membersEmpty uses collectionPath where
    when enabled isEmpty members[owner][bucket] as vacant
    return empty : Bool := vacant
  end
  entry hasMember uses collectionPath where
    when enabled member members[owner][bucket][item] as present
    return found : Bool := present
  end
end

#guard (MapSetTransitions.validate Noctium.Capabilities.source).isOk

-- A scalar Set insertion must retain its explicit guard at every path depth.
#guard ["addMember", "follow"].all fun name =>
  match MapSetTransitions.entrypoints.find? (·.name == name) with
  | some ep => !ep.effects.isEmpty && ep.effectGuards.length == ep.effects.length &&
      ep.effectGuards.all Option.isSome
  | none => Bool.false

noctium_circuit privateSetGuard where
  private enabled : Bool
end

/-- undisclosed private control from parameter 'enabled' -/
#guard_msgs (substring := true) in
noctium_contract UnreleasedSetActivity where
  tree tags : Native => Set Native
  entry update uses privateSetGuard where
    when enabled insert tags[1][2]
  end
end
