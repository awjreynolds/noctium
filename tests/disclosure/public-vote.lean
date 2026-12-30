import Noctium
open scoped Noctium

noctium_circuit ballot where
  private choice : Bool
  output voteDelta : Native := disclose(select(choice, 1, 0))
end

noctium_contract Poll where
  cell total : Native
  constructor() where
    initialize total := 0
  end
  entry vote uses ballot where
    read total as before
    write total := add(before, voteDelta)
  end
end
