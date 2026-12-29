import Noctium
open scoped Noctium

namespace One
noctium_circuit request where
  private wide : UInt 32
  output tag : UInt 8 := disclose(cast(UInt 8, wide))
end
noctium_contract Store where
  cell total : UInt 8
  entry save uses request where
    write total := tag
  end
end
end One

namespace Two
noctium_circuit request where
  private small : UInt 8
  output tag : UInt 8 := disclose(small)
end
noctium_contract Store where
  cell total : UInt 8
  entry save uses request where
    write total := tag
  end
end
end Two
