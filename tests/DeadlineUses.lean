import Noctium.Frontend

namespace DeadlineTest
open scoped Noctium

noctium_circuit args where
  public answer : Bool
end

noctium_contract Door where
  sealed cell deadline : UInt 64
  cell seen : Bool
  map closed : Bool => UInt 8
  constructor(d : UInt 64) where
    initialize deadline := d
  end
  entry conditionOnly uses args where
    read deadline as limit
    blockTimeBefore(limit) as early
    when early write seen := true
  end
  entry operandOnly uses args where
    read deadline as limit
    blockTimeBefore(limit) as early
    write seen := early
  end
  entry absentKeyOnly uses args where
    read deadline as limit
    blockTimeBefore(limit) as early
    assert missing(closed[early]), "closed for this side"
  end
end

end DeadlineTest
