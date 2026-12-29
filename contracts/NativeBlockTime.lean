import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit timeInputs where
  public cutoff : UInt 64
  public enabled : Bool
end

noctium_contract NativeBlockTime where
  entry checkTime uses timeInputs where
    if enabled then {
      when eq(enabled, false) blockTimeAtOrAfter(cutoff) as skipped
      assert eq(skipped, false), "skipped must be false"
    } else {}
    when enabled blockTimeBefore(cutoff) as before
    when enabled blockTimeAfter(cutoff) as after
    when enabled blockTimeAtOrAfter(cutoff) as atOrAfter
    when enabled blockTimeAtOrBefore(cutoff) as atOrBefore
    return beforeDeadline : Bool := before
    return afterDeadline : Bool := after
    return atOrAfterDeadline : Bool := atOrAfter
    return atOrBeforeDeadline : Bool := atOrBefore
  end
end
