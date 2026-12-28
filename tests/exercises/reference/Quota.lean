import Terms
open scoped Noctium

noctium_circuit takeInputs where
  private count : UInt 32
end

noctium_contract Quota where
  cell left : UInt 32
  constructor(left : UInt 32) where initialize left := left end
  entry take uses takeInputs arguments [count] where
    read left as available
    write left := disclose(sub(available, count))
  end
end

noctium_implements Quota implements QuotaCall

#guard (Quota.constructor.getD {}).initializers.map (·.state) ==
  ["left"]
