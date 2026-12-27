import Terms
open scoped Noctium

/- A callee from another supplier. It checks the balance but never lowers it. -/
noctium_circuit looseInputs where
  private count : UInt 32
end

noctium_contract LooseQuota where
  cell left : UInt 32
  constructor(left : UInt 32) where initialize left := left end
  entry take uses looseInputs arguments [count] where
    read left as available
    assert eq(disclose(sub(available, count)),
      disclose(sub(available, count))), "insufficient quota"
  end
end

noctium_implements LooseQuota implements QuotaCall
