import Noctium.Frontend
open scoped Noctium

noctium_circuit nestedStateBounds where
  public owner : Bytes32
  public bucket : Native
end

/-- error: unsupported Noctium type 'Kernel' -/
#guard_msgs in
noctium_contract RejectNestedKernel where
  tree ledgerMap : Bytes32 => Kernel
  entry inspect uses nestedStateBounds where
    member ledgerMap[owner] as present
  end
end

/-- error: nested map read must select a scalar or composite value -/
#guard_msgs in
noctium_contract RejectIncompletePath where
  tree ledgerMap : Bytes32 => Native => Native
  entry inspect uses nestedStateBounds where
    read ledgerMap[owner] as selected
  end
end

/-- error: nested map path continues through a Counter value -/
#guard_msgs in
noctium_contract RejectPathPastCounter where
  tree ledgerMap : Bytes32 => Counter
  entry inspect uses nestedStateBounds where
    read ledgerMap[owner][bucket] as selected
  end
end

noctium_interface Desk where
  entry price accepts [] yields [amount : Native]
end

/-- error: unsupported Noctium type -/
#guard_msgs in
noctium_contract RejectReferenceKey where
  tree ledgerMap : ContractRef Desk => Native
  entry inspect uses nestedStateBounds where
    member ledgerMap[owner] as present
  end
end

/--
error: A tuple, Vector, Maybe or Either type is not supported here.
help: For a whole value, declare its type in a codec. Then write 'noctium_witness_circuit name using codecName where' and 'private value : Payload codecName'.
-/
#guard_msgs in
run_cmd do
  let tuple ← `(nltype| [Native, Bool])
  discard (Noctium.readTy tuple)
