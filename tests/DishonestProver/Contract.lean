import Noctium.Frontend
open scoped Noctium

noctium_circuit splitInputs where
  public account : Native
  public total : UInt 16
  public mark : Bytes 3
  public limit : UIntRange 1000
  private left : UInt 16
  private right : UInt 16
  private low : UInt 8
  private small : UIntRange 1000
  private approved : Bool
  private code : Bytes 3
  private spare : UInt 8
  public floor : UInt 7
  private odd : UInt 7
  assert eq(add(left, right), total), "wrong split"
  assert low <= left, "low exceeds left"
  assert small <= limit, "small exceeds limit"
  assert approved, "not approved"
  assert eq(code, mark), "wrong code"
  assert floor <= odd, "odd below floor"
  output share : UInt 8 := disclose(low)
end

noctium_contract Split where
  cell current : UInt 16
  cell active : Bool
  cell label : Bytes 32
  map sums : Native => UInt 16
  constructor() where
    initialize active := true
  end
  entry store uses splitInputs where
    read active as isOpen
    assert isOpen, "closed"
    read current as previous
    assert previous <= total, "total decreased"
    member sums[account] as known
    when known read sums[account] as sum
    when known read label as tag
    insert sums[account] := cast(UInt 16, add(sum, total))
    write current := total
    return kept : UInt 8 := share
  end
end
