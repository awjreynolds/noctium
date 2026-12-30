import Noctium.Frontend
open scoped Noctium

noctium_uint_type Kind0 := UInt 8
noctium_function helper(x0 : UInt 126,
      x1 : UIntRange 9223372036854775809) : Native where
  return elementAt(vector(cast(Native, 52435875175126190479447740508185965837690552500527637822603658699938581184512), cast(Native, 0)), 1)
end

noctium_witness_circuit Inputs0 with helper where
  private a0 : Native
  private a1 : Kind0
  private a2 : Kind0
  private a3 : Bool
  let v2 : Kind0 := a2
  if 452312848583266388373324160190187140051835877600158453279131187530910662654 < uint(0) then
    let v3 := cast(UInt 248, cast(Native, 65535))
  else
    assert disclose(eq(a2, a1)), "arm refused"
  end
  output o0 : Bool := disclose(boolXor(a3, a3))
  output o1 : Bool := disclose(elementAt(vector(elementAt(tuple(cast(UInt 64, 2714171386931325893), a3), 1), eq(0, 0), a3), let n4 := 254 in 0))
end

noctium_witness_circuit Inputs1 with helper where
  public a0 : Kind0
  public a1 : Kind0
  private a2 : Bool
  public a3 : Kind0
  if boolNot(true) then
    assert disclose(boolOr(a2, a2)), "arm refused"
  end
  output o0 : UInt 126 := field(either(disclose(a2), cast(UInt 126, 1), cast(UInt 126, 8818814887246708104563352281516612472)), left)
end

noctium_contract Subject where
  cell f0 : Bool
  map f1 : Native => Bool
  set f2 : Native
  tree f3 : Bytes32 => Bytes32 => Native
  constructor(p0 : Bool) where
    initialize f0 := p0
  end
  entry e0 uses Inputs0 where
    when disclose(eq(bytes(32, ""), bytes(32, ""))) assert boolOr(eq(bytes(63, ""), bytes(63, "zz")), eq(cast(UIntRange 4611686018427387905, cast(Native, 4611686018427387904)), add(1, 0))), "assertion 3"
    when eq(cast(Native, mul(1, uint(0))), sub(reduceBytes(Native, bytes(62, "")), cast(UInt 8, cast(Kind0, 255)))) remove f3[disclose(toBytes32(let v5 := cast(UInt 247, 113078212145816597093331040047546785012958969400039613319782796882727665664) in a0))][bytes(32, "a")]
    let v6 := cast(UInt 247, 1)
    member f1[mul(uint(2), cast(UIntRange 9223372036854775809, 9223372036854775808))] as known7
    when known7 read f1[mul(uint(2), cast(UIntRange 9223372036854775809, 9223372036854775808))] as r8
    when ite(cast(Bool, uint(40181)), eq(cast(Native, 0), cast(Native, o0)), boolAnd(false, o1)) size f1 as size9
  end
  entry e1 uses Inputs1 where
    when disclose(orElse(eq(o0, o0), boolOr(a2, a2))) read f0 as r10
    remove f3[persistentHash32(bytes(32, ""))][disclose(bytes(32, "a"))]
    if false then {
    } else {
      member f2[ite(boolXor(false, true), cast(Native, 255), ite(false, cast(Native, 52435875175126190479447740508185965837690552500527637822603658699938581184512), cast(Native, 52435875175126190479447740508185965837690552500527637822603658699938581184511)))] as known11
      member f2[cast(Native, 26217937587563095239723870254092982918845276250263818911301829349969290592256)] as known12
    }
    assert boolNot(o0 <= 0), "assertion 2"
    member f1[o0] as known13
    when known13 read f1[o0] as r14
  end
end
