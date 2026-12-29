import Noctium.Backend.Impact.EvaluatedJson
import Noctium.Compiler

open scoped Noctium
open Noctium

noctium_circuit keys where
  private text : OpaqueString
  private binary : OpaqueBytes
  private point : JubjubPoint
  private scalar : JubjubScalar
  private amount : UInt 64
end

noctium_contract KeyCollections where
  map amounts : OpaqueString => UInt 64
  map points : JubjubPoint => UInt 64
  tree nested : OpaqueString => OpaqueBytes => UInt 64
  tree curves : JubjubPoint => JubjubScalar => UInt 64
  set labels : OpaqueString
  set binaries : OpaqueBytes
  set scalars : JubjubScalar
  tree groups : OpaqueBytes => Set JubjubPoint
  tree records : struct Key {
    label : OpaqueString
    payload : OpaqueBytes
    location : JubjubPoint
    index : JubjubScalar
  } => UInt 64
  set pairs : struct Pair { label : OpaqueString payload : OpaqueBytes }

  entry flat uses keys arguments [text, binary, point, scalar, amount] where
    insert amounts[disclose(text)] := disclose(amount)
    insert points[disclose(point)] := disclose(amount)
    member amounts[disclose(text)] as found
    read points[disclose(point)] as saved
    remove amounts[disclose(text)]
    remove points[disclose(point)]
    return present : Bool := found
    return stored : UInt 64 := saved
  end

  entry paths uses keys arguments [text, binary, point, scalar, amount] where
    insertDefault nested[disclose(text)]
    insert nested[disclose(text)][disclose(binary)] := disclose(amount)
    member nested[disclose(text)][disclose(binary)] as found
    read nested[disclose(text)][disclose(binary)] as saved
    remove nested[disclose(text)][disclose(binary)]
    insertDefault curves[disclose(point)]
    insert curves[disclose(point)][disclose(scalar)] := disclose(amount)
    read curves[disclose(point)][disclose(scalar)] as other
    remove curves[disclose(point)][disclose(scalar)]
    return present : Bool := found
    return stored : UInt 64 := saved
    return second : UInt 64 := other
  end

  entry sets uses keys arguments [text, binary, point, scalar, amount] where
    insert labels[disclose(text)]
    insert binaries[disclose(binary)]
    insert scalars[disclose(scalar)]
    insertDefault groups[disclose(binary)]
    insert groups[disclose(binary)][disclose(point)]
    member groups[disclose(binary)][disclose(point)] as found
    remove groups[disclose(binary)][disclose(point)]
    remove labels[disclose(text)]
    remove binaries[disclose(binary)]
    remove scalars[disclose(scalar)]
    return present : Bool := found
  end

  entry mixed uses keys arguments [text, binary, point, scalar, amount] where
    insert records[fields(disclose(text), disclose(binary), disclose(point), disclose(scalar))] := disclose(amount)
    read records[fields(disclose(text), disclose(binary), disclose(point), disclose(scalar))] as saved
    remove records[fields(disclose(text), disclose(binary), disclose(point), disclose(scalar))]
    insert pairs[fields(disclose(text), disclose(binary))]
    member pairs[fields(disclose(text), disclose(binary))] as found
    remove pairs[fields(disclose(text), disclose(binary))]
    return present : Bool := found
    return stored : UInt 64 := saved
  end
end

noctium_circuit keyOffers where
  private offered : OfferedCoin
  private text : OpaqueString
  private binary : OpaqueBytes
  private point : JubjubPoint
  private scalar : JubjubScalar
end

noctium_contract KeyCoins where
  tree byText : OpaqueString => Coin
  tree byPoint : JubjubPoint => Coin
  tree byScalar : JubjubScalar => Coin
  tree byPath : OpaqueString => OpaqueBytes => Coin

  entry deposit uses keyOffers arguments [offered, text, binary, point, scalar] where
    receiveCoin(disclose(offered), anyColor) as coin
    insert byText[disclose(text)] := coin
    insert byPoint[disclose(point)] := coin
    insert byScalar[disclose(scalar)] := coin
    insert byPath[disclose(text)][disclose(binary)] := coin
  end
end

private def compiles (contract : Contract) : _root_.Bool :=
  contract.entrypoints.all fun ep =>
    (Disclosure.entrypoint ep).isOk &&
    (Backend.Zkir.lowerEntrypoint contract.state ep .rangeAndAssertions).isOk

#guard KeyCollections.entrypoints.length == 4 && compiles KeyCollections
#guard KeyCoins.entrypoints.length == 1 && compiles KeyCoins

private def keyContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unexpected hash"
  compactBinaryKeys := Bool.true
  opaqueBytesCompress := fun bytes => pure bytes.length
}

#guard match runEffectWithEnv keyContext
    (.setInsertRecord "pairs" [] [.mk .opaqueString (.ref "s"), .mk .opaqueBytes (.ref "b"),
      .mk .jubjubScalar (.ref "n")])
    [("s", .opaqueString "é"), ("b", .opaqueBytes [97, 1]), ("n", .jubjubScalar 7)]
    {trees := [("pairs", .map [])]} with
  | .ok (_, {trees := [("pairs", .map [(.record fields, _)])], ..}) =>
    fields == [(.opaqueString, [195, 169]), (.opaqueBytes, [97, 1]), (.jubjubScalar, [7])]
  | _ => Bool.false

#guard match (Backend.Impact.Aligned.nativeFields [.native 258, .native 3]).toJson keyContext [] with
  | .ok obj => (obj.getObjVal? "value").toOption == some (Lean.toJson [[2, 1], [3]])
  | _ => Bool.false

#guard match KeyCoins.entrypoints.head?.bind fun ep =>
    (Backend.Impact.lower KeyCoins.state ep).toOption with
  | some plan =>
    (plan.operations.any fun op => match op with
      | .push (.nativeFields [.jubjubCoordinate _ 0, .jubjubCoordinate _ 1]) _ => Bool.true
      | _ => Bool.false) &&
    (plan.operations.any fun op => match op with
      | .push (.field (.jubjubScalarToNative _)) _ => Bool.true
      | _ => Bool.false)
  | _ => Bool.false

private def keyProjection (bytes : List Nat) : Except String Nat :=
  (Expr.opaqueBytesProjection (.ref "key")).eval keyContext [("key", .opaqueBytes bytes)]

#guard (keyProjection []).toOption == some 0
#guard (keyProjection [97]).toOption == some 1
#guard (keyProjection [97, 1]).toOption == some 2
#guard match keyProjection [97, 0] with
  | .error message => message == "noncanonical binary key"
  | .ok _ => Bool.false
