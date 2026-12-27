import Noctium.Compiler

open scoped Noctium
open Noctium

noctium_uint_type Score := UInt 8
noctium_uint_type Level := UInt 8

noctium_witness_circuit releases where
  private value : Native
  private points : UInt 8
  prove eq(disclose(cast(Score, points)), cast(Score, 7))
  prove eq(disclose(cast(Level, points)), cast(Level, 7))
  output short : Bytes 34 := disclose(serialize(value, 34))
  output long : Bytes 36 := disclose(serialize(value, 36))
end

#guard releases.__observation.explicitReleases ==
  ["cast(Score, points)", "cast(Level, points)", "serialize(value, 34)", "serialize(value, 36)"]
#guard releases.__observation.authoredProves ==
  ["eq(disclose(cast(Score, points)), cast(Score, 7))",
    "eq(disclose(cast(Level, points)), cast(Level, 7))"]

noctium_witness_circuit decodes where
  private short : Bytes 34
  private first : Bytes 36
  private second : Bytes 36
  prove eq(deserialize(Native, short), 1)
  prove eq(deserialize(Native, first), 1)
  output one : Native := disclose(deserialize(Native, first))
  output two : Native := disclose(deserialize(Native, second))
  output sum : Native := disclose(add(deserialize(Native, second), 1))
  output field : Curve25519Base := disclose(deserialize(Curve25519Base, first))
  output scalar : Curve25519Scalar := disclose(deserialize(Curve25519Scalar, first))
end

#guard decodes.__observation.explicitReleases ==
  ["deserialize(Native, first)", "deserialize(Native, second)",
    "add(deserialize(Native, second), 1)", "deserialize(Curve25519Base, first)",
    "deserialize(Curve25519Scalar, first)"]
#guard decodes.__observation.authoredProves ==
  ["eq(deserialize(Native, short), 1)", "eq(deserialize(Native, first), 1)"]
