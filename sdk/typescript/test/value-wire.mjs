import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
import {join} from "node:path"
import {pathToFileURL} from "node:url"
import {test} from "node:test"
import * as sdk from "../dist/index.js"
import {schema} from "./generated/TypedWitness.ScalarWitness.claim.ts"

const web = process.argv[2]
const runtime = process.argv[3] ? await (await import(pathToFileURL(process.argv[3]))).openValueRuntime() :
  await import(pathToFileURL(join(web, "noctium_witness.js")))
if (!process.argv[3]) runtime.initSync({module: readFileSync(join(web, "noctium_witness_bg.wasm"))})
const wire = (codec, length) => sdk.valueWire(runtime, codec, length)
const fixture = name => JSON.parse(readFileSync(new URL("../../../tests/" + name, import.meta.url)))
const hex = text => Uint8Array.from(Buffer.from(text, "hex"))
const invalid = fn => assert.throws(fn, {name: "SdkError", code: "invalid_value"})
const decode = (pair, bytes) => pair.deserialize({schema: pair.schema, bytes})
function roundTrip(pair, value, bytes) {
  assert.deepEqual(pair.serialize(value), {schema: pair.schema, bytes})
  assert.deepEqual(decode(pair, bytes), value)
}

for (const row of fixture("compact/serialization-v0.json").cases) {
  const {type, id} = row
  let codec
  switch (type.kind) {
    case "uint": codec = sdk.integer(BigInt(type.max) + 1n); break
    case "field": codec = sdk.nativeField; break
    case "boolean": codec = sdk.boolean; break
    case "bytes": codec = sdk.fixedBytes(type.length); break
    case "struct":
      if (type.fields.length) continue
      codec = sdk.structure(type.name, {})
      break
    default: continue
  }
  test("Compact 0.38 " + id, () => {
    const bytes = hex(row.bytes)
    const pair = wire(codec, bytes.length)
    if (row.error) return invalid(() => decode(pair, bytes))
    const value = type.kind === "bytes" ? hex(row.value) :
      typeof row.value === "string" ? BigInt(row.value) : row.value
    roundTrip(pair, value, bytes)
  })
}

test("generated field bounds and exact length, including zero trailing bytes", () => {
  const expected = wire(schema.public.field("expected"), 3)
  roundTrip(expected, 255n, Uint8Array.of(0, 0, 255))
  for (const value of [-1n, 256n, 1, "1"]) invalid(() => expected.serialize(value))
  for (const bytes of [[0, 0], [0, 0, 1, 0], [0, 0, 1, 9]]) invalid(() => decode(expected, Uint8Array.from(bytes)))
  invalid(() => schema.public.field("unknown"))
  invalid(() => expected.deserialize(wire(sdk.boolean, 3).serialize(true)))
  invalid(() => expected.deserialize(wire(sdk.integer(255n), 3).serialize(1n)))
  invalid(() => wire(sdk.integer(65536n), 3).serialize(1n))
  roundTrip(wire(sdk.integer(65536n), 4), 300n, Uint8Array.of(0, 0, 44, 1))
})

test("nested structs bind nominal IDs, names, order and bounds in the shared wire frames", () => {
  const choice = (id, fields) => wire(sdk.structure(id, {inner: sdk.structure("Inner", fields)}), 5)
  const fields = {present: sdk.structBoolean, amount: sdk.structInteger(255n)}
  const pair = choice("Choice", fields)
  const frames = fixture("wire-frames.json")
  for (const present of [true, false]) {
    const frame = frames[present ? "presentUInt8" : "absentUInt8"]
    roundTrip(pair, {inner: {present, amount: 17n}}, Uint8Array.from(frame.bytes))
  }
  const frame = pair.serialize({inner: {present: true, amount: 1n}})
  for (const wrong of [choice("Other", fields), choice("Choice", {amount: fields.amount, present: fields.present}),
    choice("Choice", {...fields, amount: sdk.structInteger(254n)}),
    choice("Choice", {flag: fields.present, amount: fields.amount})])
    invalid(() => wrong.deserialize(frame))
  invalid(() => pair.serialize({inner: {amount: 17n}}))
  invalid(() => pair.serialize({inner: {present: true, amount: 256n}}))
  invalid(() => decode(pair, Uint8Array.of(0, 0, 2, 1, 0)))
})

test("shared strict padding refusals and zero-width Compact evidence", () => {
  const zero = fixture("zero-only-uint-codec-evidence.json")
  const pair = wire(sdk.integer(1n), 4)
  roundTrip(pair, 0n, Uint8Array.from(fixture("wire-frames.json").zeroUInt.bytes))
  invalid(() => decode(pair, Uint8Array.from(zero.nonzeroTrailingBytes)))
  const strict = fixture("strict-deserialize.json")
  for (const [id, codec] of [["boolean/padding", sdk.boolean],
    ["struct/padding", sdk.structure("Flag", {ok: sdk.structBoolean})]]) {
    const bytes = hex(strict.find(row => row.id === id).bytes)
    invalid(() => decode(wire(codec, bytes.length), bytes))
  }
})

test("only generated value layouts and bounded frames enter the bridge", () => {
  for (const codec of [sdk.noResult, sdk.nativeBoolMap, schema.public, sdk.structBoolean,
    sdk.structure("Unsupported", {bytes: sdk.fixedBytes(2)}), {...sdk.boolean}])
    invalid(() => wire(codec, 4))
  for (const length of [1, 3.5, 1025, NaN]) invalid(() => wire(sdk.boolean, length))
  const refused = request => assert.throws(() => runtime.contractValueWire(JSON.stringify(request)), code => code === 1)
  for (const token of ["JubjubScalar", "OpaqueBytes", "UIntRange<0>"])
    refused({tokens: [token], length: 34, data: {deserialize: Array(34).fill(0)}})
  refused({tokens: ["Bool"], length: 3, data: {deserialize: [0, 0, 1, 0]}})
  refused({tokens: ["Bool"], length: 3, data: {serialize: [true, false]}})
  refused({tokens: ["UIntRange<256>"], length: 3, data: {serialize: ["256"]}})
})
