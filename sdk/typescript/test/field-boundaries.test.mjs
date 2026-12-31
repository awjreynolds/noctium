import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
import {test} from "node:test"
import {integer, nativeField} from "../dist/index.js"

test("shared field boundaries", () => {
  const cases = JSON.parse(readFileSync(new URL("../../../tests/boundaries/field.json", import.meta.url)))
  assert.equal(cases.length, 5)
  const decimal = integer(1n << 256n)
  for (const row of cases) {
    for (const [codec, valid] of [[decimal, row.decimal], [nativeField, row.field]]) {
      if (valid) assert.equal(codec.encode(codec.decode(row.text)), row.text)
      else assert.throws(() => codec.decode(row.text), {code: "invalid_value"})
    }
  }
})

test("generated text arguments and Compact bytes", async () => {
  const {opaqueString, constructorString} = await import("../dist/index.js")
  const rows = JSON.parse(readFileSync(new URL("../../../tests/fixtures/opaque-texts.json", import.meta.url)))
  for (const {text, stored} of rows) {
    if (stored === null) continue
    assert.equal(constructorString.encode(text), text)
    const argument = opaqueString.encode(text)
    assert.deepEqual(argument, {kind: "opaqueString", value: text})
    assert.equal(Buffer.from(opaqueString.decode(argument)).toString("hex"), stored)
  }
})

test("invalid text stops before proof", async () => {
  const {opaqueString, constructorString} = await import("../dist/index.js")
  const limit = "é".repeat(16382)
  for (const codec of [opaqueString, constructorString]) {
    assert.equal(codec.decode(codec.encode(limit)), limit)
    for (const [text, reason] of [[limit + "a", /32765 bytes.*32764/], ["\ud800", /surrogate/],
      ["x\udc00y", /surrogate/], ["abc\0", /zero byte/]]) {
      assert.throws(() => codec.encode(text), reason)
      assert.throws(() => codec.decode(codec === opaqueString ? {kind: "opaqueString", value: text} : text), reason)
    }
    for (const value of [1, new Uint8Array(), null]) assert.throws(() => codec.encode(value), {code: "invalid_value"})
  }
  for (const value of ["text", {kind: "bytes", value: "text"}, {kind: "opaqueString", value: "ok", extra: 1}])
    assert.throws(() => opaqueString.decode(value), {code: "invalid_value"})
})
