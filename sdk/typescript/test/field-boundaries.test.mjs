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
