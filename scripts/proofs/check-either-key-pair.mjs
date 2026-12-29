import assert from "node:assert/strict"
import { spawnSync } from "node:child_process"
import { checkPair } from "./either-key-pair.mjs"

const fields = Array.from({ length: 40 }, (_, i) => i.toString(16))
const rows = ["a", "b"].map(letter => {
  const address = letter.repeat(64)
  const meta = { block: address, head: address, transaction: address, height: 5, index: 4 }
  return [{ ...meta, audit: "Deploy", address, state: "1".repeat(64), parts: null },
    { ...meta, audit: "Call", address, state: "2".repeat(64), parts: { guaranteed: { operations: 12, fields: [...fields] }, fallible: null } }]
})
checkPair(rows, fields)
function* changes(value) {
  if (value && typeof value === "object") {
    if (Array.isArray(value)) {
      for (let i = 0; i <= value.length; i++) yield value.toSpliced(i, 0, null)
    } else yield { ...value, extra: true }
    for (const [key, item] of Object.entries(value)) {
      const reduced = structuredClone(value)
      if (Array.isArray(value)) reduced.splice(Number(key), 1)
      else delete reduced[key]
      yield reduced
      for (const replacement of changes(item)) {
        const changed = structuredClone(value)
        changed[key] = replacement
        yield changed
      }
    }
  } else yield typeof value === "number" ? -1 : "changed"
  if (value !== null) yield null
}
let count = 0
for (const pair of changes(rows[0])) {
  const other = structuredClone(pair)
  if (Array.isArray(other)) for (const row of other) if (row?.address === rows[0][0].address) row.address = rows[1][0].address
  assert.throws(() => checkPair([pair, other], fields), { name: "AssertionError" })
  count++
}
console.log("PASS refused", count, "paired changes including missing, null and truncated partitions")
const conflict = spawnSync("bash", ["scripts/proofs/replay-either-key-localnet.sh", "--check-target"], {
  encoding: "utf8", env: { ...process.env, CARGO_TARGET_DIR: "another-target", NOCTIUM_DEFAULT_CARGO_TARGET: "" }
})
assert.equal(conflict.status, 2)
assert.match(conflict.stderr, /requires this checkout's runtime\/target/)
console.log("PASS conflicting target rejected before build")
