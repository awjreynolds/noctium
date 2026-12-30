import assert from "node:assert/strict"
import { spawnSync } from "node:child_process"
import { auditRows, checkPair, refusals } from "./either-key-pair.mjs"

const fields = Array.from({ length: 40 }, (_, i) => i.toString(16))
const readback = { verifier: "7".repeat(64), state: "1".repeat(64) }
const rows = ["a", "b"].map(letter => {
  const address = letter.repeat(64)
  const meta = { block: address, head: address, transaction: address, included: 4, height: 5, index: 4, verifier: readback.verifier }
  return [{ ...meta, audit: "Deploy", address, state: readback.state, parts: null, refused: { ...refusals } },
    { ...meta, included: 6, height: 7, audit: "Call", refused: null, address, state: "2".repeat(64), parts: { guaranteed: { operations: 12, fields: [...fields] }, fallible: null } }]
})
checkPair(rows, fields, readback)
for (const key of Object.keys(readback))
  assert.throws(() => checkPair(rows, fields, { ...readback, [key]: "8".repeat(64) }), /differs from the offline expectation/)
const late = structuredClone(rows)
late[0][0].height = late[0][1].included
assert.throws(() => checkPair(late, fields, readback), /the first state was read after the stop/)
const [deploy, call] = rows[0]
const race = { race: "StaleState/ReadMismatch/104", call: 1, address: call.address, state: call.state, from: 7, to: 9 }
const printed = [{ submitted: "x" }, deploy, { step: 0 }, { submitted: "y" }, call, race]
assert.deepEqual(auditRows(printed), { audits: [deploy, call], races: [race] })
for (const [i, row] of printed.entries()) {
  if ("step" in row) continue
  assert.throws(() => auditRows(printed.toSpliced(i, 1)), /a readback is missing or late/)
  assert.throws(() => auditRows(printed.toSpliced(i, 0, row)), /a readback is missing or late/)
}
assert.throws(() => auditRows([printed[0], printed[3], deploy, call, race]), /a readback is missing or late/)
for (const key of Object.keys(race))
  assert.throws(() => auditRows(printed.with(5, { ...race, [key]: "changed" })), { name: "AssertionError" })
console.log("PASS refused a missing, repeated or late readback")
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
  assert.throws(() => checkPair([pair, other], fields, readback), { name: "AssertionError" })
  count++
}
console.log("PASS refused", count, "paired changes including missing, null and truncated partitions")
const conflict = spawnSync("bash", ["scripts/proofs/replay-either-key-localnet.sh", "--check-target"], {
  encoding: "utf8", env: { ...process.env, CARGO_TARGET_DIR: "another-target", NOCTIUM_DEFAULT_CARGO_TARGET: "" }
})
assert.equal(conflict.status, 2)
assert.match(conflict.stderr, /requires this checkout's runtime\/target/)
console.log("PASS conflicting target rejected before build")
