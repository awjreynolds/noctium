import assert from "node:assert/strict"
import { createHash } from "node:crypto"
import { places, refusals, releaseAudits, releaseRecord, releaseRuns } from "./release-run.mjs"

const hash = text => createHash("sha256").update(text).digest("hex")
const codes = ["code A", "code B", "wrong code"].map(text => createHash("sha256").update(text).digest())
const digestOf = code => Array.from(createHash("sha256").update(code).digest())
const landed = (approvedA, approvedB, name) => ({ approvedA, approvedB, released: approvedA && approvedB, fields: [name, "1"] })
const lean = { A: digestOf(codes[0]), B: digestOf(codes[1]),
  AB: [landed(true, false, "a"), landed(true, true, "ab")], BA: [landed(false, true, "b"), landed(true, true, "ba")] }
const runs = releaseRuns(lean, codes)
for (const { label, calls, races } of runs) {
  assert.deepEqual(calls.map(call => call.refused), [true, false, true, true, false, true, true, true])
  assert.deepEqual(calls.map(({ after }) => [after.approvedA, after.approvedB]).slice(-4), Array(4).fill([true, true]))
  for (const [i, call] of calls.entries()) {
    if (call.refused) assert.deepEqual(call.before, call.after)
    if (i) assert.deepEqual(call.before, calls[i - 1].after)
  }
  const same = races.map(({ call, step }) => JSON.stringify(calls[step - 1].inputs) === JSON.stringify(calls[call - 1].inputs))
  assert.deepEqual(same, [label === "AB", true])
}
const readback = { verifier: hash("key"), state: hash("first") }
const printed = runs.map(({ label, fields, prints, rivals }, r) => {
  const base = 100 * r
  const row = (audit, included, state, extra) => ({ audit, address: hash(label), height: included, head: hash("block" + included),
    block: hash("block" + included), included, index: 1, transaction: hash("tx" + included), state, verifier: readback.verifier, ...extra })
  const states = [hash(label + "one"), hash("both")]
  return [{ submitted: "x" }, row("Deploy", base + 5, readback.state, { parts: null, refused: { ...refusals } }), { step: 0 },
    ...states.flatMap((state, i) => {
      const at = base + 8 + 6 * i
      return [{ refused: 1 }, { submitted: "y" },
        row("Call", at, state, { refused: null, parts: { guaranteed: { operations: 9, fields: fields[i] }, fallible: null } }),
        { race: "StaleState/ReadMismatch/104", call: places[i], fingerprint: prints[rivals[i]], address: hash(label), state, from: at, to: at + 2 }]
    })]
})
const accept = rows => releaseRecord(rows.map((lines, r) => releaseAudits(lines, runs[r])), runs, readback)
const record = accept(printed)
assert.deepEqual(Object.keys(record), ["AB", "BA"])
assert.deepEqual(Object.values(record.AB.calls).map(call => call.code), ["wrong", "A", "A", "wrong", "B", "A", "B", "wrong"])
assert.deepEqual([record.AB, record.BA].map(run => [run.calls[2].rival.code, run.calls[5].rival.code]), [["A", "B"], ["A", "A"]])
let count = 0
for (const [r, rows] of printed.entries()) {
  for (const [i, row] of rows.entries()) {
    if (!row.audit && !row.race) continue
    for (const changed of [rows.toSpliced(i, 1), rows.toSpliced(i, 0, row)]) {
      assert.throws(() => accept(printed.with(r, changed)), /a readback is missing or late/)
      count++
    }
    for (const key of Object.keys(row).filter(key => !["head", "block", "transaction", "index"].includes(key))) {
      const other = typeof row[key] === "number" ? -1 : key === "address" || key === "state" ? hash("other") : "changed"
      if (key === "audit" || key === "race") continue
      assert.throws(() => accept(printed.with(r, rows.with(i, { ...row, [key]: other }))), { name: "AssertionError" }, label(r, i, key))
      count++
    }
  }
}
const call = printed[0].findIndex(row => row.audit === "Call")
const edited = (place, change) => {
  const rows = structuredClone(printed)
  change(rows[0][place], rows)
  return () => accept(rows)
}
assert.throws(edited(call, row => { row.parts.guaranteed.fields[0] = "other" }), /strictly deep-equal/)
assert.throws(edited(call, row => { row.parts.fallible = { operations: 1, fields: [] } }), /strictly deep-equal/)
assert.throws(edited(1, row => { row.height = 8 }), /a state was read after the next call/)
assert.throws(edited(1, (_, rows) => { for (const row of rows[0]) if (row.address) row.address = hash("BA") }), /address|unequal/)
assert.throws(edited(1, (_, rows) => { for (const row of rows[0]) if (row.state === hash("both")) row.state = hash("less") }), /strictly equal/)
const swapped = structuredClone(printed)
swapped[1].find(row => row.race).fingerprint = runs[1].prints.B
assert.throws(() => accept(swapped), /the client proved another rival than planned/)
assert.throws(edited(call + 1, row => { row.from-- }), { name: "AssertionError" })
function label(...parts) { return "accepted a changed " + parts.join(" ") }
console.log("PASS refused", count + 7, "changes to the rows of the two releases")
