import assert from "node:assert/strict"
import { auditRows, checkCodes, checkReadback, entry, print, value } from "./either-key-pair.mjs"

const refusal = part => "TwoCodeRelease: " + part + " differs from the offline expectation"
const first = refusal("the first state")
export const refusals = { verifierKey: refusal("the installed verifier key"), approvedA: first, approvedB: first,
  fingerprintA: first, fingerprintB: first }

export const places = [2, 5]

function run(order, lean, codes) {
  const [one, two] = order
  const known = { A: codes[0], B: codes[1], wrong: codes[2] }
  const code = name => ({ code: value(known[name]) })
  const names = ["wrong", one, one, "wrong", two, one, two, "wrong"]
  const states = [{ approvedA: false, approvedB: false }, ...lean[order]].map(({ approvedA, approvedB }) =>
    ({ fingerprintA: value(lean.A), fingerprintB: value(lean.B), approvedA, approvedB }))
  let done = 0
  const calls = names.map((name, i) => {
    const before = states[done]
    const refused = !places.includes(i + 1)
    if (!refused) done++
    return { operation: "approve", inputs: code(name), before, after: states[done], refused,
      outputs: refused ? {} : { released: lean[order][done - 1].released },
      ...(refused ? { message: name === "wrong" ? "unknown code" : "already approved" } : {}) }
  })
  calls[0].constructor = { codeHashA: value(lean.A), codeHashB: value(lean.B) }
  const rivals = [order === "AB" ? one : two, two]
  const steps = [order === "AB" ? 3 : 5, 7]
  const races = places.map((call, i) => ({ call, step: steps[i], fingerprint: "fingerprint" + rivals[i] }))
  const prints = { A: print(lean.A), B: print(lean.B) }
  checkCodes(calls, names, races, rivals, prints)
  return { label: order, calls, rivals, fields: lean[order].map(call => call.fields), names, races, prints }
}

export function releaseRuns(lean, codes) {
  assert.equal(codes.length, 3)
  for (const order of ["AB", "BA"])
    assert.deepEqual(lean[order].map(call => call.released), [false, true])
  return ["AB", "BA"].map(order => run(order, lean, codes))
}

export const releaseAudits = (rows, { prints }) => auditRows(rows, prints, places)

export function releaseRecord(reports, runs, readback) {
  assert.equal(reports.length, 2)
  const [left, right] = reports.map(({ audits, races }, index) => {
    const { fields, names, rivals, label, prints } = runs[index]
    const [deploy, ...calls] = audits
    checkReadback(audits, readback)
    assert.deepEqual(deploy.refused, refusals)
    assert.equal(deploy.parts, null)
    for (const [i, call] of calls.entries()) {
      assert.equal(call.refused, null)
      const operations = call.parts?.guaranteed?.operations
      assert(Number.isSafeInteger(operations) && operations > 0)
      assert.deepEqual(call.parts, { guaranteed: { operations, fields: fields[i] }, fallible: null })
      assert(audits[i].height < call.included, "a state was read after the next call")
    }
    const sent = races.map(({ fingerprint }) => Object.keys(prints).find(name => prints[name] === fingerprint))
    assert.deepEqual(sent, rivals, "the client proved another rival than planned")
    const rows = names.map((code, i) => {
      const place = places.indexOf(i + 1)
      if (place < 0) return [i + 1, { code, refused: "before the proof" }]
      const { state, from, to } = races[place]
      return [i + 1, { code, ...entry(calls[place]), rival: { code: sent[place],
        refused: "by the node, StaleState/ReadMismatch/104", stateSha256: state, absentFrom: from, absentTo: to } }]
    })
    return [label, { address: deploy.address, deploy: { ...entry(deploy), refused: deploy.refused },
      calls: Object.fromEntries(rows) }]
  })
  assert.notEqual(left[1].address, right[1].address)
  assert.equal(left[1].calls[5].stateSha256, right[1].calls[5].stateSha256)
  assert.notEqual(left[1].calls[2].stateSha256, right[1].calls[2].stateSha256)
  return Object.fromEntries([left, right])
}
