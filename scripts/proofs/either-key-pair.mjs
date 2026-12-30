import assert from "node:assert/strict"
import { createHash } from "node:crypto"

const refusal = part => "EitherKey: " + part + " differs from the offline expectation"
export const refusals = { verifierKey: refusal("the installed verifier key"), stopped: refusal("the first state"),
  fingerprintA: refusal("the first state"), fingerprintB: refusal("the first state") }

export const value = bytes => ({ kind: "bytes", values: Array.from(bytes) })

const digest = bytes => createHash("sha256").update(Buffer.from(bytes)).digest("hex")
export const print = bytes => Buffer.from(bytes).toString("hex")

export function checkCodes(calls, names, races, rivals, prints) {
  assert.equal(calls.length, names.length)
  for (const [i, { inputs }] of calls.entries()) {
    const found = Object.keys(prints).filter(name => prints[name] === digest(inputs.code.values))
    assert.deepEqual(found, names[i] === "wrong" ? [] : [names[i]], "call " + (i + 1) + " has another code than " + names[i])
  }
  assert.deepEqual(races.map(({ step }) => names[step - 1]), rivals, "a rival is another step than planned")
}

export function auditRows(rows, prints, places = [1]) {
  const kinds = rows.map(row => row.audit ?? (row.race && "Race") ?? (row.submitted && "Submitted")).filter(Boolean)
  assert.deepEqual(kinds, ["Submitted", "Deploy", ...places.flatMap(() => ["Submitted", "Call", "Race"])], "a readback is missing or late")
  const audits = rows.filter(row => row.audit)
  const races = rows.filter(row => row.race)
  for (const [i, { from, to, fingerprint, ...race }] of races.entries()) {
    const { address, state, height } = audits[i + 1]
    assert(Object.values(prints).includes(fingerprint), "a rival with an unknown fingerprint")
    assert.deepEqual(race, { race: "StaleState/ReadMismatch/104", call: places[i], address, state })
    assert(Number.isSafeInteger(from) && Number.isSafeInteger(to) && height <= from && from + 2 <= to)
  }
  return { audits, races }
}

export function checkReadback(audits, readback) {
  for (const row of audits) {
    assert.deepEqual(Object.keys(row).sort(), ["address","audit","block","head","height","included","index","parts","refused","state","transaction","verifier"])
    for (const key of ["block", "head", "transaction"]) assert.match(row[key], /^[0-9a-f]{64}$/)
    assert(Number.isSafeInteger(row.included) && row.included > 0)
    assert(Number.isSafeInteger(row.height) && row.height >= row.included)
    assert(Number.isSafeInteger(row.index) && row.index >= 0)
    assert.match(row.address, /^[0-9a-f]{64}$/)
    assert.match(row.state, /^[0-9a-f]{64}$/)
    assert.equal(row.address, audits[0].address)
    assert.equal(row.verifier, readback.verifier, "the installed key differs from the offline expectation")
  }
  assert.equal(audits[0].state, readback.state, "the first state differs from the offline expectation")
}

export function checkPair(reports, fields, readback) {
  assert.equal(reports.length, 2)
  assert.equal(fields.length, 40)
  for (const pair of reports) {
    assert(Array.isArray(pair) && pair.every(row => row && typeof row === "object"))
    assert.deepEqual(pair.map(row => row.audit), ["Deploy", "Call"])
    const [deploy, call] = pair
    checkReadback(pair, readback)
    assert.deepEqual(deploy.refused, refusals)
    assert.equal(call.refused, null)
    assert(deploy.height < call.included, "the first state was read after the stop")
    assert.notEqual(deploy.state, call.state)
    assert.equal(deploy.parts, null)
    assert.deepEqual(call.parts, { guaranteed: { operations: 12, fields }, fallible: null })
  }
  assert.notEqual(reports[0][0].address, reports[1][0].address)
  assert.equal(reports[0][0].state, reports[1][0].state)
  assert.equal(reports[0][1].state, reports[1][1].state)
  assert.deepEqual(reports[0][1].parts, reports[1][1].parts)
}

export const entry = ({ included, block, transaction, height, head, state, verifier }) =>
  ({ height: included, block, transaction, readAtHeight: height, readAtBlock: head, stateSha256: state, verifierSha256: verifier })

export const stopRecord = (reports, prints) => ({ fingerprints: prints, stops: Object.fromEntries(reports.map(([deploy, call], index) => [index ? "B" : "A", { address: deploy.address,
  deploy: { ...entry(deploy), refused: deploy.refused }, stop: entry(call), secondStop: "StaleState/ReadMismatch/104" }])) })
