import assert from "node:assert/strict"

const refusal = part => "EitherKey: " + part + " differs from the offline expectation"
export const refusals = { verifierKey: refusal("the installed verifier key"), stopped: refusal("the first state"),
  fingerprintA: refusal("the first state"), fingerprintB: refusal("the first state") }

export function auditRows(rows) {
  const kinds = rows.map(row => row.audit ?? (row.race && "Race") ?? (row.submitted && "Submitted")).filter(Boolean)
  assert.deepEqual(kinds, ["Submitted", "Deploy", "Submitted", "Call", "Race"], "a readback is missing or late")
  const audits = rows.filter(row => row.audit)
  const race = rows.find(row => row.race)
  assert.deepEqual(race, { race: "StaleState/ReadMismatch/104", address: audits[1].address, state: audits[1].state })
  return audits
}

export function checkPair(reports, fields, readback) {
  assert.equal(reports.length, 2)
  assert.equal(fields.length, 40)
  for (const pair of reports) {
    assert(Array.isArray(pair) && pair.every(row => row && typeof row === "object"))
    assert.deepEqual(pair.map(row => row.audit), ["Deploy", "Call"])
    const [deploy, call] = pair
    for (const row of pair) {
      assert.deepEqual(Object.keys(row).sort(), ["address","audit","block","head","height","included","index","parts","refused","state","transaction","verifier"])
      for (const key of ["block", "head", "transaction"]) assert.match(row[key], /^[0-9a-f]{64}$/)
      assert(Number.isSafeInteger(row.included) && row.included > 0)
      assert(Number.isSafeInteger(row.height) && row.height >= row.included)
      assert(Number.isSafeInteger(row.index) && row.index >= 0)
      assert.match(row.address, /^[0-9a-f]{64}$/)
      assert.match(row.state, /^[0-9a-f]{64}$/)
    }
    assert.equal(deploy.address, call.address)
    assert.equal(deploy.state, readback.state, "the first state differs from the offline expectation")
    for (const row of pair)
      assert.equal(row.verifier, readback.verifier, "the installed key differs from the offline expectation")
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

const entry = ({ included, block, transaction, height, head, state, verifier }) =>
  ({ height: included, block, transaction, readAtHeight: height, readAtBlock: head, stateSha256: state, verifierSha256: verifier })

export const stops = reports => Object.fromEntries(reports.map(([deploy, call], index) => [index ? "B" : "A", { address: deploy.address,
  deploy: { ...entry(deploy), refused: deploy.refused }, stop: entry(call), secondStop: "StaleState/ReadMismatch/104" }]))
