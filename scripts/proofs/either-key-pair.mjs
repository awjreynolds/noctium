import assert from "node:assert/strict"

export function checkPair(reports, fields) {
  assert.equal(reports.length, 2)
  assert.equal(fields.length, 40)
  for (const pair of reports) {
    assert(Array.isArray(pair) && pair.every(row => row && typeof row === "object"))
    assert.deepEqual(pair.map(row => row.audit), ["Deploy", "Call"])
    const [deploy, call] = pair
    for (const row of pair) {
      assert.deepEqual(Object.keys(row).sort(), ["address","audit","block","head","height","index","parts","state","transaction"])
      for (const key of ["block", "head", "transaction"]) assert.match(row[key], /^[0-9a-f]{64}$/)
      assert(Number.isSafeInteger(row.height) && row.height > 0)
      assert(Number.isSafeInteger(row.index) && row.index >= 0)
      assert.match(row.address, /^[0-9a-f]{64}$/)
      assert.match(row.state, /^[0-9a-f]{64}$/)
    }
    assert.equal(deploy.address, call.address)
    assert.notEqual(deploy.state, call.state)
    assert.equal(deploy.parts, null)
    assert.deepEqual(call.parts, { guaranteed: { operations: 12, fields }, fallible: null })
  }
  assert.notEqual(reports[0][0].address, reports[1][0].address)
  assert.equal(reports[0][0].state, reports[1][0].state)
  assert.equal(reports[0][1].state, reports[1][1].state)
  assert.deepEqual(reports[0][1].parts, reports[1][1].parts)
}
