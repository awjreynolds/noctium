// The scripted host fulfills two pending Promises. Only recoveryTransport decides
// whether either receipt succeeds and which state, if any, a later read may use.
import assert from "node:assert/strict"
import { readFileSync } from "node:fs"
import { integer, protocolVersions, record, recoveryTransport, SdkError } from "../dist/index.js"

const target = {attemptId: "e".repeat(64), transactionId: "f".repeat(64), contractAddress: "1".repeat(64)}
const planSha256 = "5".repeat(64)
const base = {...target, finalizedHeight: 7n, finalizedHash: "a".repeat(64), contractStateSha256: "b".repeat(64)}
const changes = {
  match: {}, attempt: {attemptId: "2".repeat(64)}, transaction: {transactionId: "3".repeat(64)},
  address: {contractAddress: "4".repeat(64)}, height: {finalizedHeight: 8n},
  hash: {finalizedHash: "c".repeat(64)}, state: {contractStateSha256: "d".repeat(64)}
}
const cells = record({total: integer(256n)})

function failure(error) {
  assert.ok(error instanceof SdkError)
  assert.equal(error.message, error.code)
  assert.equal(error.attemptId, error.code === "uncertain" ? target.attemptId : undefined)
  return error.code
}

async function observe([order, pinned, oldCancelled, newCancelled, oldReply, newReply]) {
  const requests = [], reads = []
  const transport = recoveryTransport(cells, {
    ...target, planSha256,
    recover(id, options) {
      return new Promise(resolve => requests.push({id, signal: options.signal, resolve}))
    },
    readCell(request) {
      reads.push(request)
      return {abiVersion: protocolVersions.abiVersion, kind: "cell", value: "14"}
    }
  })

  function start(kind) {
    const controller = new AbortController()
    const index = requests.length
    const result = transport.recover(target.attemptId, {signal: controller.signal})
      .then(receipt => ({receipt}), error => ({error}))
    assert.equal(requests.length, index + 1)
    const {id, signal, resolve} = requests[index]
    assert.equal(id, target.transactionId)
    assert.equal(signal, controller.signal)
    assert.equal(signal.aborted, false)
    return {
      controller,
      async finish() {
        const reply = {...base, ...changes[kind]}
        resolve({...reply})
        const settled = await result
        if ("error" in settled) {
          const code = failure(settled.error)
          assert.ok(code === "uncertain" || code === "invalid_reply")
          return code
        }
        assert.ok(Object.isFrozen(settled.receipt))
        assert.deepEqual(settled.receipt, reply)
        return "ready"
      }
    }
  }

  async function readPin() {
    const before = reads.length
    let state
    try { state = await transport.read() }
    catch (error) {
      assert.equal(failure(error), "unavailable_capability")
      assert.equal(reads.length, before, "denied read reached the host")
      return "none"
    }
    assert.equal(reads.length, before + 1)
    assert.deepEqual(state, {total: "14"})
    const {stateSha256} = reads[before]
    assert.match(stateSha256, /^[0-9a-f]{64}$/)
    assert.deepEqual(reads[before], {
      abiVersion: protocolVersions.abiVersion, name: "total", keys: [], planSha256, stateSha256
    })
    return stateSha256
  }

  assert.equal(await readPin(), "none")
  if (pinned) {
    assert.equal(await start("match").finish(), "ready")
    assert.equal(await readPin(), base.contractStateSha256)
  }
  const older = start(oldReply)
  assert.equal(await readPin(), "none")
  const newer = start(newReply)
  assert.equal(await readPin(), "none")
  if (oldCancelled) older.controller.abort()
  if (newCancelled) newer.controller.abort()
  assert.equal(await readPin(), "none")

  const sequence = order === "old-first" ? [older, newer] : [newer, older]
  const observations = []
  for (const callback of sequence) observations.push(await callback.finish(), await readPin())
  assert.equal(requests.length, 2 + pinned)
  return observations
}

// Generate every schedule independently, including the old reply even if superseded.
function* schedules() {
  for (const order of ["old-first", "new-first"])
    for (const pinned of [0, 1])
      for (const oldCancelled of [0, 1])
        for (const newCancelled of [0, 1])
          for (const oldReply of Object.keys(changes))
            for (const newReply of Object.keys(changes))
              yield [order, pinned, oldCancelled, newCancelled, oldReply, newReply]
}

assert.equal(process.argv.length, 3, "usage: node recovery-callbacks.mjs LEAN_TSV")
const rows = readFileSync(process.argv[2], "utf8").replace(/\n$/, "").split("\n")
assert.equal(rows.length, 784, "incomplete Lean callback schedule")
let checked = 0
for (const schedule of schedules()) {
  const columns = rows[checked].split("\t")
  assert.equal(columns.length, 10, "malformed Lean callback row")
  assert.deepEqual(columns.slice(0, 6), schedule.map(String), "unexpected schedule at row " + (checked + 1))
  assert.deepEqual(await observe(schedule), columns.slice(6), schedule.join(" "))
  checked++
}
assert.equal(checked, 784)
console.log(`SDK recovery callbacks matched ${checked} Lean schedules`)
