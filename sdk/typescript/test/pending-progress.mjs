// Deliver an abort while a progress Promise is pending. The callback settles
// on a later turn, after checking the caller's decision and listener cleanup.
import assert from "node:assert/strict"
import { getEventListeners } from "node:events"
import { readFileSync } from "node:fs"
import { setImmediate } from "node:timers/promises"
import { protocolVersions, SdkError } from "../dist/index.js"
import { transact } from "../dist/transaction.js"

const profile = "midnight-ledger-10-zkir-4.0.0-rc.2"
const attemptId = "a".repeat(64), transactionId = "b".repeat(64), contractAddress = "c".repeat(64)
const event = "Call"
const receipt = {transactionId, contractAddress, event, height: "41", blockHash: "d".repeat(64),
  finalizedHeight: "42", finalizedHash: "e".repeat(64), contractStateSha256: "f".repeat(64)}

function status(phase, overrides = {}) {
  return {abiVersion: protocolVersions.abiVersion, profile, attemptId, transactionId, contractAddress,
    event, phase, status: "step_done", durableAcknowledged: true, ...overrides}
}

async function observe(phase, mode, late) {
  const controller = new AbortController()
  const commands = [], events = [], checkpoints = [], removals = []
  // A once listener also disappears automatically on dispatch. Count the
  // explicit cleanup of the specific listener present at the held callback.
  const signal = {
    get aborted() { return controller.signal.aborted },
    addEventListener(...args) { controller.signal.addEventListener(...args) },
    removeEventListener(type, listener) {
      if (type === "abort") removals.push(listener)
      controller.signal.removeEventListener(type, listener)
    }
  }
  let cancellations = 0
  const driver = {
    profile, attemptId, contractAddress, event,
    async checkpoint(id) { commands.push("checkpoint"); checkpoints.push(id) },
    async wait() { commands.push("wait"); throw Error("unexpected wait") },
    async step(command) {
      commands.push(command)
      switch (command) {
        case "prepare": return status("Prepared", {durableAcknowledged: false})
        case "cancel":
          cancellations++
          if (mode === "failed" || (mode === "retry" && cancellations === 1))
            return status("Cancelled", {status: "step_error", durableAcknowledged: false})
          return status("Cancelled")
        case "submit": return status("Submitted")
        case "restore": return status("Submitted")
        case "observe": return status("AwaitingCas", {receipt})
        case "commit": return status("Committed", {receipt, privateCommitted: true, privateAcknowledged: true})
        default: throw Error("unexpected command")
      }
    }
  }
  let enter, fulfill, reject, timer, returned = 0
  const entered = new Promise(resolve => { enter = resolve })
  const pending = new Promise((resolve, fail) => { fulfill = resolve; reject = fail })
  const deadline = new Promise((_, fail) => { timer = setTimeout(() => fail(Error("pending progress timeout")), 3000) })
  try {
    const operation = transact(driver, mode === "recovered" ? transactionId : undefined, {
      signal,
      async onProgress(update) {
        events.push({...update})
        if (update.phase !== phase) return
        enter()
        try { await pending } finally { returned++ }
      }
    }).then(() => assert.fail("interrupted call returned success"), error => error)
    await Promise.race([entered, operation, deadline])
    await setImmediate()
    const listeners = getEventListeners(controller.signal, "abort")
    assert.equal(listeners.length, 1)
    const [listener] = listeners
    assert.ok(!removals.includes(listener))
    assert.equal(events.at(-1)?.phase, phase)
    assert.equal(returned, 0)
    controller.abort()
    const error = await Promise.race([operation, deadline])
    assert.ok(error instanceof SdkError && error.message === error.code)
    assert.equal(returned, 0, "progress completed before caller decision")
    function snapshot() {
      assert.equal(getEventListeners(controller.signal, "abort").length, 0)
      for (const id of checkpoints) assert.equal(id, transactionId)
      for (const update of events)
        assert.deepEqual(update, {kind: "transaction", phase: update.phase, attemptId})
      if (error.attemptId !== undefined) assert.equal(error.attemptId, attemptId)
      return [error.code, String(error.attemptId !== undefined), commands.join(","),
        events.map(e => e.phase).join(","), String(removals.filter(fn => fn === listener).length)]
    }
    const result = snapshot()
    await setImmediate()
    if (late === "fulfill") fulfill()
    else reject(Error("late progress failure"))
    await setImmediate()
    await setImmediate()
    assert.equal(returned, 1)
    assert.deepEqual(snapshot(), result, "late settlement altered the decision or effects")
    return result
  } finally {
    clearTimeout(timer)
    fulfill()
  }
}

function* scenarios() {
  for (const late of ["fulfill", "reject"]) {
    for (const mode of ["ok", "retry", "failed"]) yield ["Prepared", mode, late]
    for (const mode of ["fresh", "recovered"])
      for (const phase of ["Accepted", "Committed"]) yield [phase, mode, late]
  }
}

assert.equal(process.argv.length, 3, "usage: node pending-progress.mjs LEAN_TSV")
const rows = readFileSync(process.argv[2], "utf8").replace(/\n$/, "").split("\n")
assert.equal(rows.length, 14)
let checked = 0
for (const schedule of scenarios()) {
  const fields = rows[checked++].split("\t")
  assert.deepEqual(fields.slice(0, 3), schedule)
  assert.deepEqual(await observe(...schedule), fields.slice(3), schedule.join(" "))
}
assert.equal(checked, rows.length)
console.log(`SDK pending progress matched ${checked} Lean schedules`)
