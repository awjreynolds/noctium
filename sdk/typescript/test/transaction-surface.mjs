// Compare freshly emitted Lean rows with the SDK. Scripted replies include malformed
// combinations to test the caller's handling of inputs beyond ordinary Rust traces.
import assert from "node:assert/strict"
import { readFileSync } from "node:fs"
import { protocolVersions, SdkError } from "../dist/index.js"
import { transact } from "../dist/transaction.js"

const profile = "midnight-ledger-10-zkir-4.0.0-rc.2"
const attemptId = "a".repeat(64)
const transactionId = "b".repeat(64)
const contractAddress = "c".repeat(64)
const event = "Call"
const receipt = {
  transactionId, contractAddress, event, height: "41", blockHash: "d".repeat(64),
  finalizedHeight: "42", finalizedHash: "e".repeat(64), contractStateSha256: "f".repeat(64)
}

function status(phase, overrides = {}) {
  return {
    abiVersion: protocolVersions.abiVersion, profile, attemptId, transactionId, contractAddress,
    event, phase, status: "step_done", durableAcknowledged: true, ...overrides
  }
}

async function observe(group, mode, input) {
  const commands = [], progress = [], checkpoints = []
  const controller = new AbortController()
  const recovered = group === "restore" || mode === "recovered"
  const fault = group === "pre" ? mode : input
  let cancellations = 0
  async function callback(boundary) {
    await Promise.resolve()
    if (fault === boundary + "-abort") controller.abort()
    if (fault === boundary + "-throw") throw new Error("callback failed")
  }
  const driver = {
    profile, attemptId, contractAddress, event,
    async checkpoint(id) {
      commands.push("checkpoint")
      checkpoints.push(id)
      await callback("checkpoint")
    },
    async wait() {
      commands.push("wait")
      throw new Error("unexpected poll")
    },
    async step(command) {
      commands.push(command)
      switch (command) {
        case "prepare":
          return status("Prepared", {durableAcknowledged: false})
        case "cancel":
          cancellations++
          if (input === "failed" || (input === "retry" && cancellations === 1))
            return status("Cancelled", {status: "step_error", durableAcknowledged: false})
          return status("Cancelled")
        case "submit":
          if (mode !== "submit") return status("Submitted")
          if (input === "lost") return status("Uncertain")
          return status(input === "prepared-error" ? "Prepared" : "Submitted",
            {status: "step_error", durableAcknowledged: false})
        case "restore":
          if (group === "commit") return status("Submitted")
          return status(mode, {
            durableAcknowledged: input !== "undurable",
            status: input === "error" ? "step_error" : "step_done",
            transactionId: input === "crossed" ? "0".repeat(64) : transactionId
          })
        case "observe":
          if (group === "restore") return status(mode, {status: "step_error"})
          return status("AwaitingCas", {receipt: {...receipt}})
        case "commit":
          if (input === "commit-abort") controller.abort()
          if (input === "conflict") return status("Conflicted")
          if (input === "rejected") return status("Rejected")
          return status("Committed", {
            privateCommitted: true, privateAcknowledged: true, durableAcknowledged: input !== "undurable",
            receipt: input === "changed-head"
              ? {...receipt, finalizedHeight: "43", finalizedHash: "1".repeat(64)} : {...receipt}
          })
        default:
          throw new Error("unexpected command")
      }
    }
  }

  let result = "success", visibleId, inclusion
  try {
    inclusion = await transact(driver, recovered ? transactionId : undefined, {
      signal: controller.signal,
      async onProgress(update) {
        progress.push({...update})
        await callback(update.phase.toLowerCase())
      }
    })
    visibleId = inclusion.attemptId
  } catch (error) {
    assert.ok(error instanceof SdkError, String(error))
    assert.equal(error.message, error.code)
    result = error.code
    visibleId = error.attemptId
  }
  // Check identities outside callbacks. The SDK deliberately translates host exceptions.
  for (const id of checkpoints) assert.equal(id, transactionId)
  for (const update of progress)
    assert.deepEqual(update, {kind: "transaction", attemptId, phase: update.phase})
  if (visibleId !== undefined) assert.equal(visibleId, attemptId)
  if (result === "success") {
    assert.ok(Object.isFrozen(inclusion))
    assert.deepEqual(inclusion, {
      attemptId, transactionId, contractAddress, finalizedHeight: BigInt(receipt.height),
      finalizedHash: receipt.blockHash, contractStateSha256: receipt.contractStateSha256
    })
  }
  return [result, String(visibleId !== undefined), commands.join(","), progress.map(p => p.phase).join(",") || "-"]
}

// Enumerate independently so a missing, repeated or unrecognized Lean case fails the comparison.
const schedules = [
  ["pre", ["prepared-abort", "prepared-throw", "checkpoint-abort", "checkpoint-throw"], ["ok", "retry", "failed"]],
  ["pre", ["submit"], ["prepared-error", "submitted-error", "lost"]],
  ["restore", ["Submitted", "Uncertain", "AwaitingCas", "Committed", "Conflicted", "Rejected", "Prepared", "Cancelled"],
    ["ok", "undurable", "crossed", "error"]],
  ["commit", ["fresh", "recovered"], ["ok", "accepted-abort", "accepted-throw", "commit-abort", "committed-abort",
    "committed-throw", "changed-head", "conflict", "rejected", "undurable"]]
]
assert.equal(process.argv.length, 3, "usage: node transaction-surface.mjs <lean-output.tsv>")
const expected = new Map()
for (const line of readFileSync(process.argv[2], "utf8").replace(/\n$/, "").split("\n")) {
  const columns = line.split("\t")
  assert.equal(columns.length, 7, "malformed Lean row")
  const key = columns.slice(0, 3).join("\t")
  assert.ok(!expected.has(key), "duplicate Lean case " + key)
  expected.set(key, columns.slice(3))
}
let count = 0
for (const [group, modes, inputs] of schedules) {
  for (const mode of modes) {
    for (const input of inputs) {
      const key = [group, mode, input].join("\t")
      assert.ok(expected.has(key), "missing Lean case " + key)
      assert.deepEqual(await observe(group, mode, input), expected.get(key), key)
      expected.delete(key)
      count++
    }
  }
}
assert.deepEqual([...expected.keys()], [], "unexpected Lean cases")
assert.equal(count, 67)
console.log(`SDK transaction surface matched ${count} Lean schedules`)
