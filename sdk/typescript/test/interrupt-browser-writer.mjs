import { Journal } from "./browser-localnet.js"

const send = globalThis.postMessage.bind(globalThis)
const parked = new Promise(() => {})
const digestPattern = /^[0-9a-f]{64}$/
let reported = false

function fail() {
  if (reported) return
  reported = true
  send({ passed: false, error: "browser_writer_interruption_failed" })
}

function check(condition) {
  if (!condition) throw Error("invalid interruption boundary")
}

async function verifyBoundary(journal, { attemptId, transactionId, submitted }) {
  check(typeof attemptId === "string" && digestPattern.test(attemptId) &&
    typeof transactionId === "string" && digestPattern.test(transactionId))
  const marker = await journal.read("initialRetry")
  check(marker?.attemptId === attemptId && marker.transactionId === transactionId &&
    marker.submitted?.kind === "loaded" && marker.submitted.revision === "2" &&
    typeof marker.submitted.record === "string" && /^[0-9a-f]+$/.test(marker.submitted.record) &&
    marker.submitted.record === submitted?.record)

  const checkpoint = await journal.read("checkpoint")
  let stored
  try {
    check(checkpoint?.attemptId === attemptId && checkpoint.transactionId === transactionId &&
      checkpoint.event === "Call" && checkpoint.context instanceof Uint8Array && checkpoint.context.length > 0)
    stored = await journal.read("attempt/" + attemptId)
    check(stored?.phase === "Uncertain" && stored.revision === 3n &&
      stored.bytes instanceof Uint8Array && stored.bytes.length > 0)
    const hash = new Uint8Array(await crypto.subtle.digest("SHA-256", stored.bytes))
    check(Array.from(hash, byte => byte.toString(16).padStart(2, "0")).join("") === stored.digest)
    const body = JSON.parse(new TextDecoder("utf-8", { fatal: true }).decode(stored.bytes))
    check(body.phase === "Uncertain" && body.identity?.attemptId === attemptId &&
      body.identity.transactionId === transactionId && body.identity.baseRevision === "r0" && body.cas == null)
    check(await journal.read("cas/" + attemptId) === undefined &&
      await journal.read("state/noctium") === undefined)
  } finally {
    if (checkpoint?.context instanceof Uint8Array) checkpoint.context.fill(0)
    if (stored?.bytes instanceof Uint8Array) stored.bytes.fill(0)
  }
  return transactionId
}

try {
  const query = new URLSearchParams(location.search)
  const runId = query.get("runId")
  check(query.size === 3 && query.get("localnet") === "1" && query.get("report") === "1" &&
    /^[0-9a-f]{32}$/.test(runId))
  check(typeof navigator.locks?.request === "function")
  const lockName = "noctium-writer-" + runId
  const saveTransaction = Journal.prototype.saveTransaction
  check(typeof saveTransaction === "function")

  // The pristine worker's normal restart and failure reports must never escape this entry point.
  globalThis.postMessage = fail
  Journal.prototype.saveTransaction = async function (key, record) {
    if (key !== "initialRetry") return saveTransaction.call(this, key, record)
    try {
      // The journal waits for the strict IndexedDB transaction to complete.
      await saveTransaction.call(this, key, record)
      const transactionId = await verifyBoundary(this, record)
      await navigator.locks.request(lockName, { mode: "exclusive" }, lock => {
        check(lock?.name === lockName && lock.mode === "exclusive" && !reported)
        reported = true
        send({ stage: "durableUncertain", transactionId })
        return parked
      })
    } catch {
      fail()
    }
    // Keep the caller inside saveTransaction until the dedicated worker dies.
    return parked
  }
  await import("./witness-smoke.js")
} catch {
  fail()
}
