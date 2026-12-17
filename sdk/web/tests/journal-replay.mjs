// Synthetic accepted records isolate the IndexedDB protocol from funding and proving.
import { Journal } from "./browser-localnet.js"

const encode = value => new TextEncoder().encode(JSON.stringify(value))
const cas = {operation: "private_state.compare_exchange.v1", hasPrivateArguments: true, requestId: "1"}
const check = ok => { if (!ok) throw Error("journal assertion") }
async function rejected(run, reason) {
  try { await run() }
  catch (error) { check(error.message === reason); return }
  throw Error("unexpected acceptance")
}

async function replay() {
  const id = crypto.randomUUID().replaceAll("-", "")
  let db = await Journal.open(id)
  function request(tag, baseRevision, value) {
    const identity = {attemptId: tag.repeat(64), transactionId: "e".repeat(64),
      baseRevision, journalDigest: tag.repeat(64)}
    return {identity, phase: "Accepted", journal: Array.from(encode({
      namespace: "fixture", writes: {key: {value}}
    }))}
  }
  async function stage(record) {
    let expectedRevision = null
    for (const phase of ["Prepared", "Persisted", "Submitted", "Accepted"]) {
      const reply = await db.reply({...cas, operation: "journal.persist.v1",
        immutableDigest: record.identity.journalDigest, expectedRevision}, encode({...record, phase}))
      expectedRevision = reply.revision
    }
  }
  const apply = record => db.reply(cas, encode(record))
  try {
    const first = request("a", "r0", "first")
    const stale = request("b", "r0", "stale")
    const next = request("c", "r1", "later")
    await rejected(() => apply(first), "CAS before durable acceptance")
    await stage(first)
    await stage(stale)
    const accepted = await apply(first)
    check(accepted.committed && accepted.revision === "r1")
    const conflict = await apply(stale)
    check(conflict.committed === false && conflict.revision === "r1")
    await stage(next)
    const final = await apply(next)
    check(final.committed && final.revision === "r2")
    db.close()
    db = await Journal.open(id)
    for (const [record, saved] of [[first, accepted], [stale, conflict]]) {
      for (const [key, value] of [["transactionId", "f".repeat(64)],
          ["journalDigest", "f".repeat(64)], ["baseRevision", "r2"]]) {
        await rejected(() => apply({...record, identity: {...record.identity, [key]: value}}),
          "Crossed private-state receipt")
      }
      const retry = await apply(record)
      check(retry.committed === saved.committed && retry.revision === "r1")
    }
    const state = await db.read("state/fixture")
    check(db.casCounts.cached === 2 && db.casCounts.created === 0)
    check(state.revision === 2n && state.values.key.value === "later")
    return {passed: true, retained: 2, crossedRejected: 6}
  } finally {
    db.close()
    indexedDB.deleteDatabase("noctium-localnet-" + id)
  }
}

const verdict = await replay().catch(() => ({passed: false}))
await fetch("/result", {method: "POST", body: JSON.stringify(verdict)})
