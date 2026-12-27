import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
import {test} from "node:test"
import ts from "typescript"

// The reference IndexedDB journal, on an in-memory store with one connection.
async function openJournal(t) {
  const source = readFileSync(new URL("../../web/tests/browser-localnet.ts", import.meta.url), "utf8")
    .replace('"./noctium_witness.js"', '"data:text/javascript,export const BrowserClient = null"')
  const {outputText} = ts.transpileModule(source, {
    compilerOptions: {target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ES2022}
  })
  const {Journal} = await import("data:text/javascript;base64," + Buffer.from(outputText).toString("base64"))
  const rows = new Map()
  function request(run, after = () => {}) {
    const reply = {}
    setImmediate(() => { reply.result = run(); reply.onsuccess(); setImmediate(after) })
    return reply
  }
  const database = {close() {}, transaction() {
    const copy = new Map(rows)
    let pending = 0, done = false
    const track = run => {
      ++pending
      return request(run, () => {
        if (--pending || done) return
        done = true
        for (const [key, value] of copy) rows.set(key, value)
        transaction.oncomplete()
      })
    }
    const transaction = {
      abort() { done = true; setImmediate(() => transaction.onabort()) },
      objectStore: () => ({
        get: key => track(() => copy.get(key)),
        put: (value, key) => track(() => { copy.set(key, structuredClone(value)) })
      })
    }
    return transaction
  }}
  globalThis.indexedDB = {open: () => request(() => database)}
  t.after(() => { delete globalThis.indexedDB })
  return {journal: await Journal.open("0".repeat(32)), rows}
}

test("the reference journal keeps a partial result and refuses to leave it", async t => {
  const {journal, rows} = await openJournal(t)
  const identity = {attemptId: "a".repeat(64), transactionId: "b".repeat(64), baseRevision: "r0", journalDigest: "c".repeat(64)}
  const encode = value => new TextEncoder().encode(JSON.stringify(value))
  const persist = (phase, expectedRevision, changes) => journal.reply({operation: "journal.persist.v1",
    immutableDigest: identity.journalDigest, expectedRevision}, encode({identity, phase, journal: [], ...changes}))
  for (const pending of ["Submitted", "Uncertain"]) {
    rows.clear()
    let revision = null
    for (const phase of new Set(["Prepared", "Submitted", pending, "PartiallyAccepted"]))
      ({revision} = await persist(phase, revision))
    const saved = rows.get("attempt/" + identity.attemptId)
    assert.equal(saved.phase, "PartiallyAccepted")
    // A lost acknowledgement retries the same record. Nothing else may follow.
    assert.equal((await persist("PartiallyAccepted", (BigInt(revision) - 1n).toString())).revision, revision)
    for (const phase of ["Submitted", "Uncertain", "Accepted", "Committed", "Cancelled", "Rejected"])
      await assert.rejects(persist(phase, revision), /Changed immutable journal or illegal phase/)
    assert.deepEqual(rows.get("attempt/" + identity.attemptId), saved)
  }
})

test("journal retries bind the original body and never renew permission to submit", async t => {
  const {journal, rows} = await openJournal(t)
  const identity = {attemptId: "a".repeat(64), transactionId: "b".repeat(64), baseRevision: "r0", journalDigest: "c".repeat(64)}
  const persist = (phase, expectedRevision, immutableDigest = identity.journalDigest) =>
    journal.reply({operation: "journal.persist.v1", immutableDigest, expectedRevision},
      new TextEncoder().encode(JSON.stringify({identity, phase, journal: []})))
  await assert.rejects(persist("Prepared", null, "c"), /Missing journal version binding/)
  await assert.rejects(persist("Prepared", "0"), /Unexpected first durable phase/)
  assert.equal((await persist("Prepared", null)).revision, "1")
  assert.equal((await persist("Prepared", null)).revision, "1")
  await assert.rejects(persist("Submitted", "1", "d".repeat(64)), /Changed immutable journal/)
  assert.equal((await persist("Submitted", "1")).revision, "2")
  await assert.rejects(persist("Submitted", "1"), /Stale journal revision/)
  const saved = rows.get("attempt/" + identity.attemptId)
  for (const revision of [0n, 1n << 64n]) {
    saved.revision = revision
    await assert.rejects(persist("Accepted", String(revision)), /Invalid stored journal revision/)
  }
  saved.revision = (1n << 64n) - 1n
  await assert.rejects(persist("Accepted", String(saved.revision)), /Stale journal revision/)
})
