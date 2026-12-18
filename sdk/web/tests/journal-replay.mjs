// Synthetic records isolate the IndexedDB protocol from funding and proving.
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
  async function revisionLimits() {
    const record = request("1", "r0", "boundary")
    const {attemptId, journalDigest} = record.identity
    const key = "attempt/" + attemptId
    await stage(record)
    const original = await db.read(key)
    // Seed otherwise unreachable storage faults in this disposable test database.
    const seed = revision => db.access("readwrite", async store => {
      store.put({...original, revision}, key)
    })
    const load = () => db.reply({...cas, operation: "journal.load.v1"}, new TextEncoder().encode(attemptId))
    const persist = (revision, bytes) => db.reply({...cas, operation: "journal.persist.v1",
      immutableDigest: journalDigest, expectedRevision: String(revision)}, bytes)
    const changed = new Uint8Array([...original.bytes, 32])
    const max = 2n ** 64n - 1n
    let refusals = 0
    for (const revision of [0n, max + 1n, -1n, 1]) {
      await seed(revision)
      for (const action of [load, () => persist(revision, original.bytes),
        () => persist(revision, changed), () => apply(record)]) {
        await rejected(action, "Invalid stored journal revision")
        refusals++
      }
      const after = await db.read(key)
      check(after.revision === revision && after.digest === original.digest)
      check(!await db.read("cas/" + attemptId))
    }
    await seed(max - 1n)
    for (const revision of [max - 1n, max - 1n, max])
      check((await persist(revision, changed)).revision === String(max))
    await rejected(() => persist(max, original.bytes), "Stale journal revision")
    refusals++
    check((await load()).revision === String(max))
    const after = await db.read(key)
    check(after.bytes.length === changed.length && after.bytes.every((byte, i) => byte === changed[i]))
    return refusals
  }
  try {
    // Lose the first write acknowledgement, then reload the store without a revision token.
    for (const [tag, phase] of [["d", "Prepared"], ["e", "Persisted"], ["f", "Cancelled"]]) {
      const record = {...request(tag, "r0", "initial"), phase}
      const key = "attempt/" + record.identity.attemptId
      const persist = (expectedRevision, bytes = encode(record)) => db.reply({
        ...cas, operation: "journal.persist.v1", immutableDigest: record.identity.journalDigest, expectedRevision
      }, bytes)
      await persist(null)
      db.close()
      db = await Journal.open(id)
      const first = await db.read(key)
      const retry = await persist(null)
      check(retry.kind === "persisted" && retry.revision === "1" && retry.recordSha256 === first.digest)
      const changed = new Uint8Array([...encode(record), 32])
      await rejected(() => persist(null, changed), "Stale journal revision")
      await rejected(() => persist("0"), "Stale journal revision")
      const after = await db.read(key)
      check(after.revision === 1n && after.digest === first.digest && after.bytes.length === first.bytes.length
        && after.bytes.every((byte, i) => byte === first.bytes[i]))
      if (phase === "Prepared") {
        const next = encode({...record, phase: "Persisted"})
        check((await persist("1", next)).revision === "2")
        check((await persist("1", next)).revision === "2")
        await rejected(() => persist(null, next), "Stale journal revision")
        check((await db.read(key)).revision === 2n)
      }
    }
    const revisionRefusals = await revisionLimits()
    check(!await db.read("state/fixture"))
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
    return {passed: true, firstPersistRetries: 3, revisionRefusals, retained: 2, crossedRejected: 6}
  } finally {
    db.close()
    indexedDB.deleteDatabase("noctium-localnet-" + id)
  }
}

const verdict = await replay().catch(() => ({passed: false}))
await fetch("/result", {method: "POST", body: JSON.stringify(verdict)})
