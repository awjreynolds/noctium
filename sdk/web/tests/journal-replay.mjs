// Synthetic records isolate the IndexedDB protocol from funding and proving.
import { Journal } from "./browser-localnet.js"

const encode = value => new TextEncoder().encode(JSON.stringify(value))
const cas = {operation: "private_state.compare_exchange.v1", hasPrivateArguments: true, requestId: "1"}
const check = (ok, message = "journal assertion") => { if (!ok) throw Error(message) }
async function rejected(run, reason) {
  try { await run() }
  catch (error) { check(error.message === reason); return }
  throw Error("unexpected acceptance")
}

const same = (a, b) => JSON.stringify(a) === JSON.stringify(b)
const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
const hex = bytes => Array.from(bytes, byte => byte.toString(16).padStart(2, "0")).join("")

const persist = (db, record, expectedRevision) => db.reply({
  ...cas, operation: "journal.persist.v1",
  immutableDigest: record.identity.journalDigest, expectedRevision
}, encode(record))

function commit(db, record, {identity, revision, committed}, expectedRevision) {
  return persist(db, {...record, phase: "Committed", cas: {identity, revision, committed}}, expectedRevision)
}

function runWorker(message) {
  const worker = new Worker(import.meta.url, {type: "module"})
  return new Promise((resolve, reject) => {
    worker.onmessage = ({data}) => data.failed ? reject(Error("journal worker failed")) : resolve(data)
    worker.onerror = reject
    worker.onmessageerror = reject
    worker.postMessage(message)
  }).finally(() => worker.terminate())
}

async function workerReplay({id, attemptId, record, stopAt}) {
  const db = await Journal.open(id)
  if (stopAt) {
    let revision = null
    for (const phase of ["Prepared", "Persisted", "Submitted", "Accepted"]) {
      revision = (await persist(db, {...record, phase}, revision)).revision
    }
    const receipt = await db.reply(cas, encode(record))
    check(receipt.committed && receipt.revision === "r1" && db.casCounts.created === 1)
    if (stopAt === "terminal") check((await commit(db, record, receipt, revision)).revision === "5")
    // Send a barrier after IndexedDB completes. Keep the connection open and
    // withhold the operation reply. The controller terminates this worker.
    return {cut: stopAt}
  }
  try {
    const load = () => db.reply({...cas, operation: "journal.load.v1"}, new TextEncoder().encode(attemptId))
    const before = await load()
    const bytes = Uint8Array.from(before.record.match(/../g), byte => Number.parseInt(byte, 16))
    const stored = decode(bytes)
    if (stored.phase === "Accepted") {
      const receipt = await db.reply(cas, bytes)
      await commit(db, stored, receipt, before.revision)
    } else {
      check(stored.phase === "Committed")
    }
    return {before, after: await load(), counts: db.casCounts}
  } finally {
    db.close()
  }
}

async function replay() {
  const id = crypto.randomUUID().replaceAll("-", "")
  let db = await Journal.open(id)
  function request(tag, baseRevision, value, namespace = "fixture", transaction = "e") {
    const identity = {attemptId: tag.repeat(64), transactionId: transaction.repeat(64),
      baseRevision, journalDigest: tag.repeat(64)}
    return {identity, phase: "Accepted", journal: Array.from(encode({
      namespace, writes: {key: {value}}
    }))}
  }
  async function stage(record, writer = db) {
    let expectedRevision = null
    for (const phase of ["Prepared", "Persisted", "Submitted", "Accepted"]) {
      const reply = await writer.reply({...cas, operation: "journal.persist.v1",
        immutableDigest: record.identity.journalDigest, expectedRevision}, encode({...record, phase}))
      expectedRevision = reply.revision
    }
  }
  const apply = record => db.reply(cas, encode(record))
  async function workerRestarts() {
    let workerRecoveries = 0
    for (const [tag, cut] of [["6", "cas"], ["7", "terminal"]]) {
      const record = request(tag, "r0", cut, "worker/" + cut)
      const {identity} = record
      const {attemptId} = identity
      const expectedReceipt = {identity, revision: "r1", committed: true}
      const terminal = {...record, phase: "Committed", cas: expectedReceipt}
      const before = cut === "cas" ? record : terminal
      const attemptKey = "attempt/" + attemptId
      const stateKey = "state/worker/" + cut
      const receiptKey = "cas/" + attemptId
      const checkStore = async () => {
        const state = await db.read(stateKey)
        check(state.revision === 1n && same(state.values, {key: {value: cut}}))
        check(same(await db.read(receiptKey), expectedReceipt))
      }
      check(same(await runWorker({id, record, stopAt: cut}), {cut}))
      const interrupted = await db.read(attemptKey)
      const revision = cut === "cas" ? 4n : 5n
      check(interrupted.phase === before.phase && interrupted.revision === revision &&
        hex(interrupted.bytes) === hex(encode(before)), "Unexpected phase at worker termination")
      await checkStore()
      const recovered = await runWorker({id, attemptId})
      check(same(recovered.before, {kind: "loaded", revision: String(revision), record: hex(interrupted.bytes)}))
      check(same(recovered.after, {kind: "loaded", revision: "5", record: hex(encode(terminal))}),
        "Recovery did not retain the committed attempt")
      check(same(recovered.counts, {created: 0, cached: cut === "cas" ? 1 : 0}),
        "Unexpected CAS work during recovery")
      const stored = await db.read(attemptKey)
      check(stored.phase === "Committed" && stored.revision === 5n && hex(stored.bytes) === recovered.after.record)
      if (cut === "terminal") check(stored.digest === interrupted.digest)
      await checkStore()
      workerRecoveries++
    }
    return workerRecoveries
  }
  async function competingAttempts() {
    const records = [request("2", "r0", "left", "race", "4"), request("3", "r0", "right", "race", "5")]
    const receiptKey = i => "cas/" + records[i].identity.attemptId
    const attemptKey = i => "attempt/" + records[i].identity.attemptId
    db.close()
    db = await Journal.open(id)
    let peer = await Journal.open(id)
    try {
      await Promise.all([stage(records[0]), stage(records[1], peer)])
      check(!await db.read("state/race") && !await db.read(receiptKey(0)) && !await peer.read(receiptKey(1)))
      // Both strict read-write transactions start from Accepted. Drop both replies
      // before either client gets to persist a terminal attempt.
      await Promise.all([db.reply({...cas, requestId: "2"}, encode(records[0])),
        peer.reply({...cas, requestId: "3"}, encode(records[1]))])
      check([db, peer].every(writer => writer.casCounts.created === 1 && writer.casCounts.cached === 0))
      const saved = await Promise.all([db.read(receiptKey(0)), peer.read(receiptKey(1))])
      const winner = saved.findIndex(receipt => receipt.committed === true)
      check(winner !== -1)
      for (const i of [0, 1])
        check(same(saved[i], {identity: records[i].identity, revision: "r1", committed: i === winner}))
      db.close()
      peer.close()
      db = await Journal.open(id)
      peer = await Journal.open(id)
      const writers = [db, peer]
      const checkStore = async () => {
        for (const i of [0, 1]) {
          const state = await writers[i].read("state/race")
          check(state.revision === 1n && same(state.values, {key: {value: winner === 0 ? "left" : "right"}}))
          check(same(await writers[i].read(receiptKey(i)), saved[i]))
        }
      }
      await checkStore()
      const crossedIds = i => {
        const other = records[1 - i].identity
        return [{transactionId: other.transactionId}, {journalDigest: other.journalDigest},
          {baseRevision: "r1"}].map(change => ({...records[i].identity, ...change}))
      }
      let competingRetries = 0
      let competingRefusals = 0
      let terminalRefusals = 0
      for (const i of [0, 1, 1, 0]) {
        const stored = await writers[i].read(attemptKey(i))
        const bytes = encode(records[i])
        check(stored.phase === "Accepted" && stored.revision === 4n &&
          stored.bytes.length === bytes.length && stored.bytes.every((byte, j) => byte === bytes[j]))
        if (competingRetries >= 2) {
          for (const [offset, identity] of crossedIds(i).entries()) {
            const requestId = String(10 + 3 * i + offset)
            await rejected(() => writers[i].reply({...cas, requestId}, encode({...records[i], identity})),
              "Crossed private-state receipt")
            const current = await writers[1 - i].read(attemptKey(i))
            check(current.revision === stored.revision && current.phase === "Accepted" &&
              current.bytes.length === bytes.length && current.bytes.every((byte, j) => byte === bytes[j]))
            await checkStore()
            competingRefusals++
          }
        }
        const reply = await writers[i].reply({...cas, requestId: String(4 + competingRetries)}, stored.bytes)
        check(same(reply, {kind: "cas", ...saved[i]}))
        await checkStore()
        competingRetries++
      }
      check(writers.every(writer => writer.casCounts.created === 0 && writer.casCounts.cached === 2))
      for (const i of [0, 1]) {
        const phase = i === winner ? "Committed" : "Conflicted"
        const opposite = i === winner ? "Conflicted" : "Committed"
        const {identity} = records[i]
        const persist = changes => writers[i].reply({...cas, operation: "journal.persist.v1",
          expectedRevision: "4", immutableDigest: identity.journalDigest},
          encode({...records[i], phase, cas: saved[i], ...changes}))
        // Keep the original request token and vary one field in the private record.
        for (const changed of [{cas: saved[1 - i]}, {phase: opposite}, {cas: {...saved[i], revision: "r2"}},
          ...crossedIds(i).map(identity => ({identity}))]) {
          await rejected(() => persist(changed), "Unknown private-state receipt")
          const pending = await writers[1 - i].read(attemptKey(i))
          check(pending.phase === "Accepted" && pending.revision === 4n)
          await checkStore()
          terminalRefusals++
        }
        check((await persist({})).revision === "5")
        const terminal = await writers[1 - i].read(attemptKey(i))
        check(terminal.phase === phase && terminal.revision === 5n &&
          same(JSON.parse(new TextDecoder().decode(terminal.bytes)).cas, saved[i]))
      }
      await checkStore()
      return {competingRetries, competingRefusals, terminalRefusals}
    } finally { peer.close() }
  }
  async function simultaneousSubmit() {
    const peer = await Journal.open(id)
    try {
      const record = request("5", "r0", "same", "submit")
      const key = "attempt/" + record.identity.attemptId
      const persist = (writer, phase, expectedRevision) => writer.reply({
        ...cas, operation: "journal.persist.v1", immutableDigest: record.identity.journalDigest, expectedRevision
      }, encode({...record, phase}))
      // Both writers receive the initial acknowledgement, as after a lost response.
      for (const writer of [db, peer]) check((await persist(writer, "Persisted", null)).revision === "1")
      const attempts = await Promise.allSettled([db, peer].map(writer => persist(writer, "Submitted", "1")))
      const success = attempts.filter(result => result.status === "fulfilled")
      const failure = attempts.filter(result => result.status === "rejected")
      check(success.length === 1 && success[0].value.revision === "2")
      check(failure.length === 1 && failure[0].reason.message === "Stale journal revision")
      // A current-token acknowledgement after submission must still be idempotent.
      check((await persist(peer, "Submitted", "2")).revision === "2")
      const stored = await db.read(key)
      check(stored.phase === "Submitted" && stored.revision === 2n && stored.digest === success[0].value.recordSha256)
      return success.length
    } finally { peer.close() }
  }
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
    let firstPersistRetries = 0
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
      firstPersistRetries++
    }
    const submittedWriters = await simultaneousSubmit()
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
    let retained = 0
    let crossedRejected = 0
    for (const [record, saved] of [[first, accepted], [stale, conflict]]) {
      for (const [key, value] of [["transactionId", "f".repeat(64)],
          ["journalDigest", "f".repeat(64)], ["baseRevision", "r2"]]) {
        await rejected(() => apply({...record, identity: {...record.identity, [key]: value}}),
          "Crossed private-state receipt")
        crossedRejected++
      }
      const retry = await apply(record)
      check(retry.committed === saved.committed && retry.revision === "r1")
      retained++
    }
    const state = await db.read("state/fixture")
    check(db.casCounts.cached === 2 && db.casCounts.created === 0)
    check(state.revision === 2n && state.values.key.value === "later")
    const competition = await competingAttempts()
    const workerRecoveries = await workerRestarts()
    return {passed: true, submittedWriters, firstPersistRetries, revisionRefusals, retained, crossedRejected,
      workerRecoveries, ...competition}
  } finally {
    db.close()
    indexedDB.deleteDatabase("noctium-localnet-" + id)
  }
}

if (typeof WorkerGlobalScope !== "undefined" && globalThis instanceof WorkerGlobalScope) {
  globalThis.onmessage = async ({data}) => {
    const result = await workerReplay(data).catch(() => ({failed: true}))
    globalThis.postMessage(result)
  }
} else {
  const verdict = await replay().catch(() => ({passed: false}))
  await fetch("/result", {method: "POST", body: JSON.stringify(verdict)})
}
