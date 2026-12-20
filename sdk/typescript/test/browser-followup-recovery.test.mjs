import assert from "node:assert/strict"
import {createHash} from "node:crypto"
import {test} from "node:test"
import {mkdtemp, readFile, rm, writeFile} from "node:fs/promises"
import {tmpdir} from "node:os"
import {join} from "node:path"
import {pathToFileURL} from "node:url"

const source = new URL("../../web/tests/transaction-replay.mjs", import.meta.url)
const sdk = new URL("../dist/index.js", import.meta.url).href
const host = new URL("../dist/transaction-host.js", import.meta.url).href
const k7 = new URL("./proof/k7.mjs", import.meta.url).href
const encode = value => new TextEncoder().encode(JSON.stringify(value))
const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
const digest = letter => letter.repeat(64)
const [deployId, firstId, secondId, deployTx, firstTx, secondTx, contractAddress] = "abcdef0".split("").map(digest)
const runId = "1".repeat(32)
const workerURL = "http://localhost/witness-smoke.js?runId=" + runId
const receipt = {attemptId: secondId, transactionId: secondTx, contractAddress, finalizedHeight: 5n,
  finalizedHash: digest("2"), contractStateSha256: digest("3")}
const observed = {event: "Call", transactionId: secondTx, contractAddress, height: "5", blockHash: digest("2"),
  finalizedHeight: "6", finalizedHash: digest("4"), extrinsicHash: digest("5"), extrinsicIndex: 2,
  contractStateSha256: digest("3")}
const deployment = {...observed, event: "Deploy", transactionId: deployTx, height: "2", blockHash: digest("6")}

async function loadWorker(t, mockResume = false) {
  const dir = await mkdtemp(join(tmpdir(), "noctium-followup-"))
  t.after(() => rm(dir, {recursive: true, force: true}))
  let sourceText = await readFile(source, "utf8")
  const launch = "run().then(post => postMessage(post), () => postMessage({passed: false, error: failure}))"
  assert.ok(sourceText.includes(launch))
  if (mockResume) {
    const entry = "async function resume(descriptor, journal, dropAck) {"
    assert.ok(sourceText.includes(entry))
    sourceText = sourceText.replace(entry, "const resume = (...args) => globalThis.fixture.resume(...args)\n" +
      "async function realResume(descriptor, journal, dropAck) {")
  }
  const modules = {
    "package.json": '{"type":"module"}',
    "worker.mjs": sourceText.replace(launch, "export {checkFollowupWorker, run}"),
    "k7.mjs": `export * from ${JSON.stringify(k7)}`,
    "noctium_witness.js": `export default function init() { globalThis.fixture.effects.push("init") }
      export const AuthenticatedWitness = null, BrowserClient = null
      export const BrowserContractTarget = {restoreDeployment(...args) { return globalThis.fixture.restore(...args) }}`,
    "browser-localnet.js": `export const Journal = {open(id) { return globalThis.fixture.open(id) }}
      export function providerReply(...args) { return globalThis.fixture.provider(...args) }`,
    "transaction.mjs": `export const proveRetainedTransaction = null, proveTransaction = null, witnessInterrupted = null
      export function browserAttempt(options) { return globalThis.fixture.attempt(options) }`,
    "TypedWitness.ScalarWitness.claim.js": `import {entrypoint, integer, noResult, record} from ${JSON.stringify(sdk)}
      export const binding = {profile: "test", contract: "ScalarWitness", entrypoint: "claim"}
      export const state = record({total: integer(256n)})
      export const client = entrypoint(binding, {state, result: noResult})`,
    "app.js": `export {protocolVersions} from ${JSON.stringify(sdk)}
      export const openTransactionHost = null, runContinuation = null, runFresh = null`,
    "recover.js": `import {openRecoveryHost as open} from ${JSON.stringify(host)}
      import {binding, state} from "./TypedWitness.ScalarWitness.claim.js"
      export const recoverClaim = null
      export function openRecoveryHost(worker) { return open({binding, state}, worker) }`
  }
  await Promise.all(Object.entries(modules).map(([name, contents]) => writeFile(join(dir, name), contents)))
  return import(pathToFileURL(join(dir, "worker.mjs")))
}

function fixture(fault) {
  const effects = []
  const terminal = {phase: "Committed", identity: {attemptId: secondId, transactionId: secondTx}}
  const terminalBytes = encode(terminal)
  const terminalDigest = createHash("sha256").update(terminalBytes).digest("hex")
  const entries = new Map([
    ["checkpoint", {attemptId: firstId, transactionId: firstTx, contractAddress, event: "Call", context: Uint8Array.of(1), deployment}],
    ["deployment", {attemptId: deployId, transactionId: deployTx, contractAddress, event: "Deploy", context: Uint8Array.of(2)}],
    ["followup", {attemptId: secondId, transactionId: secondTx, contractAddress, event: "Call", context: Uint8Array.of(3)}],
    ["state/noctium", {revision: 2n, values: {"cache/last": {value: "18"}}}]
  ])
  for (const id of [deployId, firstId, secondId]) {
    entries.set("attempt/" + id, {phase: "Committed", revision: 6n, body: digest("7"), digest: terminalDigest, bytes: terminalBytes.slice()})
    entries.set("cas/" + id, {committed: true})
  }
  const journal = {
    async read(key) { return structuredClone(entries.get(key)) },
    async reply(request, bytes) {
      if (request.operation === "journal.load.v1") effects.push("load " + new TextDecoder().decode(bytes))
      else effects.push("persist " + decode(bytes).identity.attemptId)
      return {}
    },
    casCounts: {created: 0, cached: 0},
    close() { effects.push("journal closed") }
  }
  return {effects, open(id) {
    assert.equal(id, runId)
    effects.push("journal opened")
    return journal
  }, async restore(_descriptor, _manifest, _payloads, _initial, _client, checkpoint, load) {
    assert.equal(decode(checkpoint).attemptId, deployId)
    await load(deployId)
    return {
      contractAddress() { return contractAddress },
      startDeployment() { throw 3 },
      recoverClient(transactionId, _descriptor, context) {
        assert.equal(transactionId, secondTx)
        assert.deepEqual(context, Uint8Array.of(3))
        effects.push("second client opened")
        return {
          takeState() { throw 3 },
          status() { return encode({phase: "Committed", attemptId: secondId, transactionId: secondTx,
            privateRevision: "r2", privateCommitted: true, privateAcknowledged: true,
            durableAcknowledged: true, receipt: observed}) },
          receiptCell(bytes) {
            assert.equal(decode(bytes).stateSha256, receipt.contractStateSha256)
            effects.push("cell read")
            if (fault === "original record") entries.get("cas/" + firstId).revision = "r3"
            if (fault === "original bytes") entries.get("attempt/" + firstId).bytes[0] = 9
            if (fault === "original checkpoint") entries.get("checkpoint").context[0] = 9
            return encode({abiVersion: 1, kind: "cell", value: fault === "total" ? "14" : "18"})
          },
          free() { effects.push("second client closed") }
        }
      },
      free() { effects.push("target closed") }
    }
  }, attempt({journal, provider}) {
    return {async recover(id) {
      assert.equal(id, secondTx)
      const request = new TextEncoder().encode(fault === "load" ? firstId : secondId)
      await journal.reply({operation: "journal.load.v1"}, request)
      await provider(fault === "submit" ? "chain.submit.v1" : "chain.observe.v1")
      const bytes = fault === "persist" ? encode({...terminal, identity: {...terminal.identity, transactionId: firstTx}}) : terminalBytes
      await journal.reply({operation: "journal.persist.v1", expectedRevision: "6", immutableDigest: digest("7")}, bytes)
      return receipt
    }}
  }, provider(operation) { effects.push(operation) }}
}

test("a fresh browser worker recovers the second checkpoint through generated read and preserves the journal", async t => {
  const {run} = await loadWorker(t)
  t.mock.method(globalThis, "fetch", async url => ({ok: true, json: async () => ({dropAck: false}),
    arrayBuffer: async () => encode(url === "./bundle/manifest.json" ? {entries: []} : {}).buffer}))
  globalThis.location = new URL(workerURL + "&recoverFollowup=1")
  t.after(() => { delete globalThis.location; delete globalThis.fixture })
  const expected = ["init", "journal opened", "load " + deployId, "second client opened", "load " + secondId,
    "chain.observe.v1", "persist " + secondId, "cell read", "second client closed", "target closed", "journal closed"]
  globalThis.fixture = fixture()
  assert.deepEqual(await run(), {passed: true, receipt, observed})
  assert.deepEqual(globalThis.fixture.effects, expected)
  for (const [fault, error, last] of [
    ["load", /provider_failed/, "second client opened"],
    ["submit", /provider_failed/, "load " + secondId],
    ["persist", /provider_failed/, "chain.observe.v1"],
    ["total", /wrong recovered follow-up total/, "cell read"],
    ["original record", /follow-up recovery changed durable state/, "cell read"],
    ["original bytes", /changed committed journal bytes/, "cell read"],
    ["original checkpoint", /changed transaction checkpoint/, "cell read"]
  ]) await t.test(fault, async () => {
    globalThis.fixture = fixture(fault)
    await assert.rejects(run(), error)
    assert.deepEqual(globalThis.fixture.effects, [...expected.slice(0, expected.indexOf(last) + 1), ...expected.slice(-3)])
  })
})

test("the preceding worker checks inclusion and terminates the independently launched recovery worker", async t => {
  const {run, checkFollowupWorker} = await loadWorker(t, true)
  let reply = {passed: true, receipt, observed}
  let closed = 0
  const effects = []
  const followup = {attemptId: secondId, receipt: observed}
  const report = {passed: true, followupCommitted: true, followupReceipt: observed}
  globalThis.fixture = {
    effects,
    open() { return {close() { effects.push("journal closed") }} },
    resume() { effects.push("original worker finalized"); return {followup, report} }
  }
  t.mock.method(globalThis, "fetch", async () => ({ok: true, json: async () => ({dropAck: false}),
    arrayBuffer: async () => new ArrayBuffer(0)}))
  globalThis.location = new URL(workerURL + "&resume=1")
  globalThis.Worker = class {
    constructor(url, options) {
      assert.equal(url.href, workerURL + "&recoverFollowup=1")
      assert.deepEqual(options, {type: "module"})
      effects.push("second worker opened")
      queueMicrotask(() => this.onmessage({data: reply}))
    }
    terminate() { ++closed }
  }
  t.after(() => { delete globalThis.location; delete globalThis.Worker; delete globalThis.fixture })
  assert.deepEqual(await run(), report)
  assert.deepEqual(effects, ["init", "original worker finalized", "journal closed", "second worker opened"])
  reply = {...reply, observed: {...observed, extrinsicIndex: 3}}
  await assert.rejects(checkFollowupWorker(followup), /changed retry inclusion/)
  reply = {...reply, receipt: {...receipt, attemptId: firstId}, observed}
  await assert.rejects(checkFollowupWorker(followup), /crossed follow-up recovery/)
  assert.equal(closed, 3)
})
