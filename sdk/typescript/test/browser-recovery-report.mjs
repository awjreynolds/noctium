import {createHash} from "node:crypto"
import {readFileSync} from "node:fs"
import ts from "typescript"

const PAGE = new URL("../../web/tests/browser-localnet.ts", import.meta.url)
const encode = value => new TextEncoder().encode(JSON.stringify(value))
const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
const sha256 = bytes => createHash("sha256").update(bytes).digest("hex")

function memoryDatabase(rows) {
  const later = (request, run) => setImmediate(() => { request.result = run(); request.onsuccess() })
  const request = run => { const value = {}; later(value, run); return value }
  const store = {
    get: key => request(() => rows.get(key)),
    put: (value, key) => request(() => { rows.set(key, structuredClone(value)) }),
    add: (value, key) => request(() => {
      if (rows.has(key)) throw Error("duplicate row " + key)
      rows.set(key, structuredClone(value))
    })
  }
  const transaction = () => {
    const value = {objectStore: () => store, abort() { value.onabort() }}
    let idle = 0
    const settle = () => ++idle > 20 ? value.oncomplete() : setImmediate(settle)
    setImmediate(settle)
    return value
  }
  return {open: () => request(() => ({transaction, close() {}}))}
}

function recoveringClient({attemptId, receipt, state, transaction, record}) {
  let requests = [], status, revision = "2", phase = "Submitted", current = record
  const persist = next => ({operation: "journal.persist.v1", bytes: encode(next), after(reply) {
    revision = reply.revision
    current = next
  }})
  const done = () => {
    status = {status: "step_done", busy: false, phase, transactionId: receipt.transactionId,
      ...phase === "Submitted" ? {} : {receipt},
      ...phase === "Committed" ? {privateCommitted: true, privateAcknowledged: true} : {}}
  }
  const load = {operation: "journal.load.v1", bytes: new TextEncoder().encode(attemptId), after() {}}
  requests.push(load)
  return {
    command(name) {
      if (name === "observe") requests.push({operation: "chain.observe.v1", after(reply) {
        if (Buffer.from(reply.receipt.contractState).toString("hex") !== state) return "noctium_client_Receipt"
        phase = "AwaitingCas"
        requests.push(persist({...current, phase: "Accepted"}))
      }})
      else if (phase === "AwaitingCas") requests.push({
        operation: "private_state.compare_exchange.v1", bytes: encode(current),
        after({identity, revision: next, committed}) {
          phase = "Committed"
          requests.push(persist({...current, phase, cas: {identity, revision: next, committed}}))
        }})
      else requests.push(persist(current))
      status = undefined
    },
    poll() { if (!requests.length && !status) done(); return encode(status ?? {status: "pending", busy: true}) },
    request() {
      const [request] = requests
      return request ? encode({operation: request.operation, requestId: "1", expectedRevision: revision,
        hasPrivateArguments: Boolean(request.bytes), immutableDigest: record.identity.journalDigest}) : new Uint8Array()
    },
    privateRequest: () => requests[0].bytes.slice(),
    transactionRequest: () => requests[0].bytes ? new Uint8Array() : encode(transaction),
    complete(_id, bytes) {
      const error = requests.shift().after(decode(bytes))
      if (error) status = {status: "step_error", busy: false, error}
    },
    receiptState: () => Buffer.from(state, "hex"),
    free() {}
  }
}

export async function recoveryReport({deployment, receipt, state, proof, maxDust}) {
  const attemptId = "a".repeat(64), journalDigest = "c".repeat(64), runId = "0".repeat(32)
  const transaction = {transaction: "00", expectedState: state, afterHeight: deployment.height}
  const record = {phase: "Submitted", identity: {attemptId, transactionId: receipt.transactionId,
    baseRevision: "r0", journalDigest}, journal: [...encode({
    namespace: "noctium", writes: {"cache/last": {value: "14"}}})]}
  const bytes = encode(record)
  const rows = new Map([
    ["checkpoint", {attemptId, recoveryContext: new Uint8Array(1), transactionId: receipt.transactionId,
      transactionDigest: sha256("00"), expectedState: state, deployment, proof}],
    ["attempt/" + attemptId, {body: journalDigest, digest: sha256(bytes), revision: 2n, bytes, phase: "Submitted"}]
  ])
  globalThis.indexedDB = memoryDatabase(rows)
  globalThis.fetch = async path => path === "./client.json"
    ? {ok: true, arrayBuffer: async () => encode({policy: {maxDust}}).buffer}
    : {ok: true, json: async () => ({kind: "observed", status: "finalized",
      receipt: {contractState: [...Buffer.from(state, "hex")]}})}
  globalThis.recoverStandIn = () => recoveringClient({attemptId, receipt, state, transaction, record})
  const {outputText} = ts.transpileModule(readFileSync(PAGE, "utf8").replace('"./noctium_witness.js"',
    '"data:text/javascript,export const BrowserClient = {recover: () => globalThis.recoverStandIn()}"'),
  {compilerOptions: {target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ES2022}})
  const page = await import("data:text/javascript;base64," + Buffer.from(outputText).toString("base64"))
  return {...await page.resumeLocalnet(runId), workerRestarted: true}
}

if (process.argv[1] === new URL(import.meta.url).pathname)
  process.stdout.write(JSON.stringify(await recoveryReport(JSON.parse(readFileSync(0, "utf8")))))
