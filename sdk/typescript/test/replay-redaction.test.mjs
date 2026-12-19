import assert from "node:assert/strict"
import {spawnSync} from "node:child_process"
import {copyFileSync, mkdirSync, mkdtempSync, rmSync, writeFileSync} from "node:fs"
import {join} from "node:path"
import {test} from "node:test"
import {fileURLToPath} from "node:url"

// Exercise the actual worker failure reporters without a ledger, wallet or proof.
const sentinel = "private-replay-sentinel"
function scratch(t) {
  const root = fileURLToPath(new URL("../../../build/experiments/", import.meta.url))
  mkdirSync(root, {recursive: true})
  const dir = mkdtempSync(join(root, "replay-redaction."))
  t.after(() => rmSync(dir, {recursive: true, force: true}))
  copyFileSync(new URL("./proof/k7.mjs", import.meta.url), join(dir, "k7.mjs"))
  return dir
}

function run(dir, args, env = {}) {
  const result = spawnSync(process.execPath, args, {
    cwd: dir, encoding: "utf8", timeout: 15000, env: {...process.env, ...env}
  })
  assert.ifError(result.error)
  assert.ok(!(result.stdout + result.stderr).includes(sentinel), "private diagnostic escaped")
  return result
}

test("Node replay only reports fixed stage codes for private assertions and uncaught worker failures", t => {
  const dir = scratch(t)
  copyFileSync(new URL("../../node/tests/localnet-replay.mjs", import.meta.url), join(dir, "native.mjs"))
  const sdk = join(dir, "node_modules/@noctium/sdk/node")
  mkdirSync(sdk, {recursive: true})
  writeFileSync(join(sdk, "transaction.mjs"), `
    import {isMainThread} from "node:worker_threads"
    export function driveNativeWitness() { throw Error("unexpected witness") }
    export function nativeAttempt() { throw Error("unexpected transaction") }
    if (!isMainThread && process.env.FAIL_LOAD) {
      console.error(process.env.FAIL_LOAD)
      throw Error(process.env.FAIL_LOAD)
    }
  `)
  for (const failLoad of ["", sentinel]) {
    const result = run(dir, ["native.mjs"], {
      NOCTIUM_REPLAY_WORK: dir, NOCTIUM_REPLAY_FIXTURE: dir, NOCTIUM_REPLAY_PARAMETERS: dir,
      // The endpoint assertion includes the unexpected username in its error.
      NOCTIUM_REPLAY_ENDPOINT: `http://${sentinel}@127.0.0.1:39944/`, FAIL_LOAD: failLoad
    })
    assert.equal(result.status, 1)
    assert.equal(result.stdout, "")
    assert.equal(result.stderr, failLoad ? "node_worker_failed\n" : "node_setup_failed\n")
  }
})

test("browser recovery never posts a journal failure's code, message or stack", t => {
  const dir = scratch(t)
  copyFileSync(new URL("../../web/tests/transaction-replay.mjs", import.meta.url), join(dir, "worker.mjs"))
  writeFileSync(join(dir, "package.json"), '{"type":"module"}')
  writeFileSync(join(dir, "noctium_witness.js"), "export default function init() {}\nexport const AuthenticatedWitness = null, BrowserClient = null, BrowserContractTarget = null")
  writeFileSync(join(dir, "transaction.mjs"), "export const browserAttempt = null, proveTransaction = null, proveRetainedTransaction = null")
  writeFileSync(join(dir, "TypedWitness.ScalarWitness.claim.js"), "export const binding = null")
  writeFileSync(join(dir, "recover.js"), "export const recoverClaim = null")
  writeFileSync(join(dir, "app.js"), "export const runFresh = null")
  writeFileSync(join(dir, "browser-localnet.js"), `
    export const providerReply = null
    export const Journal = {open() { return {
      close() {},
      async read() { throw Object.assign(Error(process.env.SECRET), {code: process.env.SECRET}) }
    }}}
  `)
  const result = run(dir, ["--input-type=module", "--eval", `
    globalThis.location = {search: "?resume=1"}
    globalThis.fetch = async () => ({ok: true, json: () => ({dropAck: false}), arrayBuffer: () => new ArrayBuffer(0)})
    globalThis.postMessage = data => console.log(JSON.stringify(data))
    await import("./worker.mjs")
  `], {SECRET: sentinel})
  assert.equal(result.status, 0)
  assert.equal(result.stderr, "")
  assert.deepEqual(JSON.parse(result.stdout), {passed: false, error: "browser_recovery_failed"})
})
