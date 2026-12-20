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
  writeFileSync(join(dir, "transaction.mjs"), "export const browserAttempt = null, proveTransaction = null, proveRetainedTransaction = null, witnessInterrupted = Symbol()")
  writeFileSync(join(dir, "TypedWitness.ScalarWitness.claim.js"), "export const binding = null")
  writeFileSync(join(dir, "recover.js"), "export const openRecoveryHost = null, recoverClaim = null")
  writeFileSync(join(dir, "app.js"), "export const openTransactionHost = null, protocolVersions = null, runContinuation = null, runFresh = null")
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

for (const postCommit of [false, true]) {
  const name = postCommit ? "browser postcommit failure retains the uncertain attempt" :
    "browser fresh failure closes the factory-owned target"
  test(name, t => checkFreshFailure(t, postCommit))
}

function checkFreshFailure(t, postCommit) {
  const dir = scratch(t)
  copyFileSync(new URL("../../web/tests/transaction-replay.mjs", import.meta.url), join(dir, "worker.mjs"))
  writeFileSync(join(dir, "package.json"), '{"type":"module"}')
  writeFileSync(join(dir, "noctium_witness.js"), `
    export default function init() {}
    export const AuthenticatedWitness = null, BrowserClient = null
    export class BrowserContractTarget {
      contractAddress() { return "c".repeat(64) }
      startDeployment() { return {
        status() {
          globalThis.effects.push("status read")
          throw Error(process.env.SECRET)
        },
        free() { globalThis.effects.push("deployment closed") }
      } }
      free() { globalThis.effects.push("target closed") }
    }
  `)
  writeFileSync(join(dir, "transaction.mjs"), `
    export const proveTransaction = null, proveRetainedTransaction = null, witnessInterrupted = Symbol()
    export function browserAttempt({attemptId, contractAddress}) {
      return {async submit() {
        globalThis.deployedAttempt = attemptId
        globalThis.effects.push("deployment submitted")
        return {attemptId, contractAddress}
      }}
    }
  `)
  writeFileSync(join(dir, "TypedWitness.ScalarWitness.claim.js"), 'export const binding = {profile: "test", contract: "ScalarWitness", entrypoint: "claim"}')
  writeFileSync(join(dir, "recover.js"), "export const openRecoveryHost = null, recoverClaim = null")
  writeFileSync(join(dir, "browser-localnet.js"), `
    export const providerReply = null
    export const Journal = {open() { return {close() { globalThis.effects.push("journal closed") }} }}
  `)
  writeFileSync(join(dir, "app.js"), `
    import assert from "node:assert/strict"
    import {binding as generatedBinding} from "./TypedWitness.ScalarWitness.claim.js"
    import {openTransactionHost as factory} from ${JSON.stringify(new URL("../dist/transaction-host.js", import.meta.url).href)}
    export const protocolVersions = {sdkVersion: 1, abiVersion: 1, witnessProtocolVersion: 2}
    let host
    export function openTransactionHost(worker) {
      const {binding, contractAddress, sdkVersion, abiVersion, witnessProtocolVersion} = worker.metadata
      if (contractAddress !== "c".repeat(64) || binding.profile !== "test" ||
          sdkVersion !== 1 || abiVersion !== 1 || witnessProtocolVersion !== 2 ||
          typeof worker.openDeployment !== "function" || typeof worker.openCall !== "function")
        throw Error("wrong factory metadata")
      globalThis.effects.push("host opened")
      const opened = factory(generatedBinding, worker)
      return host = {...opened, async close() {
        globalThis.effects.push("host closed")
        await opened.close()
      }}
    }
    export const runContinuation = null
    export async function runFresh(open) {
      if (await open() !== host) throw Error("wrong factory handle")
      globalThis.effects.push("factory handle used")
      if (process.env.POST_COMMIT === "1") {
        await assert.rejects(host.transport.deploy({}), error => error.code === "uncertain" &&
          error.attemptId === globalThis.deployedAttempt && error.message === "uncertain" &&
          error.cause === undefined && !error.stack.includes(process.env.SECRET))
        globalThis.effects.push("uncertain attempt preserved")
      }
      throw Error(process.env.SECRET)
    }
  `)
  const result = run(dir, ["--input-type=module", "--eval", `
    globalThis.effects = []
    globalThis.location = {search: "?runId=fresh"}
    globalThis.fetch = async () => ({ok: true, json: () => ({dropAck: true}),
      arrayBuffer: () => new TextEncoder().encode('{"entries":[]}').buffer})
    globalThis.postMessage = post => console.log(JSON.stringify({post, effects}))
    await import("./worker.mjs")
  `], {SECRET: sentinel, POST_COMMIT: postCommit ? "1" : "0"})
  assert.equal(result.status, 0)
  assert.equal(result.stderr, "")
  assert.deepEqual(JSON.parse(result.stdout), {
    post: {passed: false, error: "browser_deployment_failed"},
    effects: ["host opened", "factory handle used",
      ...(postCommit ? ["deployment submitted", "status read", "deployment closed", "uncertain attempt preserved"] : []),
      "host closed", "target closed", "journal closed"]
  })
}
