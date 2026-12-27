import assert from "node:assert/strict"
import {spawnSync} from "node:child_process"
import {createHash} from "node:crypto"
import {copyFileSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync} from "node:fs"
import {join} from "node:path"
import {test} from "node:test"
import {fileURLToPath} from "node:url"

// Exercise the actual worker failure reporters without a ledger, wallet or proof.
const sentinel = "private-replay-sentinel"
const sha256 = bytes => createHash("sha256").update(bytes).digest("hex")
function scratch(t) {
  const root = fileURLToPath(new URL("../../../build/experiments/", import.meta.url))
  mkdirSync(root, {recursive: true})
  const dir = mkdtempSync(join(root, "replay-redaction."))
  t.after(() => rmSync(dir, {recursive: true, force: true}))
  copyFileSync(new URL("./proof/scalar-fixture.mjs", import.meta.url), join(dir, "scalar-fixture.mjs"))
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

function nodeReplay(t, source = text => text) {
  const dir = scratch(t)
  const worker = readFileSync(new URL("../../node/tests/localnet-replay.mjs", import.meta.url), "utf8")
  writeFileSync(join(dir, "native.mjs"), source(worker))
  copyFileSync(new URL("../../node/tests/replay-worker.mjs", import.meta.url), join(dir, "replay-worker.mjs"))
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
  return dir
}

test("Node replay reports the stage and place of private assertions and uncaught worker failures", t => {
  const dir = nodeReplay(t)
  for (const failLoad of ["", sentinel]) {
    const result = run(dir, ["native.mjs"], {
      NOCTIUM_REPLAY_WORK: dir, NOCTIUM_REPLAY_FIXTURE: dir, NOCTIUM_REPLAY_PARAMETERS: dir,
      // The endpoint assertion includes the unexpected username in its error.
      NOCTIUM_REPLAY_ENDPOINT: `http://${sentinel}@127.0.0.1:39944/`, FAIL_LOAD: failLoad
    })
    assert.equal(result.status, 1)
    assert.equal(result.stdout, "")
    assert.match(result.stderr, failLoad ? /^node_worker_failed\ncause: Error at transaction\.mjs:7:13\n$/ :
      /^node_setup_failed\ncause: AssertionError ERR_ASSERTION at native\.mjs:\d+:\d+(, native\.mjs:\d+:\d+)+\n$/)
  }
})

const pairSettings = {config: "pair-config.mjs", app: "NOCTIUM_PAIR_APP", bundle: "NOCTIUM_PAIR_BUNDLE",
  pin: "NOCTIUM_PAIR_MANIFEST_SHA256", binding: "pairBinding"}
const drivers = {
  "pair-witness-replay.mjs": pairSettings,
  "pair-result-replay.mjs": pairSettings,
  "pair-result-recovery.mjs": pairSettings,
  "private-counter-replay.mjs": {config: "counter-config.mjs", app: "NOCTIUM_COUNTER_APP",
    bundle: "NOCTIUM_COUNTER_BUNDLE", pin: "NOCTIUM_COUNTER_MANIFEST_SHA256", binding: "counterBinding"},
}

for (const [driver, {config, app, bundle, pin, binding}] of Object.entries(drivers)) {
  test(`${driver} reports its stage, cause and place and removes its files`, t => {
    const dir = nodeReplay(t)
    copyFileSync(new URL(`../../node/tests/${driver}`, import.meta.url), join(dir, driver))
    const plan = Buffer.from("plan")
    const settings = readFileSync(new URL(`./proof/${config}`, import.meta.url), "utf8")
    const pinned = settings.replace(/PlanSha256 = ["'][0-9a-f]{64}["']/, `PlanSha256 = "${sha256(plan)}"`)
    writeFileSync(join(dir, config), pinned)
    writeFileSync(join(dir, "node_modules/@noctium/sdk/package.json"),
      '{"type":"module","exports":"./index.mjs"}')
    writeFileSync(join(dir, "node_modules/@noctium/sdk/index.mjs"), "export const protocolVersions = {}")
    writeFileSync(join(dir, "node_modules/@noctium/sdk/node/index.mjs"), "export const openNoctium = null")
    writeFileSync(join(dir, "app.mjs"), `export const ${binding} = {}`)
    mkdirSync(join(dir, "bundle/plan"), {recursive: true})
    mkdirSync(join(dir, "work"))
    writeFileSync(join(dir, "bundle/plan/entrypoint.impact.json"), plan)
    writeFileSync(join(dir, "bundle/manifest.json"), "changed manifest")
    const env = {NOCTIUM_REPLAY_WORK: join(dir, "work"), NOCTIUM_REPLAY_PARAMETERS: dir, FAIL_LOAD: "",
      [app]: join(dir, "app.mjs"), [bundle]: join(dir, "bundle"), [pin]: "d".repeat(64)}
    const loopback = "http://127.0.0.1:39944/"
    const place = ` at ${driver.replaceAll(".", "\\.")}:\\d+:\\d+(, [\\w-]+\\.mjs:\\d+:\\d+)*\\n$`
    for (const [change, expected] of [
      [{NOCTIUM_REPLAY_ENDPOINT: `http://${sentinel}@127.0.0.1:39944/`},
        "^node_setup_failed\\ncause: AssertionError ERR_ASSERTION" + place],
      [{NOCTIUM_REPLAY_ENDPOINT: loopback}, "^node_setup_failed\\ncause: PublicMismatch manifest_sha256 " +
        `expected ${"d".repeat(64)} got ${sha256("changed manifest")}` + place],
      [{NOCTIUM_REPLAY_ENDPOINT: loopback, NOCTIUM_REPLAY_WORK: "work"},
        "^node_setup_failed\\ncause: Error at replay-worker\\.mjs:"],
      [{FAIL_LOAD: sentinel}, "^node_worker_failed\\ncause: Error at transaction\\.mjs:7:13\\n$"],
    ]) {
      const result = run(dir, [driver], {...env, ...change})
      assert.equal(result.status, 1)
      assert.equal(result.stdout, "")
      assert.match(result.stderr, new RegExp(expected))
      assert.deepEqual(readdirSync(join(dir, "work")), [])
    }
  })
}

test("a finished replay prints its result alone, after its files are gone", t => {
  const dir = nodeReplay(t)
  mkdirSync(join(dir, "work"))
  writeFileSync(join(dir, "good.mjs"), `
    import {writeFileSync} from "node:fs"
    import {runWorker} from "./replay-worker.mjs"
    await runWorker(import.meta.url, "good", async scratch => {
      writeFileSync(scratch + "/private", process.env.SECRET)
      console.log(process.env.SECRET)
      console.error(process.env.SECRET)
      return {scratch}
    }, () => "setup")
  `)
  const result = run(dir, ["good.mjs"], {SECRET: sentinel, NOCTIUM_REPLAY_WORK: join(dir, "work")})
  assert.equal(result.status, 0)
  assert.equal(result.stderr, "")
  assert.match(JSON.parse(result.stdout).scratch, /\/work\/good\.\w{6}$/)
  assert.deepEqual(readdirSync(join(dir, "work")), [])
})

test("a failed recovery process shows its cause to the run that started it", t => {
  const dir = nodeReplay(t, text => text.replace("async function runQualification() {",
    "async function runQualification() {\n  await recoveryProcess(process.cwd(), '--recover');"))
  writeFileSync(join(dir, "node_modules/@noctium/sdk/node/index.mjs"), `
    export function openNoctium() {
      process.stderr.write(process.env.SECRET)
      if (process.env.NATIVE) throw Object.assign(Error(process.env.SECRET), {code: process.env.NATIVE})
      return {}
    }
  `)
  const env = {NOCTIUM_REPLAY_ADDON: join(dir, "addon"), NOCTIUM_REPLAY_RUNTIME: join(dir, "runtime"), SECRET: sentinel}
  for (const [native, cause] of [
    ["noctium_client_Persistence", "Error noctium_client_Persistence at index\\.mjs:4:\\d+, native\\.mjs:"],
    [sentinel, "Error at index\\.mjs:4:\\d+, native\\.mjs:"],
    ["", "Error ENOENT at native\\.mjs:"],
  ]) {
    const result = run(dir, ["native.mjs"], {...env, NATIVE: native})
    assert.equal(result.status, 1)
    assert.equal(result.stdout, "")
    assert.match(result.stderr, new RegExp(`^node_recovery_failed\\ncause: ${cause}`))
  }
})

test("a cause names public values and never a message, a private code or a forged place", t => {
  const dir = nodeReplay(t, text => text + `
    if (isMainThread) {
      const secret = process.env.SECRET
      const forged = Error(secret + "\\n    at " + "/tmp/" + secret + ".mjs:1:1")
      const cases = [forged, Object.assign(Error("x"), {code: secret, name: secret}), secret,
        Object.assign(Error("uncertain"), {name: "SdkError", code: "uncertain"}),
        Object.assign(Error(secret), {name: "SdkError", code: "hidden"})]
      try { requirePublic("finalized_state_bytes", 1486, 1482) } catch (error) { cases.push(error) }
      requirePublic("finalized_state_bytes", 1486, 1486)
      process.stdout.write(JSON.stringify(cases.map(describeCause)))
    }
  `)
  const result = run(dir, ["native.mjs"], {SECRET: sentinel})
  const place = / at native\.mjs:\d+:\d+(, native\.mjs:\d+:\d+)*$/
  const causes = JSON.parse(result.stdout)
  assert.deepEqual(causes.map(cause => cause.replace(place, "")), ["cause: Error", "cause: Error",
    "cause: NotAnError", "cause: SdkError uncertain", "cause: SdkError",
    "cause: PublicMismatch finalized_state_bytes expected 1482 got 1486"])
  assert.match(causes.at(-1), place)
})

test("browser recovery never posts a journal failure's code, message or stack", t => {
  const dir = scratch(t)
  copyFileSync(new URL("../../web/tests/transaction-replay.mjs", import.meta.url), join(dir, "worker.mjs"))
  writeFileSync(join(dir, "package.json"), '{"type":"module"}')
  writeFileSync(join(dir, "noctium_witness.js"), "export default function init() {}\nexport const AuthenticatedWitness = null, BrowserClient = null, BrowserContractTarget = null")
  writeFileSync(join(dir, "transaction.mjs"), "export const browserAttempt = null, proveTransaction = null, witnessInterrupted = Symbol()")
  writeFileSync(join(dir, "TypedWitness.ScalarWitness.claim.js"), "export const binding = null")
  writeFileSync(join(dir, "recover.js"), "export const openRecoveryHost = null, recoverClaim = null")
  writeFileSync(join(dir, "app.js"), "export const openTransactionHost = null, protocolVersions = null, runContinuation = null, runFresh = null")
  writeFileSync(join(dir, "browser-localnet.js"), `
    export const chainParameters = async () => Uint8Array.of(1), providerReply = null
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
      checkKeys() {}
      startDeployment() { return {
        status() {
          if (!globalThis.deployedAttempt) return new TextEncoder().encode(JSON.stringify({intentSha256: "9".repeat(64)}))
          globalThis.effects.push("status read")
          throw Error(process.env.SECRET)
        },
        free() { globalThis.effects.push("deployment closed") }
      } }
      free() { globalThis.effects.push("target closed") }
    }
  `)
  writeFileSync(join(dir, "transaction.mjs"), `
    export const proveTransaction = null, witnessInterrupted = Symbol()
    export function browserAttempt({attemptId, contractAddress}) {
      return {async submit() {
        globalThis.deployedAttempt = attemptId
        globalThis.effects.push("deployment submitted")
        return {attemptId, contractAddress}
      }}
    }
  `)
  writeFileSync(join(dir, "TypedWitness.ScalarWitness.claim.js"), 'export const binding = {profile: "test", contract: "ScalarWitness", entrypoint: "claim"}\nexport const schema = {result: {decode() {}}}')
  writeFileSync(join(dir, "recover.js"), "export const openRecoveryHost = null, recoverClaim = null")
  writeFileSync(join(dir, "browser-localnet.js"), `
    export const chainParameters = async () => Uint8Array.of(1), providerReply = null
    export const Journal = {open() { return {close() { globalThis.effects.push("journal closed") }} }}
  `)
  writeFileSync(join(dir, "app.js"), `
    import assert from "node:assert/strict"
    import {binding as generatedBinding, schema} from "./TypedWitness.ScalarWitness.claim.js"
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
      const opened = factory({binding: generatedBinding, result: schema.result}, worker)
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
      arrayBuffer: () => new TextEncoder().encode('{"entries":[],"policy":{}}').buffer})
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
