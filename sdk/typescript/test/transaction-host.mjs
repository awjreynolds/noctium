import assert from "node:assert/strict"
import {test} from "node:test"
import {resolve} from "node:path"
import {fileURLToPath} from "node:url"
import {build} from "esbuild"
import {isMainThread, Worker} from "node:worker_threads"
import {protocolVersions, SdkError} from "../dist/index.js"
import {nativeAttempt} from "../../node/transaction.mjs"
import {browserAttempt} from "../../web/transaction.mjs"
// Use actual Lean-generated source, and keep the SDK and factory in one graph.
// The private driver imports below intentionally use a second SDK instance.
if (process.argv.length !== 3) throw Error("expected a Lean-generated ScalarWitness.claim TypeScript module")
const generatedPath = resolve(process.argv[2])
const generatedModule = JSON.stringify(generatedPath)
const {outputFiles} = await build({
  stdin: {
    resolveDir: fileURLToPath(new URL(".", import.meta.url)),
    contents: "export {entrypoint, integer} from '../dist/index.js'; export {binding, client, schema} from " + generatedModule + "\n" +
      'export {openRecoveryHost, openTransactionHost} from "../dist/transaction-host.js"'
  },
  alias: {"@noctium/sdk": fileURLToPath(new URL("../dist/index.js", import.meta.url))},
  bundle: true, platform: "neutral", format: "esm", target: "es2022", write: false
})
const {binding, client, schema, entrypoint, integer, openRecoveryHost, openTransactionHost} = await import(
  "data:text/javascript;base64," + Buffer.from(outputFiles[0].contents).toString("base64"))

const contractAddress = "a".repeat(64)
const deployId = "b".repeat(64)
const callId = "c".repeat(64)
const transactionId = "d".repeat(64)
const planSha256 = "e".repeat(64)
const stateSha256 = "f".repeat(64)
const metadata = () => ({...protocolVersions, binding: {...binding}, contractAddress})
const encode = value => Buffer.from(JSON.stringify(value))
const generated = {binding, result: schema.result, state: schema.state}
const input = {public: {expected: 14n}, private: {seed: 7n}, witnesses: {
  async cache() { return 1n },
  async lookup({seed}) { return seed * 2n }
}}

function boundary(adapter, attemptId, event, effects, change = {}) {
  const profile = binding.profile
  const identity = {profile, attemptId, contractAddress, event}
  let status
  const statuses = {
    prepare: "Prepared", submit: "Submitted", restore: "Uncertain", observe: "AwaitingCas", commit: "Committed"
  }
  function command(name) {
    effects.push(name)
    const phase = change[name] ?? statuses[name]
    const hash = "1".repeat(64)
    const receipt = {transactionId, contractAddress, event, height: "7", blockHash: hash,
      finalizedHeight: "7", finalizedHash: hash, contractStateSha256: stateSha256}
    status = encode({abiVersion: 1, status: "step_done", phase, ...identity, transactionId,
      durableAcknowledged: true, ...(name === "observe" || name === "commit" ? {receipt} : {}),
      ...(name === "commit" ? {privateAcknowledged: true, privateCommitted: true} : {})})
    return status
  }
  const common = {...identity, approve() { assert.fail("unexpected approval"); },
    checkpoint({transactionId: id}) { assert.equal(id, transactionId); effects.push("checkpoint") }}
  const transaction = adapter === nativeAttempt ?
    nativeAttempt({...common, client: {command, advance() { return command("restore") }, recoveryContext: () => Buffer.alloc(0)}}) :
    browserAttempt({...common, client: {command, poll() { return status ?? command("restore") },
      request: () => Buffer.alloc(0), recoveryContext: () => Buffer.alloc(0)}})
  return {attemptId, transaction, result: null, close() { effects.push("close") }}
}

function freshWorker(adapter, effects, changes = {}) {
  return {metadata: metadata(), close() { effects.push("close worker") },
    async openDeployment(args) {
      assert.deepEqual(args, {})
      return boundary(adapter, deployId, "Deploy", effects, changes)
    },
    async openCall(call) {
      assert.deepEqual(call.public, {expected: "14"})
      assert.deepEqual(call.private, {seed: "7"})
      const lookup = {attemptId: callId, requestId: "1", operation: "noctium.lookup.v1", capability: "lookup"}
      assert.equal(await call.respond("lookup", {seed: "7"}, lookup), "14")
      return boundary(adapter, callId, "Call", effects, changes)
    }}
}

function restoreWorker(adapter, effects) {
  const source = {metadata: metadata(), attemptId: callId, close() { effects.push("close worker") },
    identity: {attemptId: callId, contractAddress, transactionId, planSha256},
    async openRecovery(id) {
      assert.equal(id, callId)
      return {...boundary(adapter, callId, "Call", effects),
        identity: {...source.identity},
        readCell(request) {
          assert.deepEqual(request, {abiVersion: 1, name: "total", keys: [], planSha256, stateSha256})
          effects.push("read cell")
          return {abiVersion: 1, kind: "cell", value: "14"}
        }}
    }}
  return source
}

async function replay(adapter) {
  const freshSteps = ["prepare", "checkpoint", "submit", "observe", "commit", "close"]
  const effects = []
  const worker = freshWorker(adapter, effects)
  const ready = openTransactionHost(generated, worker)
  worker.metadata.binding.entrypoint = "altered"
  for (const value of [ready, ready.host, ready.host.binding, ready.host.capabilities, ready.transport])
    assert.ok(Object.isFrozen(value))
  const app = client(ready.host, ["transact"], ready.transport)
  assert.equal((await app.deploy({})).attemptId, deployId)
  await assert.rejects(app.submit({...input, witnesses: {...input.witnesses, async lookup() {
    throw Error("private diagnostic")
  }}}), error => error.code === "provider_failed" && error.attemptId === undefined &&
    error.cause === undefined && !error.stack.includes("private diagnostic"))
  let closes
  const call = await app.submit(input, {onProgress(event) {
    if (event.phase === "Prepared")
      closes = assert.rejects(ready.close(), {code: "unavailable_capability"})
  }})
  assert.ok(closes, "submission skipped the Prepared callback")
  await closes
  assert.equal(call.receipt.attemptId, callId)
  assert.equal(call.result, undefined)
  await ready.close()
  await ready.close()
  await assert.rejects(app.submit(input), {code: "unavailable_capability"})
  assert.deepEqual(effects, [...freshSteps, ...freshSteps, "close worker"])

  effects.length = 0
  const uncertain = openTransactionHost(generated, freshWorker(adapter, effects, {submit: "Uncertain"}))
  const callApp = client(uncertain.host, ["transact"], uncertain.transport)
  await assert.rejects(callApp.submit(input), {code: "uncertain", attemptId: callId})
  await assert.rejects(callApp.submit(input), {code: "unavailable_capability"})
  assert.deepEqual(effects, ["prepare", "checkpoint", "submit", "close"])
  await uncertain.close()

  effects.length = 0
  const source = restoreWorker(adapter, effects)
  const recovery = openRecoveryHost(generated, source)
  const reader = client(recovery.host, ["recover", "read"], recovery.transport)
  await assert.rejects(reader.read(), {code: "unavailable_capability"})
  await assert.rejects(reader.recover(deployId), {code: "invalid_value"})
  assert.deepEqual(await reader.recover(callId), call.receipt)
  assert.deepEqual(await reader.read(), {total: 14n})
  for (const field of ["contractAddress", "transactionId", "planSha256"]) {
    const expected = source.identity[field]
    source.identity[field] = "0".repeat(64)
    await assert.rejects(reader.recover(callId), {code: "invalid_reply"})
    await assert.rejects(reader.read(), {code: "unavailable_capability"})
    source.identity[field] = expected
  }
  await recovery.close()
  await assert.rejects(reader.recover(callId), {code: "unavailable_capability"})
  assert.deepEqual(effects, ["restore", "observe", "commit", "read cell", "close", "close", "close", "close", "close worker"])

  // Opening a worker failed before dispatch. The host is still reusable.
  {
    const effects = []
    const worker = freshWorker(adapter, effects)
    const open = worker.openCall.bind(worker)
    let first = true
    worker.openCall = async (...args) => {
      if (first) {
        first = false
        throw Error("private startup failure")
      }
      return open(...args)
    }
    const ready = openTransactionHost(generated, worker)
    const app = client(ready.host, ["transact"], ready.transport)
    await assert.rejects(app.submit(input), error => error.code === "provider_failed" &&
      error.attemptId === undefined && !error.stack.includes("private startup failure"))
    assert.deepEqual(effects, [])
    assert.equal((await app.submit(input)).receipt.attemptId, callId)
    await ready.close()
    assert.deepEqual(effects, [...freshSteps, "close worker"])
  }

  // A worker channel might fail after the ledger commit, before returning a receipt.
  for (const method of ["openDeployment", "openCall"]) {
    const effects = []
    const worker = freshWorker(adapter, effects)
    const open = worker[method].bind(worker)
    worker[method] = async (...args) => {
      const attempt = await open(...args)
      const submit = attempt.transaction.submit.bind(attempt.transaction)
      attempt.transaction.submit = async (...options) => {
        await submit(...options)
        throw Error("private worker reply lost")
      }
      return attempt
    }
    const ready = openTransactionHost(generated, worker)
    const app = client(ready.host, ["transact"], ready.transport)
    const deploy = method === "openDeployment"
    const run = () => deploy ? app.deploy({}) : app.submit(input)
    await assert.rejects(run(), error => error.code === "uncertain" &&
      error.attemptId === (deploy ? deployId : callId) && error.cause === undefined &&
      !error.stack.includes("private worker reply lost"))
    await assert.rejects(run(), {code: "unavailable_capability"})
    await ready.close()
    assert.deepEqual(effects, ["prepare", "checkpoint", "submit", "observe", "commit", "close", "close worker"])
  }
}

if (isMainThread) {
  test("typed browser worker host drives existing browser attempt and receipt reader", () => replay(browserAttempt))
  test("typed Node worker host drives existing native attempt and receipt reader", () => new Promise((resolve, reject) => {
    const worker = new Worker(new URL(import.meta.url), {argv: [generatedPath]})
    worker.on("exit", code => code === 0 ? resolve() : reject(Error("Node worker exit " + code)))
    worker.on("error", reject)
  }))
  test("call-only host rejects deployment before worker I/O", async () => {
    const effects = []
    const worker = freshWorker(browserAttempt, effects)
    Object.defineProperty(worker, "openDeployment", {get() { assert.fail("deployment was inspected") }})
    const ready = openTransactionHost(generated, worker, {attemptId: callId})
    const app = client(ready.host, ["transact"], ready.transport)
    await assert.rejects(app.deploy({}), {code: "unavailable_capability"})
    await assert.rejects(app.deploy({}, {signal: AbortSignal.abort()}), {code: "unavailable_capability"})
    assert.deepEqual(effects, [])
    await ready.close()
    assert.deepEqual(effects, ["close worker"])
  })
  for (const [phase, code] of [["Rejected", "uncertain"], ["Conflicted", "conflicted"]]) {
    test("call-only host retires after durable " + phase + " even when cleanup succeeds", async () => {
      const effects = []
      const worker = freshWorker(browserAttempt, effects, {submit: phase})
      const ready = openTransactionHost(generated, worker, {attemptId: callId})
      const app = client(ready.host, ["transact"], ready.transport)
      await assert.rejects(app.submit(input), {code, attemptId: callId})
      const completed = [...effects]
      await assert.rejects(app.submit(input), {code: "unavailable_capability"})
      assert.deepEqual(effects, completed)
      await ready.close()
    })
  }
  test("call-only bootstrap requires valid expected identity and negotiated metadata", () => {
    const effects = []
    const worker = freshWorker(browserAttempt, effects)
    for (const [attempt, patch, code] of [
      ["invalid", {}, "invalid_value"],
      [callId, {witnessProtocolVersion: 3}, "unsupported_version"],
      [callId, {binding: {...binding, entrypoint: "inspect"}}, "artifact_mismatch"],
      [callId, {contractAddress: "invalid"}, "invalid_value"]
    ]) {
      worker.metadata = {...metadata(), ...patch}
      assert.throws(() => openTransactionHost(generated, worker, {attemptId: attempt}), {code})
    }
    delete worker.openCall
    assert.throws(() => openTransactionHost(generated, worker, {attemptId: callId}), {code: "invalid_value"})
    assert.deepEqual(effects, [])
  })
  test("call-only host checks identity before native work and retires after success", async () => {
    const effects = []
    const worker = freshWorker(browserAttempt, effects)
    delete worker.openDeployment
    const open = worker.openCall.bind(worker)
    let crossed = true
    worker.openCall = async (...args) => {
      const attempt = await open(...args)
      if (crossed) {
        attempt.attemptId = deployId
        Object.defineProperty(attempt, "transaction", {get() { assert.fail("crossed attempt entered native work") }})
      }
      return attempt
    }
    const ready = openTransactionHost(generated, worker, {attemptId: callId})
    const app = client(ready.host, ["transact"], ready.transport)
    await assert.rejects(app.submit(input), {code: "invalid_reply"})
    assert.deepEqual(effects, ["close"])
    crossed = false
    let busy
    const {receipt} = await app.submit(input, {onProgress(event) {
      if (event.phase === "Prepared") busy = Promise.all([
        assert.rejects(app.submit(input), {code: "unavailable_capability"}),
        assert.rejects(ready.close(), {code: "unavailable_capability"})
      ])
    }})
    assert.ok(busy)
    await busy
    assert.equal(receipt.attemptId, callId)
    assert.ok(Object.isFrozen(receipt))
    await assert.rejects(app.submit(input), {code: "unavailable_capability"})
    await ready.close()
    await ready.close()
    assert.deepEqual(effects, ["close", "prepare", "checkpoint", "submit", "observe", "commit", "close", "close worker"])
  })
  test("call-only host retains the pinned recovery identity and retires after uncertainty", async () => {
    for (const interruptedOpen of [true, false]) {
      const effects = []
      const worker = freshWorker(browserAttempt, effects, {submit: "Uncertain"})
      if (interruptedOpen) worker.openCall = async () => { throw new SdkError("uncertain", deployId) }
      const ready = openTransactionHost(generated, worker, {attemptId: callId})
      const app = client(ready.host, ["transact"], ready.transport)
      await assert.rejects(app.submit(input), {code: "uncertain", attemptId: callId})
      await assert.rejects(app.submit(input), {code: "unavailable_capability"})
      await ready.close()
      assert.deepEqual(effects, interruptedOpen ? ["close worker"] :
        ["prepare", "checkpoint", "submit", "close", "close worker"])
    }
  })
  test("busy recovery revokes reads and prevents a late recovery from publishing read access", async () => {
    const effects = []
    const worker = restoreWorker(browserAttempt, effects)
    const open = worker.openRecovery.bind(worker)
    let revoke
    let readRace
    let cellFields = 0
    worker.openRecovery = async (...args) => {
      const attempt = await open(...args)
      const read = attempt.readCell
      attempt.readCell = request => {
        const cell = read(request)
        if (revoke) queueMicrotask(() => { readRace = revoke() })
        return new Proxy(cell, {
          has(target, key) { cellFields++; return Reflect.has(target, key) }
        })
      }
      return attempt
    }
    const host = openRecoveryHost(generated, worker)
    const app = client(host.host, ["recover", "read"], host.transport)
    await app.recover(callId)
    revoke = () => assert.rejects(app.recover(callId), {code: "unavailable_capability"})
    await assert.rejects(app.read(), {code: "unavailable_capability"})
    await readRace
    await assert.rejects(app.read(), {code: "unavailable_capability"})
    assert.deepEqual(effects, ["restore", "observe", "commit", "read cell"])

    revoke = undefined
    cellFields = 0
    await app.recover(callId)
    let invalidation
    let reenter = true
    const signal = {
      get aborted() {
        if (reenter && effects.at(-1) === "read cell") {
          reenter = false
          invalidation = assert.rejects(app.recover(callId), {code: "unavailable_capability"})
        }
        return false
      },
      addEventListener() {},
      removeEventListener() {}
    }
    await assert.rejects(app.read({signal}), {code: "unavailable_capability"})
    assert.ok(invalidation)
    assert.equal(cellFields, 0)
    await invalidation
    await assert.rejects(app.read(), {code: "unavailable_capability"})

    const accepted = Promise.withResolvers()
    const release = Promise.withResolvers()
    const first = app.recover(callId, {onProgress(event) {
      if (event.phase === "Accepted") {
        accepted.resolve()
        return release.promise
      }
    }})
    await Promise.race([
      accepted.promise,
      first.then(() => assert.fail("recovery completed without reporting Accepted"))
    ])
    await assert.rejects(app.recover(callId), {code: "unavailable_capability"})
    release.resolve()
    await assert.rejects(first, {code: "uncertain", attemptId: callId})
    await assert.rejects(app.read(), {code: "unavailable_capability"})
    await host.close()
    assert.deepEqual(effects, [
      "restore", "observe", "commit", "read cell", "close",
      "restore", "observe", "commit", "read cell", "close",
      "restore", "observe", "commit", "close", "close worker"
    ])
  })
  test("bootstrap rejects version, binding and address mismatches without opening an attempt", () => {
    const effects = []
    for (const [patch, code] of [
      [{witnessProtocolVersion: 3}, "unsupported_version"],
      [{binding: {...binding, entrypoint: "inspect"}}, "artifact_mismatch"],
      [{contractAddress: ""}, "invalid_value"]
    ]) {
      const worker = freshWorker(browserAttempt, effects)
      Object.assign(worker.metadata, patch)
      assert.throws(() => openTransactionHost(generated, worker), {code})
    }
    const incomplete = freshWorker(browserAttempt, effects)
    delete incomplete.openCall
    assert.throws(() => openTransactionHost(generated, incomplete), {code: "invalid_value"})
    const restore = restoreWorker(browserAttempt, effects)
    delete restore.openRecovery
    assert.throws(() => openRecoveryHost(generated, restore), {code: "invalid_value"})
    assert.deepEqual(effects, [])
  })
  test("fresh calls and recovery keep the original signal across the first await", async () => {
    const effects = []
    const fresh = openTransactionHost(generated, freshWorker(browserAttempt, effects))
    const freshApp = client(fresh.host, ["transact"], fresh.transport)
    const options = {signal: new AbortController().signal}
    const freshPending = freshApp.submit(input, options)
    options.signal = AbortSignal.abort()
    await freshPending
    await fresh.close()

    const restore = openRecoveryHost(generated, restoreWorker(browserAttempt, effects))
    const restoreApp = client(restore.host, ["recover", "read"], restore.transport)
    options.signal = new AbortController().signal
    const restorePending = restoreApp.recover(callId, options)
    options.signal = AbortSignal.abort()
    await restorePending
    assert.deepEqual(await restoreApp.read(), {total: 14n})
    await assert.rejects(restoreApp.read(options), {code: "cancelled"})
    await restore.close()
  })

  test("inherited options cancel before opening a deployment, call or recovery", async () => {
    const effects = []
    const worker = freshWorker(browserAttempt, effects)
    const restore = restoreWorker(browserAttempt, effects)
    const inherited = Object.create({signal: AbortSignal.abort()})
    for (const [mode, operation] of [["fresh", "openDeployment"], ["fresh", "openCall"], ["restore", "openRecovery"]]) {
      const adapter = mode === "fresh" ? worker : restore
      const open = adapter[operation].bind(adapter)
      adapter[operation] = (...args) => {
        effects.push(operation)
        return open(...args)
      }
    }
    const fresh = openTransactionHost(generated, worker)
    const recovery = openRecoveryHost(generated, restore)
    const app = client(fresh.host, ["transact"], fresh.transport)
    const restored = client(recovery.host, ["recover", "read"], recovery.transport)
    await assert.rejects(app.deploy({}, inherited), {code: "cancelled"})
    await assert.rejects(app.submit(input, inherited), {code: "cancelled"})
    await assert.rejects(restored.recover(callId, inherited), {code: "cancelled"})
    assert.deepEqual(effects, [])
    await fresh.close()
    await recovery.close()
  })

  test("host samples only declared options and reads a structural signal once per operation", async () => {
    const effects = [], progress = []
    const signal = new AbortController().signal
    let reads = 0
    const options = Object.create({onProgress: event => progress.push(event.phase)})
    Object.defineProperties(options, {
      signal: {get() { reads++; return signal }, enumerable: true},
      unrelated: {get() { throw Error("unexpected option access") }, enumerable: true}
    })
    const fresh = openTransactionHost(generated, freshWorker(browserAttempt, effects))
    const recovery = openRecoveryHost(generated, restoreWorker(browserAttempt, effects))
    const app = client(fresh.host, ["transact"], fresh.transport)
    const restored = client(recovery.host, ["recover", "read"], recovery.transport)
    await app.submit(input, options)
    assert.equal(reads, 1)
    assert.ok(progress.includes("Prepared"))
    await restored.recover(callId, options)
    assert.equal(reads, 2)
    assert.deepEqual(await restored.read(options), {total: 14n})
    assert.equal(reads, 3)
    await fresh.close()
    await recovery.close()
  })

  test("a non-unit generated client cannot deploy or submit through a unit host", async () => {
    const effects = []
    const fresh = openTransactionHost(generated, freshWorker(browserAttempt, effects))
    const nonUnit = entrypoint(binding, {...schema, result: integer(256n)})
    assert.throws(() => nonUnit(fresh.host, ["transact"], fresh.transport), {code: "artifact_mismatch"})
    assert.deepEqual(effects, [])
    await fresh.close()
  })

  test("progress methods retain their class receiver through submission and recovery", async () => {
    class Subscriber {
      #phases = []
      onProgress(event) { this.#phases.push(event.phase) }
      get phases() { return this.#phases }
    }
    const effects = []
    const fresh = openTransactionHost(generated, freshWorker(browserAttempt, effects))
    const recovery = openRecoveryHost(generated, restoreWorker(browserAttempt, effects))
    const observer = new Subscriber()
    await client(fresh.host, ["transact"], fresh.transport).submit(input, observer)
    assert.ok(observer.phases.includes("Prepared"))
    const count = observer.phases.length
    await client(recovery.host, ["recover"], recovery.transport).recover(callId, observer)
    assert.ok(observer.phases.length > count)
    await fresh.close()
    await recovery.close()
  })

  test("abort during open closes each attempt without starting native work", async () => {
    for (const operation of ["deploy", "submit", "recover"]) {
      const effects = []
      const abort = new AbortController()
      const worker = operation === "recover" ? restoreWorker(browserAttempt, effects) : freshWorker(browserAttempt, effects)
      const method = {deploy: "openDeployment", submit: "openCall", recover: "openRecovery"}[operation]
      const open = worker[method].bind(worker)
      worker[method] = async (...args) => {
        const attempt = await open(...args)
        abort.abort()
        attempt.transaction = {
          async submit() { effects.push("submit"); throw Error("submitted after abort") },
          async recover() { effects.push("recover"); throw Error("recovered after abort") }
        }
        return attempt
      }
      const restored = operation === "recover"
      const owned = restored ? openRecoveryHost(generated, worker) : openTransactionHost(generated, worker)
      const app = client(owned.host, [restored ? "recover" : "transact"], owned.transport)
      const value = {deploy: {}, submit: input, recover: callId}[operation]
      await assert.rejects(app[operation](value, {signal: abort.signal}), {code: "cancelled"})
      assert.deepEqual(effects, ["close"])
      await owned.close()
    }
  })

  test("result and attempt ID are checked and captured before native submission", async () => {
    const effects = []
    const worker = freshWorker(browserAttempt, effects)
    const open = worker.openCall.bind(worker)
    let shape = "result"
    worker.openCall = async (...args) => {
      const attempt = await open(...args)
      if (shape === "result") attempt.result = undefined
      if (shape === "accessor") Object.defineProperty(attempt, "attemptId", {
        get() { effects.push("identity accessor"); return callId }
      })
      if (shape === "mutation") {
        const submit = attempt.transaction.submit
        attempt.transaction.submit = async (...options) => {
          attempt.attemptId = deployId
          attempt.result = "crossed result"
          return submit(...options)
        }
      }
      return attempt
    }
    const ready = openTransactionHost(generated, worker)
    const app = client(ready.host, ["transact"], ready.transport)
    await assert.rejects(app.submit(input), {code: "invalid_reply"})
    shape = "accessor"
    await assert.rejects(app.submit(input), {code: "invalid_reply"})
    assert.deepEqual(effects, ["close", "close"])
    shape = "mutation"
    const result = await app.submit(input)
    assert.equal(result.result, undefined)
    assert.equal(result.receipt.attemptId, callId)
    assert.deepEqual(effects, ["close", "close", "prepare", "checkpoint", "submit", "observe", "commit", "close"])
    await ready.close()
  })

  test("fresh receipts require the canonical fields and survive mutation of the native reply", async () => {
    for (const [key, invalid] of [
      ["attemptId", deployId], ["contractAddress", "crossed-address"], ["transactionId", ""],
      ["finalizedHeight", 0n], ["finalizedHeight", 1n << 64n], ["finalizedHeight", "7"],
      ["finalizedHash", ""], ["contractStateSha256", ""], ["unexpected", null],
      [Symbol("extra"), null], [undefined, undefined]
    ]) {
      const effects = []
      const worker = freshWorker(browserAttempt, effects)
      const open = worker.openCall.bind(worker)
      let raw
      worker.openCall = async (...args) => {
        const attempt = await open(...args)
        const submit = attempt.transaction.submit
        attempt.transaction.submit = async (...options) => {
          raw = {...await submit(...options)}
          if (key !== undefined) raw[key] = invalid
          return raw
        }
        return attempt
      }
      const ready = openTransactionHost(generated, worker)
      const app = client(ready.host, ["transact"], ready.transport)
      if (key !== undefined) {
        await assert.rejects(app.submit(input), {code: "uncertain", attemptId: callId})
        await assert.rejects(app.submit(input), {code: "unavailable_capability"})
      } else {
        const {receipt} = await app.submit(input)
        raw.contractStateSha256 = "changed"
        assert.ok(Object.isFrozen(receipt))
        assert.equal(receipt.contractStateSha256, stateSha256)
      }
      await ready.close()
      assert.deepEqual(effects, ["prepare", "checkpoint", "submit", "observe", "commit", "close", "close worker"])
    }
  })

  test("failed native detach exposes only uncertainty and blocks another attempt", async () => {
    const effects = []
    const worker = freshWorker(browserAttempt, effects)
    const open = worker.openCall.bind(worker)
    worker.openCall = async (...args) => {
      const attempt = await open(...args)
      const release = attempt.close.bind(attempt)
      let refused = false
      attempt.close = () => {
        if (refused) return release()
        refused = true
        throw Error("private native diagnostic")
      }
      return attempt
    }
    const ready = openTransactionHost(generated, worker)
    const app = client(ready.host, ["transact"], ready.transport)
    await assert.rejects(app.submit(input), error => error.code === "uncertain" &&
      error.attemptId === callId && error.cause === undefined && !error.stack.includes("private native diagnostic"))
    await assert.rejects(app.submit(input), {code: "unavailable_capability"})
    await ready.close()
    assert.deepEqual(effects, ["prepare", "checkpoint", "submit", "observe", "commit", "close", "close worker"])
  })
} else {
  await replay(nativeAttempt)
}
