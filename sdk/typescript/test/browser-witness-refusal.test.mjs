import assert from "node:assert/strict"
import {registerHooks} from "node:module"
import {test} from "node:test"
import {SdkError} from "../dist/index.js"
import {browserAttempt, proveTransaction, witnessInterrupted} from "../../web/transaction.mjs"

const worker = new URL("../../web/tests/transaction-replay.mjs", import.meta.url)
const adapter = new URL("../../web/transaction.mjs", import.meta.url)
const stubs = new Map([
  ["./noctium_witness.js", "export default null; export const AuthenticatedWitness = null, BrowserClient = null, BrowserContractTarget = null"],
  ["./browser-localnet.js", "export const chainParameters = null, Journal = null, providerReply = null"],
  ["./TypedWitness.ScalarWitness.claim.js", "export const binding = null"],
  ["./recover.js", "export const openRecoveryHost = null, recoverClaim = null"],
  ["./app.js", "export const openTransactionHost = null, protocolVersions = null, runContinuation = null, runFresh = null"],
  ["./scalar-fixture.mjs", "export const changedParameters = null, scalarFixture = {hostContext: {namespace: 'noctium'}}, planSha256 = null, receiptIdentity = null"]
])

async function loadProbe(t) {
  const hook = registerHooks({
    resolve(specifier, context, next) {
      if (context.parentURL === worker.href) {
        if (specifier === "./transaction.mjs") return {url: adapter.href, shortCircuit: true}
        if (stubs.has(specifier)) return {url: "data:text/javascript," + encodeURIComponent(stubs.get(specifier)), shortCircuit: true}
      }
      return next(specifier, context)
    },
    load(url, context, next) {
      const loaded = next(url, context)
      if (url !== worker.href) return loaded
      return {...loaded, source: Buffer.from(loaded.source).toString("utf8") +
        "\nexport {beginRetainedWitness, checkSigningRefusal, checkWitnessControl, openProvedCall, resume, saveFollowupCheckpoint, stageRetainedCall}\n"}
    }
  })
  const startup = Promise.withResolvers()
  const fetch = t.mock.method(globalThis, "fetch", async () => { throw Error("replay disabled") })
  globalThis.postMessage = startup.resolve
  try {
    const probes = await import(worker.href)
    assert.deepEqual(await startup.promise, {passed: false, error: "browser_setup_failed"})
    return probes
  } finally {
    fetch.mock.restore()
    delete globalThis.postMessage
    hook.deregister()
  }
}

const encode = value => new TextEncoder().encode(JSON.stringify(value))
const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
const attemptId = "a".repeat(64)
const namespace = "noctium"
const key = "cache/last"
const schema = "UIntRange<256>"
const cache = {name: "cache", operation: "private_state.read.v1", capability: "private",
  resultType: schema, parameters: [], privateKey: key}
const lookup = {name: "lookup", operation: "noctium.lookup.v1", capability: "lookup",
  resultType: schema, parameters: [{name: "seed", type: schema}]}
const binding = {profile: "test", contract: "ScalarWitness", entrypoint: "claim"}
const config = {binding, k: 9, ttl: 800, proofParametersSha256: "c".repeat(64), srs: Uint8Array.of(1),
  chainParameters: Uint8Array.of(2),
  hostContext: {attemptId, namespace},
  manifest: encode({entries: [{role: "plan"}, {role: "witnessControl"}]}),
  payloads: [encode({contractName: binding.contract, entrypoint: binding.entrypoint}), encode({witnesses: [cache, lookup]})]}
const failed = {abiVersion: 1, status: "failed", error: {code: "execution_rejected"}}
const provedCall = {intentSha256: () => "9".repeat(64), deploymentIntentSha256: () => undefined, free() { assert.fail("a successful proof was freed") }}
const claim = {public: {expected: "14"}, private: {seed: "7"}}

function retainedWitness(config, state, trace, {schedule = [cache, cache, lookup], noStage = false,
  crossed = false, repeated = false, wrongResume = false, wrongAdvance = false, refusing = true,
  ready = {abiVersion: 2, status: "ready"}, completed = {abiVersion: 1, status: "completed"},
  buffers = [], statusExtra, advanceBytes, makePrivateBytes = encode, failureBytes, failedBytes,
  allowPendingCancellation = false} = {}) {
  let pending, step = 0, refused = false
  return {
    advanceTransaction() {
      if (refused) return failedBytes ?? encode(wrongAdvance ? {...failed, extra: "unexpected"} : failed)
      if (advanceBytes) return advanceBytes
      const signature = schedule[step]
      if (!signature) return encode(completed)
      const {name, operation, capability, parameters} = signature
      pending = {name, operation, capability, protocolVersion: 2, attemptId: config.hostContext.attemptId,
        requestId: repeated ? "1" : String(step + 1)}
      return encode({abiVersion: 1, status: "need_host", request: {...pending, arguments: parameters, schema}, ...statusExtra})
    },
    privateRequest() {
      const args = pending.name === "cache" ? {key} : {seed: "7"}
      const invocationWrites = noStage && pending.name === "lookup" ? {} : {[key]: {type: schema, value: "1"}}
      const requestId = crossed && pending.name === "lookup" ? "9" : pending.requestId
      const bytes = makePrivateBytes({...pending, requestId, namespace, arguments: args, invocationWrites})
      buffers.push(bytes)
      return bytes
    },
    resume(bytes) {
      const {name, ...identity} = pending
      buffers.push(bytes)
      const reply = decode(bytes)
      if (refusing && name === "lookup") {
        assert.deepEqual(reply, {...identity, schema, outcome: "error", error: {code: "provider_failed"}})
        trace.push("refused")
        refused = true
        return failureBytes ?? encode(wrongResume ? {...failed, abiVersion: 2} : failed)
      }
      assert.deepEqual(reply, {...identity, schema, outcome: "value", value: name === "cache" ? "1" : "14"})
      trace.push("resumed")
      ++step
      return ready instanceof Uint8Array ? ready : encode(ready)
    },
    cancelToState() {
      assert.ok(refused || allowPendingCancellation)
      trace.push("cancelled")
      return state
    },
    prepareProof() {
      trace.push("prepared")
      assert.equal(refusing, false)
      return {async proveLocally() { trace.push("proved"); return provedCall }, free() { trace.push("proof freed") }}
    },
    free() { trace.push("freed") }
  }
}

async function checkAdapterRejection(options, expectedTrace, bufferCount) {
  const trace = [], buffers = []
  const witness = retainedWitness(config, undefined, trace, {refusing: false, buffers, ...options})
  const observed = {...witness, privateRequest() {
    trace.push("private")
    return witness.privateRequest()
  }}
  await assert.rejects(proveTransaction(observed, config, {...claim, async respond(name) {
    trace.push(name)
    if (options.refusing && name === "lookup") throw new SdkError("provider_failed")
    return "1"
  }}), {code: "invalid_reply", message: "invalid_reply"})
  assert.deepEqual(trace, expectedTrace)
  assert.equal(buffers.length, bufferCount)
  for (const bytes of buffers) assert.ok(bytes.every(byte => byte === 0))
}

test("browser adapter rejects a duplicate request before the second private read", async () => {
  await checkAdapterRejection({schedule: [cache, cache], repeated: true}, ["private", "cache", "resumed"], 2)
})

test("browser adapter rejects extra status fields before reading private bytes", async () => {
  await checkAdapterRejection({statusExtra: {extra: true}}, [], 0)
})

const malformedReply = () => encode("private sentinel").slice(0, -1)

test("browser adapter redacts malformed private replies and erases their bytes", async () => {
  await checkAdapterRejection({makePrivateBytes: malformedReply}, ["private"], 1)
  await checkAdapterRejection({schedule: [lookup], makePrivateBytes(request) {
    const bytes = encode({...request, arguments: {seed: "x"}})
    bytes[bytes.lastIndexOf(0x78)] = 0xff
    return bytes
  }}, ["private"], 1)
})

test("browser adapter redacts malformed progress and failure replies", async () => {
  await checkAdapterRejection({advanceBytes: malformedReply()}, [], 0)
  for (const key of ["failureBytes", "failedBytes"])
    await checkAdapterRejection({schedule: [lookup], refusing: true, [key]: malformedReply()},
      ["private", "lookup", "refused"], 2)
})

test("browser adapter requires the typed success acknowledgement before advancing", async () => {
  for (const ready of [
    {abiVersion: 1, status: "ready"},
    {abiVersion: 2, status: "accepted"},
    {abiVersion: 2, status: "ready", extra: true},
    new TextEncoder().encode("not json"),
  ]) await checkAdapterRejection({schedule: [cache, cache], ready}, ["private", "cache", "resumed"], 2)
})

test("browser adapter rejects exposed witness results before proof preparation", async () => {
  for (const completed of [
    {abiVersion: 1, status: "completed", result: null},
    {abiVersion: 1, status: "completed", result: "14"},
    {abiVersion: 1, status: "completed", result: null, extra: true},
  ]) await checkAdapterRejection({schedule: [], completed}, [], 0)
})

async function replay(probe, {effect = () => {}, ...options} = {}) {
  const trace = [], records = new Map()
  const journal = {casCounts: {created: 0, cached: 0}, async read(record) { return records.get(record) }}
  const expectedState = {free() { trace.push("state freed") }}
  const witness = retainedWitness(config, expectedState, trace, options)
  try {
    const result = await probe(witness, config, {...claim,
      async respond(name) {
        trace.push(name)
        if (name === "cache") return "1"
        effect(records, journal)
        throw new SdkError("provider_failed")
      }}, journal)
    assert.equal(result.outcome.code, "provider_failed")
    assert.equal(result.state, expectedState)
    return {trace, state: result.state}
  } catch (error) {
    assert.equal(trace.includes("prepared"), false, "refused invocation entered WASM proof preparation")
    throw error
  } finally { witness.free() }
}

async function replayCancellation(stage, {schedule = [cache, cache, lookup], effect = () => {}} = {}) {
  const trace = [], buffers = []
  const records = new Map()
  const journal = {casCounts: {created: 0, cached: 0}, async read(record) { return records.get(record) }}
  const controller = new AbortController()
  const late = Promise.withResolvers()
  late.promise.catch(() => {})
  const state = {free() { trace.push("state freed") }}
  const witness = retainedWitness(config, state, trace,
    {schedule, refusing: false, buffers, allowPendingCancellation: true})
  try {
    const staged = await stage(witness, config, {...claim,
      async respond(name) {
        trace.push(name)
        if (name === "cache") return "1"
        effect(records, journal)
        controller.abort()
        return late.promise
      }}, controller.signal, () => assert.fail("control bypassed checkpoint and journal verification"), journal, true)
    assert.equal(staged.outcome, witnessInterrupted)
    assert.equal(staged.state, state)
    return {trace, state}
  } finally {
    late.reject(new Error("late cancelled witness reply"))
    await new Promise(resolve => setImmediate(resolve))
    assert.ok(buffers.every(bytes => bytes.every(byte => byte === 0)))
  }
}

test("Chrome replay requires staged witness cancellation and refusal without proof or durable writes", async t => {
  const {beginRetainedWitness, checkSigningRefusal, checkWitnessControl: probe, openProvedCall, resume,
    saveFollowupCheckpoint, stageRetainedCall} = await loadProbe(t)
  await t.test("follow-up submit waits for the separate durable checkpoint and its readback", async () => {
    const writing = Promise.withResolvers(), reading = Promise.withResolvers()
    const trace = [], context = Uint8Array.of(17, 29)
    const transactionId = "d".repeat(64)
    const scope = {attemptId, contractAddress: "b".repeat(64), profile: binding.profile, event: "Call"}
    const first = {attemptId: "c".repeat(64)}
    const records = new Map([["checkpoint", first]])
    let readback
    const journal = {
      async saveTransaction(key, record) {
        assert.equal(key, "followup")
        trace.push("write")
        await writing.promise
        records.set(key, structuredClone(record))
      },
      async read(key) {
        assert.equal(key, "followup")
        trace.push("read")
        await reading.promise
        return readback = structuredClone(records.get(key))
      }
    }
    const attempt = browserAttempt({...scope, journal,
      checkpoint: record => saveFollowupCheckpoint(journal, record),
      client: {
        command(name) {
          trace.push(name)
          if (name === "submit") throw Error("stop before broadcast")
        },
        poll: () => encode({...scope, abiVersion: 1, transactionId, status: "step_done", phase: "Prepared"}),
        request: () => new Uint8Array(),
        recoveryContext: () => context
      }
    })
    const stopped = assert.rejects(attempt.submit(), {code: "uncertain", attemptId})
    try {
      await new Promise(resolve => setImmediate(resolve))
      assert.deepEqual(trace, ["prepare", "write"])
      assert.equal(records.has("followup"), false)
      writing.resolve()
      await new Promise(resolve => setImmediate(resolve))
      assert.deepEqual(trace, ["prepare", "write", "read"])
    } finally {
      writing.resolve()
      reading.resolve()
      await stopped
    }
    assert.deepEqual(trace, ["prepare", "write", "read", "submit"])
    assert.equal(records.get("checkpoint"), first)
    assert.deepEqual(records.get("followup"), {attemptId, transactionId, contractAddress: scope.contractAddress,
      event: "Call", context: Uint8Array.of(17, 29)})
    assert.deepEqual(context, Uint8Array.of(0, 0))
    assert.deepEqual(readback.context, Uint8Array.of(0, 0))
  })
  await t.test("follow-up checkpoint rejects changed durable identity or context", async () => {
    const record = {attemptId, transactionId: "d".repeat(64), contractAddress: "b".repeat(64), event: "Call",
      context: Uint8Array.of(17, 29)}
    for (const change of [{attemptId: "x"}, {transactionId: "x"}, {contractAddress: "x"}, {event: "Deploy"},
      {context: Uint8Array.of(17, 28)}]) {
      const stored = structuredClone({...record, ...change})
      await assert.rejects(saveFollowupCheckpoint({async saveTransaction() {}, async read() { return stored }},
        record), /changed transaction checkpoint/)
      assert.deepEqual(stored.context, Uint8Array.of(0, 0))
    }
    assert.deepEqual(record.context, Uint8Array.of(17, 29))
  })
  await t.test("requires two cache replies and the actual staged lookup", async () => {
    assert.deepEqual((await replay(probe)).trace,
      ["cache", "resumed", "cache", "resumed", "lookup", "refused", "cancelled", "freed"])
    for (const options of [{schedule: [cache, lookup]}, {noStage: true}, {crossed: true}, {repeated: true}])
      await assert.rejects(replay(probe, options), /skipped callbacks/)
  })
  await t.test("requires native refusal on resume and reobservation", async () => {
    for (const options of [{wrongResume: true}, {wrongAdvance: true}])
      await assert.rejects(replay(probe, options), /skipped callbacks/)
  })
  await t.test("blocks proof preparation when WASM reports early completion", async () => {
    await assert.rejects(replay(probe, {schedule: [cache, cache]}), /skipped callbacks/)
  })
  await t.test("detects durable changes after a valid lookup refusal", async () => {
    for (const record of ["state/" + namespace, "attempt/" + attemptId, "cas/" + attemptId, "checkpoint"])
      await assert.rejects(replay(probe, {effect: records => records.set(record, {revision: 1n})}), /changed durable state/)
    await assert.rejects(replay(probe, {effect: (_, journal) => ++journal.casCounts.created}), /changed durable state/)
  })
  for (const refusing of [false, true]) {
    await t.test(`aborts a pending ${refusing ? "refusal probe" : "staged call"} before resuming WASM`, {timeout: 1000}, async () => {
      const trace = [], buffers = [], restored = []
      const signal = new AbortController()
      const entered = Promise.withResolvers()
      const late = Promise.withResolvers()
      const state = {id: "verified checkpoint"}
      const witness = retainedWitness(config, state, trace, {refusing, buffers, allowPendingCancellation: true})
      const journal = refusing ? {casCounts: {}, async read() {}} : undefined
      const pending = stageRetainedCall(witness, config, {...claim, async respond(name) {
        trace.push(name)
        if (name === "cache") return "1"
        entered.resolve()
        return late.promise
      }}, signal.signal, value => restored.push(value), journal)
      const rejected = assert.rejects(pending, error => error === witnessInterrupted)
      await Promise.race([entered.promise, rejected.then(() => assert.fail("cancelled before the pending callback"))])
      signal.abort()
      await rejected
      assert.deepEqual(restored, [state])
      assert.deepEqual(trace, ["cache", "resumed", "cache", "resumed", "lookup", "cancelled", "freed"])
      late.resolve("14")
      await new Promise(resolve => setImmediate(resolve))
      assert.deepEqual(trace, ["cache", "resumed", "cache", "resumed", "lookup", "cancelled", "freed"])
      assert.ok(buffers.every(bytes => bytes.every(byte => byte === 0)))
    })
  }
  await t.test("checks cancellation after serialization and before resuming WASM", async () => {
    const trace = [], restored = [], buffers = []
    const signal = new AbortController()
    const state = {id: "verified checkpoint"}
    const witness = retainedWitness(config, state, trace,
      {refusing: false, schedule: [lookup], buffers, allowPendingCancellation: true})
    await assert.rejects(stageRetainedCall(witness, config, {...claim,
      async respond() {
        return {toJSON() { signal.abort(); return "14" }}
      }
    }, signal.signal, value => restored.push(value)), error => error === witnessInterrupted)
    assert.deepEqual(trace, ["cancelled", "freed"])
    assert.deepEqual(restored, [state])
    assert.ok(buffers.every(bytes => bytes.every(byte => byte === 0)))
  })
  await t.test("keeps the native proof alive until the proving promise settles", {timeout: 1000}, async () => {
    const signal = new AbortController()
    const proving = Promise.withResolvers()
    const result = {
      startCallClient() { trace.push("opened native client") },
      free() { trace.push("proved call freed") }
    }
    const trace = []
    const witness = retainedWitness(config, undefined, trace, {schedule: [], refusing: false})
    witness.prepareProof = () => ({
      proveLocally() { trace.push("proving"); return proving.promise },
      free() { trace.push("proof freed") }
    })
    const pending = stageRetainedCall(witness, config, claim, signal.signal,
      () => assert.fail("prepared witness has no checkpoint to return")).then(proved =>
      openProvedCall(proved, null, signal.signal, async () => assert.fail("opened native client after abort")))
    const rejected = assert.rejects(pending, {code: "cancelled"})
    await new Promise(resolve => setImmediate(resolve))
    assert.deepEqual(trace, ["proving"])
    signal.abort()
    await new Promise(resolve => setImmediate(resolve))
    assert.deepEqual(trace, ["proving"])
    proving.resolve(result)
    await rejected
    assert.deepEqual(trace, ["proving", "proved call freed", "proof freed", "freed"])
  })
  await t.test("the cancellation control discards the staged write and transfers the exact checkpoint", {timeout: 1000}, async () => {
    const {trace, state} = await replayCancellation(stageRetainedCall)
    assert.deepEqual(trace, ["cache", "resumed", "cache", "resumed", "lookup", "cancelled", "freed"])
    const retry = {...config, hostContext: {namespace, attemptId: "b".repeat(64)}}
    const target = {beginWitness(current, _descriptor, _chainParameters, _srs, input) {
      assert.equal(current, state)
      assert.equal(decode(input).hostContext.attemptId, retry.hostContext.attemptId)
      return retainedWitness(retry, state, trace, {refusing: false})
    }}
    const witness = beginRetainedWitness(target, state, retry, claim)
    try {
      assert.deepEqual(await proveTransaction(witness, retry, {...claim, async respond(name) {
        return name === "cache" ? "1" : "14"
      }}), {proved: provedCall, intentSha256: "9".repeat(64), result: null})
    } finally { witness.free() }
  })
  await t.test("the cancellation control requires both cache replies before lookup", {timeout: 1000}, async () => {
    await assert.rejects(replayCancellation(stageRetainedCall, {schedule: [cache, lookup]}), /skipped callbacks/)
  })
  await t.test("the cancellation control rejects durable changes", {timeout: 1000}, async () => {
    for (const record of ["state/" + namespace, "attempt/" + attemptId, "cas/" + attemptId, "checkpoint"])
      await assert.rejects(replayCancellation(stageRetainedCall, {
        effect: records => records.set(record, {revision: "changed"})
      }), /changed durable state/)
    await assert.rejects(replayCancellation(stageRetainedCall, {
      effect: (_, journal) => ++journal.casCounts.created
    }), /changed durable state/)
  })
  await t.test("recovery requires the saved cancellation control in both acknowledgement modes", async () => {
    for (const dropAck of [false, true]) await assert.rejects(resume(null, {
      async read(key) {
        assert.equal(key, "checkpoint")
        return {stagedWitnessRefused: true}
      }
    }, dropAck), /missing staged witness cancellation/)
  })
  await t.test("aborting the signing probe during the initial journal read skips Prepare", {timeout: 1000}, async () => {
    const controller = new AbortController()
    const reading = Promise.withResolvers()
    const journal = {read(key) {
      assert.equal(key, "state/" + namespace)
      return reading.promise
    }}
    const probe = checkSigningRefusal({attemptId, journal, profile: binding.profile,
      contractAddress: "b".repeat(64), event: "Call", client: {
        command() { assert.fail("started Prepare after cancellation") }
      }}, controller.signal)
    const rejected = assert.rejects(probe, {code: "cancelled", attemptId: undefined})
    controller.abort()
    reading.resolve()
    await rejected
  })
  await t.test("aborting pending funding cancels the signing probe and drops the late reply", {timeout: 1000}, async () => {
    const controller = new AbortController()
    const entered = Promise.withResolvers()
    const funding = Promise.withResolvers()
    const trace = []
    const contractAddress = "b".repeat(64)
    const scope = {attemptId, contractAddress, profile: binding.profile, event: "Call", entrypoint: "claim",
      intentSha256: "9".repeat(64), networkId: "undeployed", maxDust: "1000000"}
    let cancelled = false
    let operation = "chain.snapshot.v1"
    const client = {
      command(name) {
        trace.push(name)
        cancelled = name === "cancel"
      },
      poll() {
        return encode(cancelled ? {abiVersion: 1, status: "cancelled", phase: "Cancelled", busy: false,
          profile: binding.profile, contractAddress} : {busy: true})
      },
      request() {
        return cancelled ? new Uint8Array() : encode({...scope, abiVersion: 1, operation,
          capability: "wallet", requestId: operation === "chain.snapshot.v1" ? "1" : "2"})
      },
      transactionRequest() { return new Uint8Array() },
      complete(requestId) {
        trace.push("complete " + requestId)
        assert.equal(requestId, "1")
        operation = "funding.native.v1"
      },
      free() { trace.push("client freed") }
    }
    const proved = {
      startCallClient() { return client },
      free() { trace.push("proved call freed") }
    }
    const probe = openProvedCall(proved, null, controller.signal, handle =>
      checkSigningRefusal({...scope, client: handle, journal: {async read() {}},
        async provider(name) {
          trace.push(name)
          if (name === "chain.snapshot.v1") return {kind: "snapshot"}
          assert.equal(name, "funding.native.v1")
          entered.resolve()
          return funding.promise
        }
      }, controller.signal))

    const rejected = assert.rejects(probe, {code: "cancelled", attemptId: undefined})
    await Promise.race([entered.promise, rejected.then(() => assert.fail("cancelled before funding began"))])
    controller.abort()
    await rejected
    const expected = ["prepare", "chain.snapshot.v1", "complete 1", "funding.native.v1", "cancel",
      "client freed", "proved call freed"]
    assert.deepEqual(trace, expected)
    funding.resolve({kind: "funded"})
    await new Promise(resolve => setImmediate(resolve))
    assert.deepEqual(trace, expected)
  })
  await t.test("starts the fresh witness from the exact state returned by cancellation", async () => {
    const {trace, state} = await replay(probe)
    const fresh = {...config, hostContext: {namespace, attemptId: "b".repeat(64)}}
    let begin
    const target = {beginWitness(current, descriptor, chainParameters, srs, inputs) {
      assert.equal(current, state)
      assert.deepEqual(decode(descriptor), {abiVersion: 1, operation: "claim", k: 9, ttl: 800,
        proofParametersSha256: config.proofParametersSha256})
      assert.equal(chainParameters, config.chainParameters)
      assert.equal(srs, config.srs)
      assert.deepEqual(decode(inputs), {abiVersion: 1, hostContext: fresh.hostContext, inputs: {expected: "14", seed: "7"}})
      begin = inputs
      return retainedWitness(fresh, state, trace, {refusing: false, schedule: [cache, cache, lookup, cache, lookup]})
    }}
    const witness = beginRetainedWitness(target, state, fresh, claim)
    assert.ok(begin.every(byte => byte === 0))
    assert.deepEqual(await proveTransaction(witness, fresh, {...claim, async respond(name) {
      return name === "cache" ? "1" : "14"
    }}), {proved: provedCall, intentSha256: "9".repeat(64), result: null})
    assert.deepEqual(trace.slice(-3), ["prepared", "proved", "proof freed"])
  })
})
