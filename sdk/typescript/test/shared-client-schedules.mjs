// Exercise the exact bundled client with the two replay transport schedules.
import assert from "node:assert/strict"
import {createRequire} from "node:module"
import {resolve} from "node:path"
import {pathToFileURL} from "node:url"

const web = pathToFileURL(resolve(process.argv[2], "web") + "/")
const {openTransactionHost, protocolVersions, runContinuation, runFresh} = await import(new URL("app.js", web))
const {openRecoveryHost, recoverClaim} = await import(new URL("recover.js", web))
const sdkEntry = createRequire(new URL("../package.json", web)).resolve("@noctium/sdk")
const {SdkError} = await import(pathToFileURL(sdkEntry))
const {interruptible, transact} = await import(new URL("transaction.js", pathToFileURL(sdkEntry)))

const attemptId = "1".repeat(64)
const transactionId = "2".repeat(64)
const contractAddress = "3".repeat(64)
const planSha256 = "4".repeat(64)
const receipt = {
  attemptId, transactionId, contractAddress, finalizedHeight: 8n,
  finalizedHash: "5".repeat(64), contractStateSha256: "6".repeat(64)
}
const deployment = {
  ...receipt, attemptId: "7".repeat(64), transactionId: "8".repeat(64),
  finalizedHeight: 5n, finalizedHash: "9".repeat(64), contractStateSha256: "a".repeat(64)
}

const metadata = {
  ...protocolVersions, contractAddress,
  binding: {contract: "TypedWitness.ScalarWitness", entrypoint: "claim",
    profile: "midnight-ledger-10-zkir-4.0.0-rc.2"}
}

const witnessNames = ["cache", "cache", "lookup", "cache", "lookup"]
const refusedId = "b".repeat(64)
const cancelledId = "c".repeat(64)
async function replay({prepareBeforeDeploy, dropAck, fault, useFactory = false, probes = true}) {
  const phases = []
  const values = []
  async function prove(input) {
    phases.push("prove")
    assert.deepEqual(input.public, {expected: "14"})
    assert.deepEqual(input.private, {seed: "7"})
    for (const [slot, name] of witnessNames.entries()) {
      const lookup = name === "lookup"
      values.push(await input.respond(name, lookup ? {seed: "7"} : {}, {
        attemptId, requestId: String(slot),
        operation: lookup ? "noctium.lookup.v1" : "private_state.read.v1",
        capability: lookup ? "lookup" : "private"
      }))
    }
    return {intentSha256: "9".repeat(64), publicIntent: Uint8Array.of(1), result: null}
  }

  let submissions = 0
  let lateLookup
  let opened
  let closed = 0
  const close = () => { closed++ }
  const fresh = await runFresh(async prepare => {
    if (prepareBeforeDeploy) await prepare({prove})
    const transport = {
      async deploy(args) {
        phases.push("deploy")
        assert.deepEqual(args, {})
        return deployment
      },
      async submit(input, options) {
        assert.deepEqual(input.public, {expected: "14"})
        assert.deepEqual(input.private, {seed: "7"})
        submissions++
        if (probes && submissions === 1) {
          phases.push("cancel")
          assert.equal(options.signal.aborted, false)
          assert.equal(typeof options.onProgress, "function")
          if (fault === "cancel-early") throw new SdkError("cancelled")
          for (const slot of [1, 2]) {
            assert.equal(await input.respond("cache", {}, {
              attemptId: cancelledId, requestId: String(slot),
              operation: "private_state.read.v1", capability: "private"
            }), "1")
          }
          if (fault === "cancel-progress")
            options.onProgress({kind: "transaction", phase: "Proved", attemptId: cancelledId})
          if (fault === "cancel-success") return {receipt: {...receipt, attemptId: cancelledId}, result: null}
          await interruptible(options.signal, () => {
            const response = input.respond("lookup", {seed: "7"}, {
              attemptId: fault === "cancel-attempt" ? refusedId : cancelledId, requestId: "3",
              operation: "noctium.lookup.v1", capability: "lookup"
            })
            lateLookup = assert.rejects(response, {code: "provider_failed", message: "provider_failed"})
            return response
          })
          assert.fail("cancellation did not stop the pending lookup")
        }
        assert.equal(options, undefined)
        if (probes && submissions === 2) {
          phases.push("refuse")
          for (const [slot, name] of witnessNames.slice(0, 3).entries()) {
            if (fault === "skipped" && slot === 1) continue
            const lookup = name === "lookup"
            try {
              const result = await input.respond(name, lookup ? {seed: fault === "seed" ? "6" : "7"} : {}, {
                attemptId: fault === "attempt" && slot === 0 ? attemptId : refusedId,
                requestId: fault === "duplicate" ? "1" : fault === "overflow" && lookup ? "18446744073709551616"
                  : fault === "numeric" && lookup ? 3 : String(slot + 1),
                operation: lookup ? "noctium.lookup.v1" : "private_state.read.v1",
                capability: lookup ? "lookup" : "private"
              })
              assert.equal(lookup, false)
              assert.equal(result, "1")
            } catch (error) {
              assert.equal(slot, 2)
              assert.equal(error.code, "provider_failed")
              if (fault === "diagnostic") error.stack += " private lookup unavailable"
              if (fault === "name") error.name = "WrongError"
              if (fault === "cause") error.cause = new Error("unexpected detail")
              if (fault === "detail") error.detail = "unexpected detail"
              if (fault === "success") return {receipt, result: null}
              throw error
            }
          }
          assert.fail("refusal did not stop the first submission")
        }
        if (!prepareBeforeDeploy) await prove(input)
        phases.push("submit")
        // A crossed receipt leaves the opened host without an authenticated acknowledgement.
        if (dropAck && useFactory) return {receipt: {...receipt, attemptId: deployment.attemptId}, result: null}
        if (dropAck) throw Object.assign(new Error("uncertain"), {code: "uncertain", attemptId})
        return {receipt, result: null}
      }
    }
    if (!probes && !useFactory) return transport
    opened = openTransactionHost({
      metadata, close,
      async openDeployment(args) {
        return {attemptId: deployment.attemptId, close, transaction: {submit: () => transport.deploy(args)}}
      },
      async openCall(input) {
        return {
          attemptId: probes && submissions === 0 ? cancelledId
            : probes && submissions === 1 ? refusedId : attemptId,
          result: null, close,
          transaction: {async submit(options) { return (await transport.submit(input, options)).receipt }}
        }
      }
    })
    if (useFactory) return opened
    // Route the interrupted provider through the factory's public error boundary.
    // The raw schedule permits deliberate corruption of its output.
    return {...transport, async submit(input, options) {
      if (!options?.signal) return transport.submit(input, options)
      try { return await opened.transport.submit(input, options) }
      catch (error) {
        if (fault === "cancel-identity") error.attemptId = cancelledId
        if (fault === "cancel-diagnostic") error.stack += " private lookup cancelled"
        throw error
      }
    }}
  }, attemptId, dropAck, probes ? {
    attemptId: fault === "reuse" ? attemptId : refusedId,
    cancelledAttemptId: fault === "reuse-cancel" ? refusedId : cancelledId
  } : undefined)
  await lateLookup
  await opened?.close()
  const freshCloses = (useFactory ? 3 : 0) + (probes ? 2 : 0)
  assert.equal(closed, freshCloses)
  assert.equal(submissions, probes ? 3 : 1)
  const probePhases = probes ? ["cancel", "refuse"] : []
  assert.deepEqual(phases, prepareBeforeDeploy
    ? ["prove", "deploy", ...probePhases, "submit"] : ["deploy", ...probePhases, "prove", "submit"])
  assert.deepEqual(fresh, {deployment, calls: witnessNames, receipt: dropAck ? undefined : receipt})
  assert.deepEqual(values, ["1", "1", "14", "1", "14"])

  const reads = []
  let recoveryRequests = 0
  const source = {
    attemptId, transactionId, contractAddress, planSha256,
    async recover(id) {
      assert.equal(id, transactionId)
      recoveryRequests++
      return receipt
    },
    readCell(request) {
      reads.push(request)
      return {abiVersion: 1, kind: "cell", value: "14"}
    }
  }
  let recovered
  if (useFactory) {
    const openedRecovery = openRecoveryHost({
      metadata, attemptId, close,
      async openRecovery(id) {
        assert.equal(id, attemptId)
        return {
          identity: {attemptId, transactionId, contractAddress, planSha256},
          transaction: {recover: source.recover},
          readCell: source.readCell,
          close
        }
      }
    })
    recovered = await recoverClaim({
      ...source,
      recover() { assert.fail("negotiated recovery used the standalone source") },
      readCell() { assert.fail("negotiated read used the standalone source") }
    }, openedRecovery)
    await openedRecovery.close()
    assert.equal(closed, freshCloses + 2)
  } else {
    recovered = await recoverClaim(source)
  }
  assert.equal(recoveryRequests, 1)
  assert.deepEqual(recovered, receipt)
  assert.deepEqual(reads, [{
    abiVersion: 1, name: "total", keys: [], planSha256, stateSha256: receipt.contractStateSha256
  }])
  return {fresh, recovered, values, reads}
}

for (const dropAck of [false, true]) {
  const early = await replay({prepareBeforeDeploy: true, dropAck})
  const late = await replay({prepareBeforeDeploy: false, dropAck})
  assert.deepEqual(early, late)
  for (const prepareBeforeDeploy of [true, false]) {
    assert.deepEqual(await replay({prepareBeforeDeploy, dropAck, useFactory: true}), early)
    assert.deepEqual(await replay({prepareBeforeDeploy, dropAck, probes: false}), early)
    assert.deepEqual(await replay({prepareBeforeDeploy, dropAck, probes: false, useFactory: true}), early)
  }
}
console.log("Shared app and recovery agree across both proof schedules and acknowledgement modes")

const invalidHost = {...metadata, binding: {...metadata.binding, entrypoint: "other"}}
const unexpected = () => assert.fail("opened transport used before successful negotiation")
assert.throws(() => openTransactionHost({
  metadata: invalidHost, openDeployment: unexpected, openCall: unexpected, close: unexpected
}), {code: "artifact_mismatch"})
assert.throws(() => openRecoveryHost({
  metadata: invalidHost, attemptId, openRecovery: unexpected, close: unexpected
}), {code: "artifact_mismatch"})
await assert.rejects(runFresh(async () => ({
  host: {...invalidHost, capabilities: ["transact"]},
  transport: {deploy: unexpected, submit: unexpected}
}), attemptId, false), {code: "artifact_mismatch"})
await assert.rejects(recoverClaim({attemptId, recover: unexpected, readCell: unexpected}, {
  host: {...invalidHost, capabilities: ["recover", "read"]},
  transport: {recover: unexpected, read: unexpected}
}), {code: "artifact_mismatch"})
console.log("Shared app checks the negotiated host before using either transport")

const continuationId = "d".repeat(64)
const continuationReceipt = {...receipt, attemptId: continuationId, transactionId: "e".repeat(64),
  finalizedHeight: 9n, finalizedHash: "f".repeat(64), contractStateSha256: "0".repeat(64)}
function continuationWorker(effects, fault, transaction) {
  return {
    metadata: fault === "binding" ? invalidHost : metadata,
    close() {
      effects.push("close worker")
      if (fault === "worker close" || fault === "callback attempt with close failure") throw Error("close failed")
    },
    async openCall(input, options) {
      effects.push("open call")
      assert.deepEqual(input.public, {expected: "18"})
      assert.deepEqual(input.private, {seed: "9"})
      if (!transaction) assert.equal(options, undefined)
      const schedule = fault === "order" ? ["cache", "lookup", "cache", "cache", "lookup"] : witnessNames
      for (const [slot, name] of schedule.entries()) {
        if (fault === "missing callback" && slot === 4) continue
        const lookup = name === "lookup"
        const seed = fault === "seed" && slot === 4 ? "8" : "9"
        const requestId = fault === "duplicate ID" && slot === 4 ? "1" :
          fault === "overflow ID" && slot === 4 ? "18446744073709551616" : String(slot + 1)
        assert.equal(await input.respond(name, lookup ? {seed} : {}, {
          attemptId: fault?.startsWith("callback attempt") && slot === 4 ? attemptId : continuationId,
          requestId, operation: lookup ? "noctium.lookup.v1" : "private_state.read.v1",
          capability: lookup ? "lookup" : "private"
        }), lookup ? String(BigInt(seed) * 2n) : "1")
      }
      return {
        attemptId: fault === "native attempt" ? attemptId : continuationId,
        result: fault === "result" ? {} : null,
        transaction: {async submit(submitOptions) {
          effects.push("submit")
          if (transaction) return transaction(submitOptions)
          if (fault === "receipt attempt") return {...continuationReceipt, attemptId}
          if (fault === "receipt contract") return {...continuationReceipt, contractAddress: "0".repeat(64)}
          return continuationReceipt
        }},
        close() {
          effects.push("close attempt")
          if (fault === "callback attempt with attempt close failure") throw Error("close failed")
        }
      }
    }
  }
}
{
  const effects = []
  const worker = continuationWorker(effects)
  Object.defineProperty(worker, "openDeployment", {get: unexpected})
  assert.deepEqual(await runContinuation(worker, continuationId), {receipt: continuationReceipt, calls: witnessNames})
  assert.deepEqual(effects, ["open call", "submit", "close attempt", "close worker"])
  effects.length = 0
  await assert.rejects(runContinuation(continuationWorker(effects, "binding"), continuationId), {code: "artifact_mismatch"})
  await assert.rejects(runContinuation(worker, "invalid"), {code: "invalid_value"})
  assert.deepEqual(effects, [])
}
for (const fault of ["order", "missing callback", "seed", "duplicate ID", "overflow ID", "callback attempt",
  "callback attempt with close failure", "callback attempt with attempt close failure", "native attempt", "result"]) {
  const effects = []
  await assert.rejects(runContinuation(continuationWorker(effects, fault), continuationId), error =>
    error.code === "invalid_reply" &&
    error.cause === (fault.endsWith("close failure") ? "close_failed" : undefined), fault)
  assert.deepEqual(effects, ["open call", "close attempt", "close worker"], fault)
}
for (const fault of ["receipt attempt", "receipt contract", "worker close"]) {
  const effects = []
  await assert.rejects(runContinuation(continuationWorker(effects, fault), continuationId),
    {code: "uncertain", attemptId: continuationId}, fault)
  assert.deepEqual(effects, ["open call", "submit", "close attempt", "close worker"], fault)
}
console.log("Shared generated continuation submits one call and checks witness and receipt identities")

{
  const effects = []
  const steps = []
  const phases = []
  const controller = new AbortController()
  const {transactionId, finalizedHeight, finalizedHash, contractStateSha256} = continuationReceipt
  const identity = {abiVersion: 1, attemptId: continuationId, transactionId, contractAddress,
    event: "Call", profile: metadata.binding.profile}
  const status = {...identity, status: "step_done", durableAcknowledged: true}
  const nativeReceipt = {transactionId, contractAddress, event: "Call",
    height: String(finalizedHeight), blockHash: finalizedHash,
    finalizedHeight: String(finalizedHeight), finalizedHash, contractStateSha256}
  const driver = {
    ...identity,
    async checkpoint(id) {
      assert.equal(id, transactionId)
      steps.push("checkpoint")
    },
    async wait() { assert.fail("unexpected continuation poll") },
    async step(command) {
      steps.push(command)
      switch (command) {
        case "prepare": return {...status, phase: "Prepared", durableAcknowledged: false}
        case "submit": return {...status, phase: "Submitted"}
        case "restore": return {...status, phase: "AwaitingCas"}
        case "observe": return {...status, phase: "AwaitingCas", receipt: nativeReceipt}
        case "commit": return {...status, phase: "Committed", receipt: nativeReceipt,
          privateCommitted: true, privateAcknowledged: true}
        default: assert.fail("unexpected continuation command: " + command)
      }
    }
  }
  const worker = continuationWorker(effects, "worker close", options => transact(driver, undefined, options))
  const stop = {
    signal: controller.signal,
    onProgress(event) {
      assert.equal(event.kind, "transaction")
      assert.equal(event.attemptId, continuationId)
      phases.push(event.phase)
      if (event.phase === "Accepted") controller.abort(Error("private progress halt"))
    }
  }
  await assert.rejects(runContinuation(worker, continuationId, stop), error =>
    error.name === "SdkError" && error.code === "uncertain" && error.message === "uncertain" &&
    error.attemptId === continuationId && error.cause === "close_failed")
  assert.deepEqual(phases, ["Prepared", "Submitted", "Accepted"])
  assert.deepEqual(steps, ["prepare", "checkpoint", "submit", "observe"])
  assert.deepEqual(effects, ["open call", "submit", "close attempt", "close worker"])
  assert.deepEqual(await transact(driver, transactionId), continuationReceipt)
  assert.deepEqual(steps.slice(4), ["restore", "observe", "commit"])
}
console.log("Shared continuation interrupts after durable acceptance and recovers without resubmitting")


for (const prepareBeforeDeploy of [true, false]) {
  for (const fault of ["attempt", "duplicate", "overflow", "numeric", "seed", "skipped", "cause", "detail", "diagnostic", "name", "success", "reuse", "reuse-cancel"]) {
    const expected = fault.startsWith("reuse") ? /reused witness attempt/
      : ["cause", "detail", "diagnostic", "name", "success"].includes(fault) ? /unexpected witness refusal/
      : /uncorrelated witness refusal/
    await assert.rejects(replay({prepareBeforeDeploy, dropAck: true, fault}), expected, fault)
  }
}
console.log("Shared generated submit rejects crossed requests, exposed errors and false witness success")

for (const prepareBeforeDeploy of [true, false]) {
  for (const fault of ["cancel-attempt", "cancel-early", "cancel-progress", "cancel-identity", "cancel-diagnostic", "cancel-success"]) {
    const expected = ["cancel-attempt", "cancel-early", "cancel-progress"].includes(fault)
      ? /invalid witness cancellation schedule/ : /unexpected witness cancellation/
    await assert.rejects(replay({prepareBeforeDeploy, dropAck: false, fault}), expected, fault)
  }
}
console.log("Shared generated submit checks pending lookup cancellation before refusal and retry")

// A lost acknowledgement is the only failure the app treats as recoverable.
for (const prepareBeforeDeploy of [true, false]) {
  for (const [code, duringProof] of [
    ["signing_refused", false], ["cancelled", false],
    ["invalid_reply", true], ["artifact_mismatch", true]
  ]) {
    const failure = Object.assign(new Error(code), {code, attemptId})
    const phases = []
    const prover = {
      async prove() {
        phases.push("prove")
        if (duringProof) throw failure
        return {intentSha256: "9".repeat(64), publicIntent: Uint8Array.of(1), result: null}
      }
    }
    await assert.rejects(runFresh(async prepare => {
      if (prepareBeforeDeploy) await prepare(prover)
      return {
        async deploy() {
          phases.push("deploy")
          return deployment
        },
        async submit(input) {
          if (!prepareBeforeDeploy) await prover.prove(input)
          phases.push("submit")
          throw failure
        }
      }
    }, attemptId, true), error => error === failure)
    const expected = prepareBeforeDeploy ? ["prove", "deploy", "submit"] : ["deploy", "prove", "submit"]
    assert.deepEqual(phases, duringProof ? expected.slice(0, expected.indexOf("prove") + 1) : expected)
  }
}
console.log("Shared app propagates wallet and proof refusals under both schedules")

// Model the native statuses at the SDK boundary. The stale observation fails
// before private commit, and the retry observes the original inclusion at a later head.
const profile = "midnight-ledger-10-zkir-4.0.0-rc.2"
const event = "Call"
const commands = []
const cellReads = []
let rejectsStaleRevision = false
let head = {finalizedHeight: "8", finalizedHash: receipt.finalizedHash}
const source = {
  attemptId, transactionId, contractAddress, planSha256,
  async recover(id) {
    assert.equal(id, transactionId)
    return transact({
      attemptId, contractAddress, event, profile,
      async checkpoint() { assert.fail("recovery checkpointed a second submission") },
      async wait() { assert.fail("unexpected recovery poll") },
      async step(command) {
        commands.push(command)
        const identity = {abiVersion: 1, attemptId, transactionId, contractAddress, event, profile}
        const status = {...identity, status: "step_done", durableAcknowledged: true}
        const nativeReceipt = {transactionId, contractAddress, event,
          height: String(receipt.finalizedHeight), blockHash: receipt.finalizedHash,
          contractStateSha256: receipt.contractStateSha256, ...head}
        if (command === "restore") return {...status, phase: "Uncertain"}
        if (command === "observe" && rejectsStaleRevision)
          return {...identity, status: "step_error", phase: "AwaitingCas",
            error: "noctium_client_Persistence", durableAcknowledged: false}
        if (command === "observe") return {...status, phase: "AwaitingCas", receipt: nativeReceipt}
        assert.equal(command, "commit")
        return {...status, phase: "Committed", privateCommitted: true,
          privateAcknowledged: true, receipt: nativeReceipt}
      }
    }, id)
  },
  readCell(request) {
    cellReads.push(request)
    return {abiVersion: 1, kind: "cell", value: "14"}
  }
}

const included = await recoverClaim(source)
assert.deepEqual(included, receipt)
assert.deepEqual(commands, ["restore", "observe", "commit"])
assert.equal(cellReads.length, 1)

rejectsStaleRevision = true
head = {finalizedHeight: "9", finalizedHash: "b".repeat(64)}
await assert.rejects(recoverClaim(source), {code: "uncertain", attemptId})
assert.deepEqual(commands.slice(3), ["restore", "observe"])
assert.equal(cellReads.length, 1)

rejectsStaleRevision = false
head = {finalizedHeight: "10", finalizedHash: "c".repeat(64)}
assert.deepEqual(await recoverClaim(source), included)
assert.deepEqual(commands.slice(5), ["restore", "observe", "commit"])
const expectedCell = {abiVersion: 1, name: "total", keys: [], planSha256,
  stateSha256: receipt.contractStateSha256}
assert.deepEqual(cellReads, [expectedCell, expectedCell])
console.log("Shared recovery retains inclusion after a stale revision and later finalized head")
