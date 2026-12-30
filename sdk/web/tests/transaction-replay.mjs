import init, {AuthenticatedWitness, BrowserClient, BrowserContractTarget} from "./noctium_witness.js"
import {chainParameters, Journal, providerReply} from "./browser-localnet.js"
import {browserAttempt, proveTransaction, witnessInterrupted} from "./transaction.mjs"
import {binding} from "./TypedWitness.ScalarWitness.claim.js"
import {openRecoveryHost, recoverClaim} from "./recover.js"
import {openTransactionHost, protocolVersions, runContinuation, runFresh} from "./app.js"
import {changedParameters, scalarFixture, planSha256, receiptIdentity} from "./scalar-fixture.mjs"

const encode = value => new TextEncoder().encode(JSON.stringify(value))
const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
const hex = bytes => Array.from(bytes, value => value.toString(16).padStart(2, "0")).join("")
const id = () => hex(crypto.getRandomValues(new Uint8Array(32)))
function check(ok, message) { if (!ok) throw Error(message) }
async function asset(path) {
  const response = await fetch(path)
  check(response.ok, "missing asset")
  return new Uint8Array(await response.arrayBuffer())
}
// Never forward provider errors or assertion details to the page or result server.
let failure = "browser_setup_failed"

// Retain only the public fields needed to look up the finalized extrinsic.
function finalityReceipt(raw, expectedEvent) {
  const {event, transactionId, contractAddress, height, blockHash, finalizedHeight,
    finalizedHash, extrinsicHash, extrinsicIndex, contractStateSha256} = raw
  check(raw.outcome === undefined && event === expectedEvent, "wrong finality event")
  for (const field of [transactionId, contractAddress, blockHash, finalizedHash, extrinsicHash, contractStateSha256])
    check(typeof field === "string" && /^[0-9a-f]{64}$/.test(field), "invalid finality digest")
  for (const value of [height, finalizedHeight])
    check(typeof value === "string" && /^[1-9][0-9]{0,19}$/.test(value) && BigInt(value) < 1n << 64n,
      "invalid finality height")
  check(Number.isInteger(extrinsicIndex) && extrinsicIndex >= 0 && extrinsicIndex < 2 ** 32 &&
    BigInt(height) <= BigInt(finalizedHeight) && (height === finalizedHeight) === (blockHash === finalizedHash),
    "invalid finalized inclusion")
  return {event, transactionId, contractAddress, height, blockHash, finalizedHeight,
    finalizedHash, extrinsicHash, extrinsicIndex, contractStateSha256}
}

function confirmedFinality(raw, event, receipt) {
  const row = finalityReceipt(raw, event)
  // The SDK names the inclusion block, even if Rust observed a later finalized head.
  check(row.transactionId === receipt.transactionId && row.contractAddress === receipt.contractAddress &&
    BigInt(row.height) === receipt.finalizedHeight && row.blockHash === receipt.finalizedHash &&
    row.contractStateSha256 === receipt.contractStateSha256, "changed finalized inclusion")
  return row
}

// Compare every raw receipt field, including the extrinsic index and hash.
// Only the observed finalized head is allowed to advance between recoveries.
function checkReobservation(previous, current, receipt) {
  confirmedFinality(current, "Call", receipt)
  const {finalizedHeight, finalizedHash, ...inclusion} = previous
  const {finalizedHeight: later, finalizedHash: laterHash, ...retry} = current
  check(Object.keys(retry).length === Object.keys(inclusion).length &&
    Object.entries(inclusion).every(([key, value]) => Object.hasOwn(retry, key) && retry[key] === value) &&
    BigInt(later) >= BigInt(finalizedHeight) && (later === finalizedHeight) === (laterHash === finalizedHash),
    "changed retry inclusion or finalized head")
}

async function loadDeployment(journal, record) {
  const deployment = finalityReceipt(record.deployment, "Deploy")
  const saved = await journal.read("deployment")
  saved?.context.fill(0)
  check(Object.keys(record.deployment).length === Object.keys(deployment).length &&
    saved?.event === deployment.event && saved.transactionId === deployment.transactionId &&
    saved.contractAddress === deployment.contractAddress && record.contractAddress === deployment.contractAddress &&
    record.event === "Call" && record.transactionId !== deployment.transactionId, "crossed deployment")
  return {deployment, deploymentAttemptId: saved.attemptId}
}

async function restoreRetainedTarget(descriptor, journal, checkpoint, config) {
  const {manifest, payloads, trustedManifestSha256, ttl} = config
  const targetDescriptor = encode({abiVersion: 1, profile: binding.profile, ttl,
    operations: [{trustedManifestSha256}]})
  const initial = encode({state: config.state})
  let loads = 0
  try {
    const target = await BrowserContractTarget.restoreDeployment(targetDescriptor, [manifest], [payloads],
      initial, descriptor, encode(checkpoint), async attemptId => {
        check(++loads === 1 && attemptId === checkpoint.attemptId, "crossed deployment journal load")
        const key = new TextEncoder().encode(attemptId)
        try { return encode(await journal.reply({operation: "journal.load.v1"}, key)) }
        finally { key.fill(0) }
      })
    try {
      check(loads === 1 && target.contractAddress() === checkpoint.contractAddress, "restored the wrong deployment")
      let duplicate
      const setup = deploymentSetup(id())
      try { duplicate = target.startDeployment(binding.entrypoint, descriptor, setup) }
      catch (error) { check(error === 3, "unexpected duplicate deployment response") }
      finally { setup.fill(0) }
      if (duplicate) {
        duplicate.free()
        throw Error("restored target allowed a duplicate deployment")
      }
      return target
    } catch (error) {
      target.free()
      throw error
    }
  } finally { initial.fill(0) }
}

function checkStateUnavailable(client) {
  let state
  try { state = client.takeState() }
  catch (error) {
    check(error === 3, "unexpected recovered state response")
    return
  }
  state?.free()
  throw Error("recovered state escaped its admission gate")
}

// A genuine journal reply still needs to match the saved CALL identity and event.
async function rejectCrossedRecovery(target, descriptor, journal, attemptId, transactionId, context) {
  const client = target.recoverClient(transactionId, descriptor, context)
  try {
    const request = decode(client.request())
    check(request.operation === "journal.load.v1", "missing crossed recovery load")
    const key = client.privateRequest()
    let status
    try {
      check(new TextDecoder().decode(key) === attemptId, "wrong crossed recovery key")
      const wire = encode(await journal.reply(request, key))
      try { status = decode(client.complete(request.requestId, wire)) }
      finally { wire.fill(0) }
    } finally { key.fill(0) }
    check(status.status === "step_error" && status.error === "noctium_client_Identity" &&
      !Object.hasOwn(status, "transactionId") && !Object.hasOwn(status, "phase") && client.request().length === 0,
      "crossed record installed an attempt")
    checkStateUnavailable(client)
    for (const command of ["observe", "commit"]) {
      let rejected = false
      try { client.command(command) }
      catch (error) { rejected = error === 3 }
      check(rejected && client.request().length === 0, "crossed record requested a follow-up operation")
    }
  } finally { client.free() }
}

async function committedAttempts(journal, attemptIds) {
  const attempts = []
  for (const attemptId of attemptIds) {
    const stored = await journal.read("attempt/" + attemptId)
    try {
      const cas = await journal.read("cas/" + attemptId)
      check(stored?.phase === "Committed" && cas?.committed === true, "missing committed journal entry")
      check(hex(new Uint8Array(await crypto.subtle.digest("SHA-256", stored.bytes))) === stored.digest,
        "changed committed journal bytes")
      attempts.push({revision: String(stored.revision), digest: stored.digest, body: stored.body, cas})
    } finally { stored?.bytes.fill(0) }
  }
  return attempts
}

async function committedJournal(journal, attemptIds, namespace, revision = 1n, total = "14") {
  const attempts = await committedAttempts(journal, attemptIds)
  const state = await journal.read("state/" + namespace)
  check(state?.revision === revision && state.values["cache/last"]?.value === total, "missing recovered private state")
  return JSON.stringify({attempts, revision: String(state.revision), values: state.values, counts: journal.casCounts})
}

async function cancelRecoveredWitness(target, client, config, journal, attemptId) {
  const invocation = {...config, chainParameters: await chainParameters(),
    hostContext: {...config.hostContext, attemptId, baseRevision: "r1"}}
  const state = client.takeState()
  let witness, cancelled
  try {
    checkStateUnavailable(client)
    witness = beginRetainedWitness(target, state, invocation, {public: {expected: "14"}, private: {seed: "7"}})
    const status = decode(witness.advanceTransaction())
    check(status.status === "need_host" && status.request?.attemptId === attemptId &&
      status.request.operation === "private_state.read.v1" && status.request.capability === "private" &&
      status.request.name === "cache", "recovered state did not reach the selected witness")
    cancelled = witness.cancelToState()
    check(cancelled, "cancellation lost the recovered state")
    check(!await journal.read("attempt/" + attemptId) && !await journal.read("cas/" + attemptId),
      "cancelled continuation changed the journal")
    const restored = cancelled
    cancelled = undefined
    return restored
  } finally {
    try { cancelled?.free() }
    finally {
      try { witness?.free() }
      finally { state.free() }
    }
  }
}

function observeStagedReads(witness, namespace) {
  return {
    advanceTransaction: () => witness.advanceTransaction(),
    privateRequest() {
      const bytes = witness.privateRequest()
      try {
        const request = decode(bytes)
        if (request.name === "cache") {
          const writes = request.invocationWrites
          check(request.namespace === namespace && Object.keys(writes).length === 1 &&
            writes["cache/last"]?.value === "1", "wrong follow-up staged cache value")
        }
        return bytes
      } catch (error) {
        bytes.fill(0)
        throw error
      }
    },
    resume: bytes => witness.resume(bytes),
    prepareProof: () => witness.prepareProof(),
    cancelToState: () => witness.cancelToState(),
    free: () => witness.free()
  }
}

async function checkTransactionCheckpoint(journal, key, record) {
  const {context, ...identity} = record
  const {context: savedContext, ...savedIdentity} = await journal.read(key) ?? {}
  try {
    check(JSON.stringify(savedIdentity) === JSON.stringify(identity) && savedContext instanceof Uint8Array &&
      savedContext.length === context.length && savedContext.every((byte, index) => byte === context[index]),
      "changed transaction checkpoint")
  } finally {
    if (savedContext instanceof Uint8Array) savedContext.fill(0)
  }
}

async function saveFollowupCheckpoint(journal, record) {
  check(record.context instanceof Uint8Array && record.context.length > 0, "missing follow-up recovery context")
  await journal.saveTransaction("followup", record)
  await checkTransactionCheckpoint(journal, "followup", record)
}

async function followupRecord(journal, attemptId, transactionId, phase) {
  const row = await journal.read("attempt/" + attemptId)
  try {
    check(row?.phase === phase && hex(new Uint8Array(await crypto.subtle.digest("SHA-256", row.bytes))) === row.digest,
      "wrong follow-up journal row")
    const stored = decode(row.bytes)
    check(stored.phase === phase && stored.identity.attemptId === attemptId &&
      stored.identity.transactionId === transactionId && stored.identity.baseRevision === "r1" &&
      (phase !== "Accepted" || stored.cas === null), "crossed follow-up journal identity")
    return row
  } catch (error) {
    row?.bytes.fill(0)
    throw error
  }
}

async function runRecoveredFollowup({target, client, config, descriptor, journal, plan,
  deployment, call: previousCall, attemptIds, beforeContinuation, dropAck}) {
  const cancelledAttempt = id(), attemptId = id()
  check(new Set([...attemptIds, cancelledAttempt, attemptId]).size === attemptIds.length + 2,
    "reused continuation identity")
  const {namespace} = config.hostContext
  const stateKey = "state/" + namespace
  const contractAddress = target.contractAddress()
  const invocation = {...config, chainParameters: await chainParameters(),
    hostContext: {...config.hostContext, attemptId, baseRevision: "r1"}}
  let state = await cancelRecoveredWitness(target, client, config, journal, cancelledAttempt)
  let followupReceipt, activeCall, transactionId, broadcasts = 0
  const progress = dropAck ? heldProgress("Accepted", attemptId, () => decode(activeCall.status())) : undefined
  function close() {
    try { state?.free() }
    finally { state = undefined }
  }
  try {
    check(await committedJournal(journal, attemptIds, namespace) === beforeContinuation,
      "cancelled continuation changed durable state")
    const originalAttempts = await committedAttempts(journal, attemptIds)
    const {created, cached} = journal.casCounts
    check(contractAddress === previousCall.contractAddress && !await journal.read("attempt/" + attemptId) &&
      !await journal.read("cas/" + attemptId), "crossed follow-up identity")
    const operation = runContinuation({
      metadata: {...protocolVersions, binding, contractAddress},
      close,
      async openCall(input, {signal} = {}) {
        check(state && input.public.expected === "18" && input.private.seed === "9", "wrong follow-up input")
        const witness = beginRetainedWitness(target, state, invocation, input)
        close()
        const proved = await stageRetainedCall(observeStagedReads(witness, namespace), invocation, input,
          signal, restored => { state = restored })
        return openProvedCall(proved, descriptor, signal, async call => {
          activeCall = call
          const attempt = browserAttempt({client: call, event: "Call", attemptId, contractAddress,
            profile: binding.profile, intentSha256: proved.intentSha256(), ...action("Call", descriptor), provider(operation, ...args) {
              if (operation === "chain.submit.v1") check(transactionId && ++broadcasts === 1, "repeated follow-up broadcast")
              return providerReply(operation, ...args)
            },
            approve: async request => ["funding.native.v1", "approval.sign.v1"].includes(request.operation),
            async checkpoint(record) {
              check(!transactionId && record.attemptId === attemptId && record.contractAddress === contractAddress &&
                record.event === "Call" && record.transactionId !== previousCall.transactionId &&
                record.transactionId !== deployment.transactionId, "crossed follow-up transaction checkpoint")
              await saveFollowupCheckpoint(journal, record)
              transactionId = record.transactionId
            },
            journal: {async reply(request, bytes) {
              if (request.operation === casOperation) {
                check(!dropAck, "follow-up CAS preceded restart")
                const previous = await journal.read(stateKey)
                check(previous?.revision === 1n && previous.values["cache/last"]?.value === "14",
                  "wrong private state before follow-up CAS")
              }
              return journal.reply(request, bytes)
            }}})
          return {
            attemptId, result: null,
            transaction: {async submit(options) {
              const receipt = await attempt.submit(options)
              const status = decode(call.status())
              const finalized = confirmedFinality(status.receipt, "Call", receipt)
              check(status.phase === "Committed" && status.privateRevision === "r2" && status.privateCommitted &&
                status.privateAcknowledged && status.durableAcknowledged && receipt.attemptId === attemptId &&
                finalized.contractAddress === contractAddress && finalized.transactionId === transactionId &&
                BigInt(finalized.height) > BigInt(previousCall.height), "wrong follow-up finalized call")
              const cell = decode(call.receiptCell(encode({abiVersion: protocolVersions.abiVersion,
                name: "total", keys: [], planSha256, stateSha256: finalized.contractStateSha256}), plan))
              check(cell.kind === "cell" && cell.abiVersion === protocolVersions.abiVersion && cell.value === "18",
                "wrong follow-up public total")
              followupReceipt = finalized
              return receipt
            }},
            close() {
              try { call.free() }
              finally { proved.free() }
            }
          }
        })
      }
    }, attemptId, progress?.options)
    if (progress) {
      const status = await progress.interrupted(operation)
      followupReceipt = finalityReceipt(status.receipt, "Call")
      check(status.status === "step_done" && status.attemptId === attemptId && status.transactionId === transactionId &&
        status.durableAcknowledged === true && status.privateCommitted === undefined &&
        status.privateAcknowledged === undefined && followupReceipt.transactionId === transactionId &&
        followupReceipt.contractAddress === contractAddress && BigInt(followupReceipt.height) > BigInt(previousCall.height),
        "follow-up did not stop at durable acceptance")
      const accepted = await followupRecord(journal, attemptId, transactionId, "Accepted")
      accepted.bytes.fill(0)
      check(await committedJournal(journal, attemptIds, namespace) === beforeContinuation &&
        !await journal.read("cas/" + attemptId), "follow-up changed private state before restart")
    } else {
      await operation
      const [{cas}] = await committedAttempts(journal, [attemptId])
      const current = await journal.read(stateKey)
      check(followupReceipt && current?.revision === 2n && current.values["cache/last"]?.value === "18" &&
        cas.revision === "r2" && cas.identity.baseRevision === "r1" && cas.identity.attemptId === attemptId &&
        cas.identity.transactionId === followupReceipt.transactionId && journal.casCounts.created === created + 1 &&
        journal.casCounts.cached === cached, "wrong follow-up private commit")
    }
    check(broadcasts === 1, "follow-up did not broadcast exactly once")
    check(JSON.stringify(await committedAttempts(journal, attemptIds)) === JSON.stringify(originalAttempts) &&
      !await journal.read("attempt/" + cancelledAttempt) && !await journal.read("cas/" + cancelledAttempt),
      "follow-up changed an earlier attempt")
    return {attemptId, receipt: followupReceipt}
  } finally {
    progress?.close()
    close()
  }
}

async function recoverFollowupAttempt({target, descriptor, checkpoint, journal, plan, pending}) {
  const {attemptId, transactionId, contractAddress, event, context} = checkpoint
  const row = await followupRecord(journal, attemptId, transactionId, pending ? "Accepted" : "Committed")
  const identity = {attemptId, transactionId, contractAddress, planSha256}
  // Observation and commit both confirm the existing Accepted row before CAS.
  const writes = pending ? ["retain", "retain", "cas", "commit"] : ["retain"]
  const expectedRevision = String(row.revision)
  let loads = 0, observations = 0, writeRequests = 0, cas
  let opened, handle
  try {
    opened = openRecoveryHost({
      metadata: {...protocolVersions, binding, contractAddress},
      attemptId,
      async openRecovery() {
        const client = handle = target.recoverClient(transactionId, descriptor, context)
        try {
          checkStateUnavailable(client)
          const attempt = browserAttempt({client, ...identity, event, profile: binding.profile,
            approve() { throw Error("unexpected follow-up approval") },
            checkpoint() { throw Error("unexpected follow-up checkpoint") },
            provider(operation, ...args) {
              ++observations
              return observeOnly(operation, ...args)
            },
            journal: {async reply(request, bytes) {
              if (request.operation === "journal.load.v1") {
                check(++loads === 1 && new TextDecoder().decode(bytes) === attemptId, "crossed follow-up journal load")
                return journal.reply(request, bytes)
              }
              const step = writes[writeRequests++]
              check(step && loads === 1 && observations > 0 &&
                request.operation === (step === "cas" ? casOperation : "journal.persist.v1"),
                "wrong follow-up recovery write order")
              if (step !== "cas") check(request.expectedRevision === expectedRevision &&
                request.immutableDigest === row.body, "changed follow-up predecessor")
              if (step === "commit") {
                const {phase, cas: nextCas, ...nextBody} = decode(bytes)
                const {phase: acceptedPhase, cas: acceptedCas, ...acceptedBody} = decode(row.bytes)
                check(phase === "Committed" && acceptedPhase === "Accepted" && acceptedCas === null &&
                  JSON.stringify(nextBody) === JSON.stringify(acceptedBody) &&
                  JSON.stringify(nextCas.identity) === JSON.stringify(cas.identity) &&
                  nextCas.committed === true && nextCas.revision === "r2", "crossed follow-up terminal record")
              } else {
                check(bytes.length === row.bytes.length && bytes.every((byte, i) => byte === row.bytes[i]),
                  "follow-up recovery tried to change the journal")
              }
              const reply = await journal.reply(request, bytes)
              if (step === "cas") {
                check(reply.kind === "cas" && reply.committed === true && reply.revision === "r2" &&
                  reply.identity.baseRevision === "r1" && reply.identity.attemptId === attemptId &&
                  reply.identity.transactionId === transactionId, "crossed follow-up recovery CAS")
                cas = reply
              }
              return reply
            }}})
          return {identity, transaction: {recover: attempt.recover},
            readCell: request => decode(client.receiptCell(encode(request), plan)), close() { client.free() }}
        } catch (error) {
          client.free()
          throw error
        }
      },
      close() {}
    })
    const {client} = await import("./TypedWitness.ScalarWitness.claim.js")
    const app = client(opened.host, ["recover", "read"], opened.transport)
    const receipt = await app.recover(attemptId)
    const status = decode(handle.status())
    check(loads === 1 && observations > 0 && writeRequests === writes.length && status.phase === "Committed" &&
      status.attemptId === attemptId && status.transactionId === transactionId && status.privateRevision === "r2" &&
      status.privateCommitted && status.privateAcknowledged && status.durableAcknowledged, "wrong follow-up recovery")
    const observed = confirmedFinality(status.receipt, "Call", receipt)
    check((await app.read()).total === 18n, "wrong recovered follow-up total")
    const committed = await followupRecord(journal, attemptId, transactionId, "Committed")
    try {
      check(committed.revision === row.revision + (pending ? 1n : 0n) && committed.body === row.body &&
        (pending || committed.digest === row.digest), "wrong follow-up journal revision")
    } finally { committed.bytes.fill(0) }
    return {passed: true, receipt, observed}
  } finally {
    try { await opened?.close() }
    finally { row.bytes.fill(0) }
  }
}

// Recovery must refuse another transaction ID and an unknown attempt without changing the
// journal. A call proved against an older state must stop before it asks for funding.
async function checkRefusedAttempts({target, descriptor, journal, record, deployment, config, durable}) {
  const {attemptId, transactionId, contractAddress, event, context} = record
  const common = {profile: binding.profile, contractAddress, event,
    approve() { throw Error("refused attempt asked for approval") },
    checkpoint() { throw Error("refused attempt reached a checkpoint") }}
  const before = await durable()
  async function refuse(store, claimed, code, nativeError) {
    const client = BrowserClient.recover(descriptor, context, claimed)
    try {
      const attempt = browserAttempt({...common, client, attemptId, journal: store,
        provider() { throw Error("refused recovery asked the provider") }})
      await attempt.recover(claimed).then(() => check(false, "refused recovery returned a receipt"),
        error => check(error.code === code && error.attemptId === attemptId, "wrong refused recovery"))
      const status = decode(client.status())
      check(status.status === "step_error" && status.error === nativeError && !status.receipt &&
        !client.request().length, "wrong refused recovery status")
    } finally { client.free() }
    check(await durable() === before, "refused recovery changed the journal")
  }
  failure = "browser_crossed_id_failed"
  for (const crossed of [deployment.transactionId, id()])
    await refuse(journal, crossed, "uncertain", "noctium_client_Identity")

  failure = "browser_no_record_failed"
  const emptyId = id().slice(32)
  const empty = await Journal.open(emptyId)
  try {
    await refuse(empty, transactionId, "no_record", "noctium_client_NoRecord")
    check(!await empty.read("attempt/" + attemptId), "refused recovery wrote a record")
  } finally {
    empty.close()
    indexedDB.deleteDatabase("noctium-localnet-" + emptyId)
  }

  async function refuseCall(parameters, code) {
    const recovering = failure
    failure = "browser_recovery_failed"
    let first, state
    try {
      first = target.recoverClient(transactionId, descriptor, context)
      await browserAttempt({...common, client: first, attemptId, journal, provider: observeOnly}).recover(transactionId)
      state = first.takeState()
      failure = recovering
      const lateId = id(), operations = []
      const invocation = {...config, chainParameters: parameters,
        hostContext: {...config.hostContext, attemptId: lateId, baseRevision: "r2"}}
      await runContinuation({
        metadata: {...protocolVersions, binding, contractAddress},
        close() {},
        async openCall(input, {signal} = {}) {
          const witness = beginRetainedWitness(target, state, invocation, input)
          const consumed = state
          state = undefined
          consumed.free()
          const proved = await stageRetainedCall(witness, invocation, input, signal, restored => { state = restored })
          return openProvedCall(proved, descriptor, signal, async call => ({
            attemptId: lateId, result: null,
            transaction: browserAttempt({...common, client: call, attemptId: lateId, intentSha256: proved.intentSha256(), ...action("Call", descriptor),
              provider(operation, ...args) {
                operations.push(operation)
                return providerReply(operation, ...args)
              },
              journal: {reply() { throw Error("refused call used the journal") }}}),
            close() {
              try { call.free() }
              finally { proved.free() }
            }
          }))
        }
      }, lateId).then(() => check(false, "refused call was submitted"),
        error => check(error.code === code, "wrong refused call error"))
      check(operations.join() === "chain.snapshot.v1", "refused call went past the snapshot")
      check(await durable() === before && !await journal.read("attempt/" + lateId) &&
        !await journal.read("cas/" + lateId), "refused call changed the journal")
    } finally {
      try { state?.free() }
      finally { first?.free() }
    }
  }
  const current = await chainParameters()
  failure = "browser_stale_state_failed"
  await refuseCall(current, "stale_state")

  failure = "browser_changed_parameters_failed"
  await refuseCall(changedParameters(current, "bridgeMinimum"), "chain_parameters_changed")
  await refuseCall(changedParameters(current, "feePrice"), "stale_state")
  return {crossedIdRefused: true, noRecordRefused: true, staleStateRefused: true, changedParametersRefused: true}
}

async function recoverFollowup(descriptor, journal, dropAck) {
  const previous = await journal.read("checkpoint")
  let checkpoint, target
  try {
    checkpoint = await journal.read("followup")
    const {deployment, deploymentAttemptId} = await loadDeployment(journal, previous)
    const {attemptId, transactionId, contractAddress, event, context} = checkpoint
    const originals = [deploymentAttemptId, previous.attemptId]
    const attemptIds = [...originals, attemptId]
    check(new Set(attemptIds).size === 3 && event === "Call" &&
      contractAddress === deployment.contractAddress && transactionId !== previous.transactionId &&
      transactionId !== deployment.transactionId && context instanceof Uint8Array && context.length > 0,
      "crossed follow-up checkpoint")
    const {namespace} = scalarFixture.hostContext
    const earlier = await committedAttempts(journal, originals)
    const baseline = dropAck
      ? await committedJournal(journal, originals, namespace)
      : await committedJournal(journal, attemptIds, namespace, 2n, "18")
    if (dropAck) check(!await journal.read("cas/" + attemptId), "follow-up CAS preceded recovery")
    const {created, cached} = journal.casCounts
    const manifest = await asset("./bundle/manifest.json")
    const payloads = await Promise.all(decode(manifest).entries.map(row => asset("./bundle/" + row.path)))
    const plan = await asset("./bundle/plan/entrypoint.impact.json")
    const config = {...scalarFixture, manifest, payloads, srs: await asset("./srs"), binding,
      ttl: Math.floor(Date.now() / 1000) + 1800}
    target = await restoreRetainedTarget(descriptor, journal,
      {attemptId: deploymentAttemptId, transactionId: deployment.transactionId, contractAddress}, config)
    const options = {target, descriptor, checkpoint, journal, plan}
    const result = await recoverFollowupAttempt({...options, pending: dropAck})
    const committed = await committedJournal(journal, attemptIds, namespace, 2n, "18")
    check(journal.casCounts.created === created + Number(dropAck) && journal.casCounts.cached === cached &&
      JSON.stringify(await committedAttempts(journal, originals)) === JSON.stringify(earlier),
      "follow-up recovery changed an earlier commit")
    if (dropAck) {
      const retry = await recoverFollowupAttempt({...options, pending: false})
      checkReobservation(result.observed, retry.observed, retry.receipt)
      check(receiptIdentity(retry.receipt) === receiptIdentity(result.receipt) &&
        await committedJournal(journal, attemptIds, namespace, 2n, "18") === committed,
        "follow-up reload changed the committed result")
    } else check(committed === baseline, "follow-up recovery changed durable state")
    const refusals = await checkRefusedAttempts({target, descriptor, journal, record: previous, deployment, config,
      durable: () => committedJournal(journal, attemptIds, namespace, 2n, "18")})
    failure = "browser_followup_failed"
    await checkTransactionCheckpoint(journal, "checkpoint", previous)
    await checkTransactionCheckpoint(journal, "followup", checkpoint)
    return {...result, refusals}
  } finally {
    try { target?.free() }
    finally {
      for (const bytes of [previous?.context, checkpoint?.context])
        if (bytes instanceof Uint8Array) bytes.fill(0)
    }
  }
}

const refusalFailures = ["browser_crossed_id_failed", "browser_no_record_failed", "browser_stale_state_failed",
  "browser_changed_parameters_failed"]

async function checkFollowupWorker(followup) {
  const url = new URL(location.href)
  url.searchParams.delete("resume")
  url.searchParams.set("recoverFollowup", "1")
  const worker = new Worker(url, {type: "module"})
  try {
    const result = await new Promise((resolve, reject) => {
      const failed = () => reject(Error("follow-up recovery worker failed"))
      worker.onmessage = ({data}) => resolve(data)
      worker.onerror = failed
      worker.onmessageerror = failed
    })
    if (result?.passed === false && refusalFailures.includes(result.error)) failure = result.error
    check(result?.passed === true && result.receipt?.attemptId === followup.attemptId, "crossed follow-up recovery")
    checkReobservation(followup.receipt, result.observed, result.receipt)
    const {crossedIdRefused, noRecordRefused, staleStateRefused, changedParametersRefused} = result.refusals ?? {}
    check(crossedIdRefused === true && noRecordRefused === true && staleStateRefused === true &&
      changedParametersRefused === true,
      "follow-up worker skipped a refusal")
    return {observed: result.observed, refusals: {crossedIdRefused, noRecordRefused, staleStateRefused,
      changedParametersRefused}}
  } finally { worker.terminate() }
}

// Lose the first IndexedDB acknowledgement and the later network acknowledgement
// in one call. Only Rust can request the second persist. Never retry submit here.
function lostAcknowledgements(options) {
  const {journal, attemptId} = options
  const key = "attempt/" + attemptId
  let first, transactionId, submitted, initialRequests = 0, broadcasts = 0, retried = false
  const attempt = browserAttempt({...options,
    async checkpoint(record) {
      await options.checkpoint(record)
      transactionId = record.transactionId
    },
    journal: {async reply(request, bytes) {
      if (request.operation !== "journal.persist.v1" || request.expectedRevision !== null)
        return journal.reply(request, bytes)
      ++initialRequests
      const reply = await journal.reply(request, bytes)
      const stored = await journal.read(key)
      try {
        check(broadcasts === 0 && transactionId && reply.kind === "persisted" &&
          reply.identity.attemptId === attemptId && reply.identity.transactionId === transactionId &&
          reply.revision === "1" && stored?.revision === 1n && stored.phase === "Persisted" &&
          stored.body === request.immutableDigest && stored.digest === reply.recordSha256 &&
          stored.bytes.length === bytes.length && stored.bytes.every((byte, i) => byte === bytes[i]),
          "wrong initial durable record")
        if (initialRequests === 1) {
          first = {requestId: request.requestId, body: stored.body, digest: stored.digest}
          throw Error("lost initial journal acknowledgement")
        }
        check(initialRequests === 2 && first && first.requestId !== request.requestId &&
          first.body === stored.body && first.digest === stored.digest, "wrong first-write retry")
        retried = true
        return reply
      } finally { stored?.bytes.fill(0) }
    }},
    async provider(operation, ...args) {
      if (operation === "chain.submit.v1") {
        ++broadcasts
        const stored = await journal.read(key)
        stored?.bytes.fill(0)
        check(retried && initialRequests === 2 && broadcasts === 1 &&
          stored?.phase === "Submitted" && stored.revision === 2n &&
          !await journal.read("cas/" + attemptId) && !await journal.read("state/noctium"),
          "broadcast before durable retry or repeated broadcast")
        // Retain the genuine IndexedDB load response only in this private test journal.
        submitted = await journal.reply({operation: "journal.load.v1"}, new TextEncoder().encode(attemptId))
        check(submitted.kind === "loaded" && submitted.revision === "2", "wrong predecessor")
        const reply = await options.provider(operation, ...args)
        check(reply.kind === "submitted" && reply.status === "broadcast", "missing broadcast")
        // The node has the transaction. Rust learns only that its host failed.
        return {kind: "failure"}
      }
      return options.provider(operation, ...args)
    }
  })
  return {
    async submit(options) {
      try { return await attempt.submit(options) }
      finally {
        const stored = await journal.read(key)
        stored?.bytes.fill(0)
        check(retried && initialRequests === 2 && broadcasts === 1 &&
          stored?.phase === "Uncertain" && stored.revision === 3n &&
          !await journal.read("cas/" + attemptId), "wrong durable uncertainty")
        await journal.saveTransaction("initialRetry", {attemptId, transactionId, submitted})
      }
    }
  }
}

// The owner's decision covers the network and fee limit fixed by the client descriptor.
function action(event, descriptor) {
  const {networkId, maxDust} = decode(descriptor).policy
  return {entrypoint: event === "Call" ? binding.entrypoint : null, networkId, maxDust}
}

function deploymentSetup(attemptId) {
  return encode({hostContext: {
    protocolVersion: 1, namespace: "deployment", baseRevision: "r0", attemptId,
    capabilities: [{id: "setup", namespace: "deployment", keyPrefix: "cache/",
      operations: ["private_state.compare_exchange.v1"]}],
    operations: [], providers: [], commitCapability: "setup"
  }, stages: []})
}

function deploymentClient(proved, descriptor, attemptId) {
  const setup = deploymentSetup(attemptId)
  try { return proved.startDeploymentClient(descriptor, setup) }
  finally { setup.fill(0) }
}

// Keep the WASM request intact. Cross one expected identity at a time and
// require a real pending funding request before counting a rejection.
async function crossedApprovals(options) {
  const {client, attemptId, contractAddress, journal} = options
  const different = hex => (hex[0] === "0" ? "1" : "0") + hex.slice(1)
  const refused = new Set()
  for (const wrong of [{attemptId: different(attemptId)}, {event: "Call", entrypoint: binding.entrypoint},
    {contractAddress: different(contractAddress)}, {networkId: options.networkId + "x"},
    {maxDust: options.maxDust + "0"}, {intentSha256: undefined}, {intentSha256: different(options.intentSha256)}]) {
    const code = !("intentSha256" in wrong) ? "invalid_reply" :
      wrong.intentSha256 ? "intent_sha256_mismatch" : "missing_intent_sha256"
    let pending = 0, approvals = 0, snapshots = 0, privateReads = 0
    const guarded = browserAttempt({...options, ...wrong,
      client: {
        command: command => client.command(command),
        poll: () => client.poll(),
        request() {
          const bytes = client.request()
          if (bytes.length) {
            const req = decode(bytes)
            if (req.operation === "funding.native.v1") {
              check(!refused.has(req.requestId) && req.attemptId === attemptId && req.event === "Deploy" &&
                req.contractAddress === contractAddress && req.hasPrivateArguments, "wrong pending identity")
              refused.add(req.requestId)
              ++pending
            }
          }
          return bytes
        },
        complete: (...args) => client.complete(...args),
        privateRequest() { ++privateReads; throw Error("private request before approval") },
        transactionRequest: () => client.transactionRequest()
      },
      async approve() { ++approvals; return false },
      async provider(operation, ...args) {
        check(operation === "chain.snapshot.v1", "unexpected wallet effect")
        ++snapshots
        return providerReply(operation, ...args)
      }
    })
    await guarded.submit().then(() => check(false, "accepted crossed approval"),
      error => check(error.code === code, "wrong identity refusal"))
    const failed = decode(client.status())
    check(pending === 1 && snapshots === 1 && approvals === 0 && privateReads === 0 &&
      !client.request().length && failed.status === "step_error" &&
      failed.error === "noctium_client_Funding" && !failed.transactionId &&
      !await journal.read("attempt/" + attemptId), "crossed approval escaped")
  }
}

// Keep the progress callback pending until the worker checks the durable
// outcome. Abort on another turn and fail if cancellation waits on the gate.
function heldProgress(phase, attemptId, status) {
  const controller = new AbortController()
  const events = []
  let release, expire, timer, abort, snapshot
  const pending = new Promise(resolve => { release = resolve })
  const deadline = new Promise((_, reject) => { expire = reject })
  return {
    options: {
      signal: controller.signal,
      onProgress(event) {
        events.push([event.kind, event.phase, event.attemptId])
        if (event.phase !== phase || snapshot) return
        snapshot = status()
        timer = setTimeout(() => expire(Error("progress interruption timed out")), 5000)
        abort = setTimeout(() => controller.abort(), 0)
        return pending
      }
    },
    async interrupted(operation) {
      const prepared = phase === "Prepared"
      await Promise.race([operation, deadline]).then(
        () => check(false, "aborted operation succeeded"),
        error => check(prepared ? error.code === "cancelled" && error.attemptId === undefined :
          error.code === "uncertain" && error.attemptId === attemptId, "wrong progress cancellation"))
      const phases = prepared ? [phase] : phase === "Accepted" ? ["Prepared", "Submitted", phase] : ["Accepted", phase]
      check(controller.signal.aborted && snapshot?.phase === (phase === "Accepted" ? "AwaitingCas" : phase) &&
        JSON.stringify(events) === JSON.stringify(phases.map(name => ["transaction", name, attemptId])),
        "unexpected held progress")
      return snapshot
    },
    close() {
      clearTimeout(timer)
      clearTimeout(abort)
      release()
    }
  }
}

// Prove against the initial state of a contract that no deployment has retained.
function undeployedWitness(config, call) {
  const {binding, manifest, payloads, chainParameters, srs, trustedManifestSha256, proofParametersSha256,
    k, ttl, state, hostContext} = config
  const {abiVersion} = protocolVersions
  const descriptor = encode({abiVersion, profile: binding.profile, trustedManifestSha256,
    proofParametersSha256, k, ttl})
  const initial = encode({state})
  const begin = encode({abiVersion, hostContext, inputs: {...call.public, ...call.private}})
  try { return new AuthenticatedWitness(descriptor, manifest, payloads, chainParameters, srs, initial, begin) }
  finally {
    initial.fill(0)
    begin.fill(0)
  }
}

// A proved call starts only one deployment client. Use a separate proof and
// database so cancelling this attempt cannot advance the real call's journal.
async function preflight(descriptor, config) {
  const runId = crypto.randomUUID().replaceAll("-", "")
  const attemptId = id()
  let journal = await Journal.open(runId)
  let proved, client, contractAddress, checkpoints = 0, writes = 0
  const progress = heldProgress("Prepared", attemptId, () => decode(client.status()))
  const decisions = [], effects = []
  try {
    const prepared = await progress.interrupted(runFresh(async prepare => {
      await prepare({async prove(call) {
        const witness = undeployedWitness(config, call)
        try { proved = (await proveTransaction(witness, config, call)).proved }
        finally { witness.free() }
        return {intentSha256: proved.intentSha256(), publicIntent: proved.publicIntent(), result: null}
      }})
      client = deploymentClient(proved, descriptor, attemptId)
      contractAddress = decode(client.status()).contractAddress
      const options = {client, attemptId, contractAddress, event: "Deploy", profile: binding.profile, journal,
        intentSha256: proved.deploymentIntentSha256(), ...action("Deploy", descriptor)}
      await crossedApprovals(options)
      const attempt = browserAttempt({...options,
        async approve(request) {
          decisions.push(request.operation)
          return request.attemptId === attemptId
        },
        async provider(operation, ...args) {
          effects.push(operation)
          check(["chain.snapshot.v1", "funding.native.v1", "approval.sign.v1"].includes(operation),
            "unexpected broadcast")
          return providerReply(operation, ...args)
        },
        async checkpoint() { ++checkpoints; throw Error("unexpected checkpoint") },
        journal: {async reply(request, bytes) {
          ++writes
          check(request.operation === "journal.persist.v1" && request.expectedRevision === null &&
            decode(bytes).phase === "Cancelled", "unexpected cancellation operation")
          return journal.reply(request, bytes)
        }}
      })
      return {
        deploy: () => attempt.submit(progress.options),
        async submit() { throw Error("unexpected call after cancellation") }
      }
    }, config.hostContext.attemptId, false))
    const status = decode(client.status())
    check(prepared?.phase === "Prepared" && prepared.durableAcknowledged === false &&
      prepared.transactionId === status.transactionId && status.privateRevision === undefined &&
      status.attemptId === attemptId && status.contractAddress === contractAddress && status.event === "Deploy" &&
      status.status === "step_done" && status.phase === "Cancelled" && status.durableAcknowledged === true &&
      status.privateCommitted === undefined && status.privateAcknowledged === undefined && !status.receipt &&
      decisions.join() === "funding.native.v1,approval.sign.v1" &&
      effects.join() === "chain.snapshot.v1,funding.native.v1,approval.sign.v1" &&
      checkpoints === 0 && writes === 1 && !journal.casCounts.created && !journal.casCounts.cached,
      "wrong cancellation effects")
    journal.close()
    journal = await Journal.open(runId)
    const stored = await journal.read("attempt/" + attemptId)
    try {
      const record = decode(stored.bytes)
      const digest = hex(new Uint8Array(await crypto.subtle.digest("SHA-256", stored.bytes)))
      check(stored.digest === digest && stored.revision === 1n &&
        stored.phase === "Cancelled" && record.phase === "Cancelled" &&
        record.identity.attemptId === attemptId && record.identity.transactionId === prepared.transactionId &&
        record.identity.baseRevision === "r0" && record.bound.event === "Deploy" &&
        record.bound.contractAddress === contractAddress &&
        record.cas === null && !await journal.read("cas/" + attemptId) &&
        !await journal.read("state/deployment") && !await journal.read("state/noctium"),
        "wrong durable cancellation")
    } finally { stored?.bytes.fill(0) }
    return {crossedApprovalsRefused: true, preparedCancellationDurable: true, preparedProgressInterrupted: true}
  } finally {
    progress.close()
    client?.free()
    proved?.free()
    journal.close()
    await new Promise((resolve, reject) => {
      const removal = indexedDB.deleteDatabase("noctium-localnet-" + runId)
      removal.onsuccess = resolve
      removal.onerror = removal.onblocked = () => reject(Error("cannot dispose cancellation journal"))
    })
  }
}

// Funding is allowed, but the correctly matched signing refusal must leave the
// same client available for retry without a submission or durable write.
async function checkSigningRefusal(options, signal) {
  const {client, contractAddress, attemptId, journal} = options
  const stateKey = "state/" + scalarFixture.hostContext.namespace
  const before = await journal.read(stateKey)
  const decisions = [], effects = []
  let journalRequests = 0, checkpoints = 0
  const refused = browserAttempt({...options,
    async approve(request) {
      decisions.push(request.operation)
      return request.operation === "funding.native.v1"
    },
    async provider(operation, transaction, ...args) {
      effects.push(operation)
      check(transaction === undefined && (operation === "chain.snapshot.v1" ||
        operation === "funding.native.v1"), "unexpected provider effect after refusal")
      return options.provider(operation, transaction, ...args)
    },
    journal: {async reply() {
      ++journalRequests
      throw Error("unexpected journal operation after refusal")
    }},
    async checkpoint() {
      ++checkpoints
      throw Error("unexpected checkpoint after refusal")
    }
  })
  await refused.submit({signal}).then(() => check(false, "approval bypass"), error => {
    if (error.code === "cancelled" && signal?.aborted) throw error
    check(error.code === "signing_refused" && error.attemptId === undefined, "wrong refusal")
  })
  const status = decode(client.status())
  check(decisions.join() === "funding.native.v1,approval.sign.v1" &&
    effects.join() === "chain.snapshot.v1,funding.native.v1" &&
    journalRequests === 0 && checkpoints === 0 &&
    status.status === "step_error" && status.error === "noctium_client_Approval" &&
    status.contractAddress === contractAddress && status.busy === false && !client.request().length &&
    status.transactionId === undefined && status.phase === undefined &&
    status.durableAcknowledged === undefined && status.privateCommitted === undefined &&
    status.privateAcknowledged === undefined && status.privateRevision === undefined &&
    status.receipt === undefined && client.detachable(), "wrong signing refusal effects")
  const after = await journal.read(stateKey)
  check(!await journal.read("attempt/" + attemptId) && !await journal.read("cas/" + attemptId) &&
    after?.revision === before?.revision && JSON.stringify(after?.values) === JSON.stringify(before?.values),
    "refusal changed durable private state")
  return effects.filter(operation => operation === "chain.submit.v1").length
}

// Observe the real WASM invocation from the generated submit dispatcher. Count
// proof preparation at its entry point, where a failed preparation still counts.
async function checkWitnessControl(witness, config, input, journal, signal, cancelling = false) {
  const {attemptId, namespace} = config.hostContext
  const stateKey = "state/" + namespace
  const before = await journal.read(stateKey)
  const {created, cached} = journal.casCounts
  const trace = [], requestIds = new Set()
  const key = "cache/last"
  let pending
  const correlated = request => request.attemptId === attemptId && request.requestId === pending.requestId &&
    request.operation === pending.operation && request.capability === pending.capability
  const observed = {
    advanceTransaction() {
      const bytes = witness.advanceTransaction()
      const status = decode(bytes)
      trace.push(status.status === "failed" ? "failed" : "advance")
      if (status.status !== "need_host") return bytes
      check(status.request && !Object.hasOwn(status.request, "invocationWrites"), "unexpected controlled witness status")
      pending = status.request
      check(pending.attemptId === attemptId && !requestIds.has(pending.requestId), "crossed controlled request")
      requestIds.add(pending.requestId)
      return bytes
    },
    privateRequest() {
      const bytes = witness.privateRequest()
      try {
        const hidden = decode(bytes)
        const writes = hidden.invocationWrites
        check(correlated(hidden) && hidden.namespace === namespace && hidden.name === pending.name &&
          Object.keys(writes).length === 1 && writes[key]?.type === pending.schema && writes[key].value === "1",
          "missing staged control write")
        trace.push("private")
        return bytes
      } catch (error) {
        bytes.fill(0)
        throw error
      }
    },
    resume(bytes) {
      const reply = decode(bytes)
      const cache = pending.name === "cache"
      check(correlated(reply) && reply.schema === pending.schema &&
        (cache ? reply.outcome === "value" && reply.value === "1" :
          pending.name === "lookup" && reply.outcome === "error" && reply.error?.code === "provider_failed" &&
          !Object.hasOwn(reply, "value")), "unexpected controlled reply")
      const result = witness.resume(bytes)
      if (cache) check(decode(result).status === "ready", "cache reply did not resume")
      trace.push(cache ? "resume" : "refuse")
      return result
    },
    prepareProof() {
      trace.push("prepare")
      throw Error("controlled witness entered proof preparation")
    }
  }
  let outcome
  try {
    const {proved} = await proveTransaction(observed, config, {...input, async respond(name, args, request) {
      const cache = name === "cache"
      check(name === pending.name && correlated(request) &&
        (cache ? request.operation === "private_state.read.v1" && request.capability === "private" && args.key === key :
          name === "lookup" && request.operation === "noctium.lookup.v1" && request.capability === "lookup" &&
          args.seed === "7"), "crossed controlled callback")
      trace.push(name)
      return input.respond(name, args, request)
    }}, signal)
    proved.free()
  } catch (error) {
    if (error === witnessInterrupted && !cancelling) throw error
    outcome = error
  }
  const stagedLookup = "advance,private,cache,resume,advance,private,cache,resume,advance,private,lookup"
  check(cancelling ? outcome === witnessInterrupted && trace.join() === stagedLookup :
    outcome?.code === "provider_failed" && trace.join() === stagedLookup + ",refuse,failed",
    "witness went past the control or skipped callbacks")
  const state = witness.cancelToState()
  try {
    const after = await journal.read(stateKey)
    check(after?.revision === before?.revision && JSON.stringify(after?.values) === JSON.stringify(before?.values) &&
      journal.casCounts.created === created && journal.casCounts.cached === cached &&
      !await journal.read("attempt/" + attemptId) && !await journal.read("cas/" + attemptId) &&
      !await journal.read("checkpoint"), "witness control changed durable state")
    return {outcome, state}
  } catch (error) {
    state.free()
    throw error
  }
}

function beginRetainedWitness(target, state, config, input) {
  const {binding, k, ttl, proofParametersSha256, hostContext, chainParameters, srs} = config
  const descriptor = encode({abiVersion: 1, operation: binding.entrypoint, k, ttl, proofParametersSha256})
  const begin = encode({abiVersion: 1, hostContext, inputs: {...input.public, ...input.private}})
  try { return target.beginWitness(state, descriptor, chainParameters, srs, begin) }
  finally { begin.fill(0) }
}

// The late provider reply has no access to the witness or recovered state.
async function stageRetainedCall(witness, config, input, signal, restoreState, controlJournal, cancelling) {
  try {
    if (controlJournal) return await checkWitnessControl(witness, config, input, controlJournal, signal, cancelling)
    return (await proveTransaction(witness, config, input, signal)).proved
  } catch (error) {
    if (error === witnessInterrupted) restoreState(witness.cancelToState())
    throw error
  } finally { witness.free() }
}

async function openProvedCall(proved, descriptor, signal, open) {
  let call
  try {
    // Proof preparation consumed the original checkpoint. Dispose the result
    // only after proving has settled, before opening a client on abort.
    if (signal?.aborted) throw witnessInterrupted
    call = proved.startCallClient(descriptor)
    return await open(call)
  } catch (error) {
    try { call?.free() }
    finally { proved.free() }
    throw error
  }
}

async function begin(descriptor, journal, dropAck) {
  const manifest = await asset("./bundle/manifest.json")
  const payloads = await Promise.all(decode(manifest).entries.map(row => asset("./bundle/" + row.path)))
  const attemptId = id()
  const cancelledAttempt = id()
  const refusedAttempt = id()
  const deployId = id()
  check(new Set([attemptId, cancelledAttempt, refusedAttempt, deployId]).size === 4, "reused attempt")
  const config = {...scalarFixture, manifest, payloads, srs: await asset("./srs"), binding,
    ttl: Math.floor(Date.now() / 1000) + 1800, hostContext: {...scalarFixture.hostContext, attemptId}}
  failure = "browser_preflight_failed"
  const controls = dropAck ? undefined :
    await preflight(descriptor, {...config, chainParameters: await chainParameters(),
      hostContext: {...config.hostContext, attemptId: id()}})
  let target, state, opened
  try {
    failure = "browser_deployment_failed"
    const targetDescriptor = encode({abiVersion: 1, profile: binding.profile, ttl: config.ttl,
      operations: [{trustedManifestSha256: config.trustedManifestSha256}]})
    const initial = encode({state: config.state})
    try { target = new BrowserContractTarget(targetDescriptor, [manifest], [payloads], initial) }
    finally { initial.fill(0) }
    let head, submitted, declinedBroadcasts, stagedWitnessCancelled = false, stagedWitnessRefused = false, signingRefused = false
    let deployment
    const contractAddress = target.contractAddress()
    const common = {contractAddress, profile: binding.profile, journal, provider: providerReply,
      approve: async request => ["funding.native.v1", "approval.sign.v1"].includes(request.operation)}
    opened = openTransactionHost({
      metadata: {...protocolVersions, binding, contractAddress},
      close() {
        try { state?.free() }
        finally { target.free() }
      },
      async openDeployment(args) {
        check(Object.keys(args).length === 0, "unexpected constructor arguments")
        const setup = deploymentSetup(deployId)
        let deploy
        target.checkKeys(config.srs, config.k, config.proofParametersSha256)
        try { deploy = target.startDeployment(binding.entrypoint, descriptor, setup) }
        finally { setup.fill(0) }
        const attempt = browserAttempt({...common, client: deploy, event: "Deploy", attemptId: deployId,
          intentSha256: decode(deploy.status()).intentSha256, ...action("Deploy", descriptor),
          checkpoint: async record => journal.saveTransaction("deployment", record)})
        let receipt
        return {
          attemptId: deployId,
          transaction: {async submit(options) {
            receipt = await attempt.submit(options)
            return receipt
          }},
          close() {
            // The host retries a failed close, so releasing twice must be harmless.
            if (!deploy) return
            const handle = deploy
            deploy = undefined
            try {
              if (receipt) {
                const status = decode(handle.status())
                deployment = confirmedFinality(status.receipt, "Deploy", receipt)
                check(status.phase === "Committed" && status.privateAcknowledged && status.durableAcknowledged,
                  "deployment state was not committed")
                state = handle.takeState()
              }
            } finally { handle.free() }
          }
        }
      },
      async openCall(input, {signal} = {}) {
        failure = "browser_witness_failed"
        check(state && JSON.stringify(input.public) === '{"expected":"14"}', "missing state or wrong public projection")
        const cancelling = !stagedWitnessCancelled
        const refusing = !cancelling && !stagedWitnessRefused
        if (cancelling) check(signal, "missing staged cancellation signal")
        const currentAttempt = cancelling ? cancelledAttempt : refusing ? refusedAttempt : attemptId
        const invocation = {...config, chainParameters: await chainParameters(),
          hostContext: {...config.hostContext, attemptId: currentAttempt}}
        const witness = beginRetainedWitness(target, state, invocation, input)
        const consumed = state
        state = undefined
        consumed.free()
        const staged = await stageRetainedCall(witness, invocation, input, signal, restored => { state = restored },
          cancelling || refusing ? journal : undefined, cancelling)
        if (cancelling || refusing) {
          state = staged.state
          if (cancelling) stagedWitnessCancelled = true
          else {
            if (signal?.aborted) throw witnessInterrupted
            stagedWitnessRefused = true
          }
          throw staged.outcome
        }
        const proved = staged
        failure = "browser_signing_failed"
        return openProvedCall(proved, descriptor, signal, async call => {
          const options = {...common, client: call, event: "Call", attemptId, intentSha256: proved.intentSha256(), ...action("Call", descriptor),
            checkpoint: async record => journal.saveTransaction("checkpoint",
              {...record, deployment, stagedWitnessCancelled, stagedWitnessRefused, signingRefused, declinedBroadcasts})}
          declinedBroadcasts = await checkSigningRefusal(options, signal)
          signingRefused = true
          failure = "browser_submission_failed"
          const sending = dropAck ? lostAcknowledgements(options) : browserAttempt({...options,
            async provider(operation, ...args) {
              if (operation === "chain.submit.v1") {
                check(!submitted, "repeated call submission")
                submitted = await journal.read("attempt/" + attemptId)
                check(submitted?.phase === "Submitted" && submitted.revision === 2n, "missing submitted attempt")
              }
              return options.provider(operation, ...args)
            }})
          let receipt, closed = false
          return {
            attemptId, result: null,
            transaction: {async submit(options) {
              try {
                receipt = await sending.submit(options)
                return receipt
              } catch (error) {
                if (dropAck && !options?.signal?.aborted) {
                  check(decode(call.status()).phase === "Uncertain" && call.detachable(), "missing durable uncertainty")
                  check(!await journal.read("state/noctium"), "early commit")
                }
                throw error
              }
            }},
            close() {
              if (closed) return
              closed = true
              try {
                if (receipt) head = decode(call.status()).receipt.finalizedHeight
              } finally {
                try { call.free() }
                finally { proved.free() }
              }
            }
          }
        })
      }
    })
    const scenario = await runFresh(async () => opened, attemptId, dropAck,
      {attemptId: refusedAttempt, cancelledAttemptId: cancelledAttempt})
    check(stagedWitnessCancelled && stagedWitnessRefused, "missing staged witness controls")
    if (!dropAck) await journal.saveTransaction("acknowledged", {head, submitted, identity: receiptIdentity(scenario.receipt), ...controls})
    await journal.saveTransaction("callbacks", scenario.calls)
    return {restart: true}
  } finally {
    if (opened) await opened.close()
    else {
      try { state?.free() }
      finally { target?.free() }
    }
  }
}

async function observeOnly(operation, ...args) {
  check(operation === "chain.observe.v1", "unexpected recovery provider")
  return providerReply(operation, ...args)
}

const casOperation = "private_state.compare_exchange.v1"

async function reload(client, journal) {
  check(!client.detachable(), "failed command detached before reload")
  const load = decode(client.command("reload"))
  check(load.operation === "journal.load.v1", "unexpected interrupted reload")
  const key = client.privateRequest()
  try {
    const wire = encode(await journal.reply(load, key))
    try { client.complete(load.requestId, wire) } finally { wire.fill(0) }
  } finally { key.fill(0) }
  return decode(client.poll())
}

// The recovery client loaded Submitted@2 before the writer persisted Uncertain@3.
// Both phases allow Accepted. Only the stale revision should prevent persistence.
async function delayedPersist(descriptor, context, copy, recovery, transactionId, submitted, phase) {
  const {attemptId} = recovery
  const key = "attempt/" + attemptId
  const before = await copy.read(key)
  const privateBefore = await copy.read("state/noctium")
  const client = BrowserClient.recover(descriptor, context, transactionId)
  let loaded = false, rejected = false
  try {
    check(before?.phase === phase && before.revision === 3n && submitted?.kind === "loaded" &&
      submitted.revision === "2" && !await copy.read("cas/" + attemptId), "wrong delayed snapshots")
    const attempt = browserAttempt({...recovery, client, journal: {async reply(request, bytes) {
      if (request.operation === "journal.load.v1") {
        check(!loaded && new TextDecoder().decode(bytes) === attemptId, "crossed delayed load")
        loaded = true
        return submitted
      }
      check(loaded && !rejected && request.operation === "journal.persist.v1" &&
        request.expectedRevision === "2" && request.immutableDigest === before.body &&
        decode(bytes).phase === "Accepted", "wrong delayed persist")
      try { await copy.reply(request, bytes) }
      catch (error) {
        check(error.message === "Stale journal revision", "wrong persist refusal")
        rejected = true
        return {kind: "failure"}
      }
      throw Error("delayed journal write accepted")
    }}})
    await attempt.recover(transactionId).then(() => check(false, "stale journal commit"), error =>
      check(error.code === "uncertain" && error.attemptId === attemptId, "wrong delayed uncertainty"))
    const status = decode(client.status())
    check(rejected && status.status === "step_error" && status.error === "noctium_client_Persistence" &&
      status.phase === "AwaitingCas" && status.attemptId === attemptId && status.transactionId === transactionId &&
      status.durableAcknowledged === false && !status.receipt && status.privateCommitted === undefined,
      "stale write advanced recovery")
    const restored = await reload(client, copy)
    const after = await copy.read(key)
    try {
      check(restored.status === "step_done" && restored.phase === phase &&
        restored.attemptId === attemptId && restored.transactionId === transactionId &&
        restored.durableAcknowledged === true && client.detachable() &&
        after?.revision === before.revision && after.digest === before.digest &&
        after.phase === before.phase && after.body === before.body && hex(after.bytes) === hex(before.bytes) &&
        !copy.casCounts.created && !copy.casCounts.cached && !await copy.read("cas/" + attemptId) &&
        JSON.stringify((await copy.read("state/noctium")).values) === JSON.stringify(privateBefore.values) &&
        (await copy.read("state/noctium")).revision === privateBefore.revision, "stale write changed journal")
    } finally { after?.bytes.fill(0) }
  } finally {
    before?.bytes.fill(0)
    client.free()
  }
}

// Let IndexedDB finish both writes, then lose only the response to the WASM client.
async function losePrivateCommit(descriptor, context, journal, recovery, transactionId) {
  const {attemptId, contractAddress} = recovery
  const client = BrowserClient.recover(descriptor, context, transactionId)
  let applied, requests = 0
  const progress = []
  try {
    const attempt = browserAttempt({...recovery, client, journal: {async reply(request, bytes) {
      if (request.operation !== casOperation) return journal.reply(request, bytes)
      ++requests
      await journal.rejectBeforeMutation(attemptId)
      const {kind, ...cas} = await journal.reply(request, bytes)
      const retained = await journal.read("cas/" + attemptId)
      const state = await journal.read("state/noctium")
      const stored = await journal.read("attempt/" + attemptId)
      try {
        const accepted = decode(stored.bytes)
        check(kind === "cas" && cas.committed === true && cas.revision === "r1" &&
          cas.identity.attemptId === attemptId && cas.identity.transactionId === transactionId &&
          cas.identity.baseRevision === "r0" && JSON.stringify(cas.identity) === JSON.stringify(accepted.identity) &&
          JSON.stringify(retained) === JSON.stringify(cas) && state?.revision === 1n &&
          state.values["cache/last"]?.value === "14" && stored.phase === "Accepted" &&
          accepted.cas === null && stored.bytes.length === bytes.length &&
          stored.bytes.every((value, i) => value === bytes[i]), "wrong durable CAS before interruption")
        applied = {cas, revision: stored.revision, digest: stored.digest, values: JSON.stringify(state.values)}
        throw Error("lost private journal response")
      } finally { stored?.bytes.fill(0) }
    }}})
    await attempt.recover(transactionId, {onProgress: ({phase}) => progress.push(phase)}).then(
      () => check(false, "lost private commit returned success"),
      error => check(error.code === "uncertain" && error.attemptId === attemptId, "wrong private uncertainty"))
    const status = decode(client.status())
    const stored = await journal.read("attempt/" + attemptId)
    stored?.bytes.fill(0)
    check(applied && requests === 1 && journal.casCounts.created === 1 && journal.casCounts.cached === 0 &&
      progress.length === 1 && progress[0] === "Accepted" && status.status === "step_error" &&
      status.error === "noctium_client_Persistence" && status.attemptId === attemptId &&
      status.transactionId === transactionId && status.phase === "AwaitingCas" &&
      status.durableAcknowledged === false &&
      status.privateCommitted === undefined && status.privateAcknowledged === undefined &&
      stored?.phase === "Accepted" && stored.revision === applied.revision && stored.digest === applied.digest,
      "private acknowledgement escaped before recovery")
    const receipt = status.receipt
    check(receipt.event === "Call" && receipt.transactionId === transactionId &&
      receipt.contractAddress === contractAddress, "wrong interrupted inclusion")
    applied.inclusion = receiptIdentity({attemptId, ...receipt,
      finalizedHeight: BigInt(receipt.height), finalizedHash: receipt.blockHash})
    // A failed command is not detachable. Reload only the durable acceptance
    // before closing this client. A fresh client must finish the commit.
    const reloaded = await reload(client, journal)
    check(reloaded.status === "step_done" && reloaded.phase === "AwaitingCas" &&
      reloaded.attemptId === attemptId && reloaded.transactionId === transactionId &&
      reloaded.durableAcknowledged === true && reloaded.privateCommitted === undefined &&
      reloaded.privateAcknowledged === undefined && client.detachable(), "wrong interrupted reload")
    return applied
  } finally { client.free() }
}

async function checkRetainedCommit(journal, attemptId, applied) {
  const cas = await journal.read("cas/" + attemptId)
  const state = await journal.read("state/noctium")
  const stored = await journal.read("attempt/" + attemptId)
  try {
    check(stored?.phase === "Committed" && stored.revision === applied.revision + 1n &&
      JSON.stringify(decode(stored.bytes).cas) === JSON.stringify(applied.cas) &&
      JSON.stringify(cas) === JSON.stringify(applied.cas) && state?.revision === 1n &&
      JSON.stringify(state.values) === applied.values && journal.casCounts.created === 1 &&
      journal.casCounts.cached === 1, "private recovery changed the original CAS")
    return stored.digest
  } finally { stored?.bytes.fill(0) }
}

// The store already retained Committed. Cross only the reply, after the real
// IndexedDB persist and before WASM consumes the current mailbox request.
async function rejectCrossedTerminalAcknowledgements(client, journal, applied, terminalLoss, failed) {
  const predecessor = String(applied.revision)
  const differentDigest = (terminalLoss.digest[0] === "0" ? "1" : "0") + terminalLoss.digest.slice(1)
  const used = new Set([terminalLoss.requestId])
  for (const changed of [{revision: predecessor}, {recordSha256: differentDigest}]) {
    check(!client.detachable(), "failed terminal command detached")
    client.command("commit")
    const request = decode(client.request())
    check(request.operation === "journal.persist.v1" && request.hasPrivateArguments &&
      request.expectedRevision === predecessor && request.immutableDigest === terminalLoss.body &&
      !used.has(request.requestId), "unexpected terminal acknowledgement probe")
    used.add(request.requestId)
    const bytes = client.privateRequest()
    try {
      const reply = await journal.reply(request, bytes)
      check(reply.kind === "persisted" && reply.revision === terminalLoss.revision &&
        reply.recordSha256 === terminalLoss.digest &&
        JSON.stringify(reply.identity) === JSON.stringify(applied.cas.identity), "probe changed terminal acknowledgement")
      const wire = encode({...reply, ...changed})
      try {
        const refused = decode(client.complete(request.requestId, wire))
        check(refused.status === "step_error" && refused.error === "noctium_client_Identity" &&
          refused.phase === "Committed" && refused.attemptId === failed.attemptId &&
          refused.transactionId === failed.transactionId && refused.privateCommitted === true &&
          refused.privateRevision === failed.privateRevision && refused.privateAcknowledged === false &&
          refused.durableAcknowledged === false && refused.receipt &&
          JSON.stringify(refused.receipt) === JSON.stringify(failed.receipt) &&
          !client.request().length && !client.detachable(), "crossed terminal acknowledgement escaped")
      } finally { wire.fill(0) }
    } finally { bytes.fill(0) }
    check(await checkRetainedCommit(journal, failed.attemptId, applied) === terminalLoss.digest,
      "crossed terminal acknowledgement changed durable state")
  }
}

async function resume(descriptor, journal, dropAck) {
  failure = "browser_recovery_failed"
  const record = await journal.read("checkpoint")
  check(record.stagedWitnessCancelled === true, "missing staged witness cancellation")
  check(record.stagedWitnessRefused === true, "missing staged witness refusal")
  check(record.signingRefused === true, "missing signing refusal")
  const {attemptId, transactionId, contractAddress, event, context} = record
  const retryMarker = await journal.read("initialRetry")
  const lostInitialPersistAcknowledgementRecovered = retryMarker?.attemptId === attemptId &&
    retryMarker?.transactionId === transactionId
  check(dropAck ? lostInitialPersistAcknowledgementRecovered : retryMarker === undefined, "wrong retry marker")
  const acknowledged = await journal.read("acknowledged")
  check(dropAck ? acknowledged === undefined : acknowledged?.crossedApprovalsRefused === true &&
    acknowledged.preparedCancellationDurable === true && acknowledged.preparedProgressInterrupted === true,
    "wrong acknowledgement record")
  const recovery = {profile: binding.profile, attemptId, contractAddress, event,
    approve: async () => false, async provider(...args) {
      for (let i = 0; i < 60; i++) {
        const reply = await observeOnly(...args)
        // Wait for a later finalized head. WASM still checks the complete provider reply.
        if (dropAck || reply.status !== "finalized" ||
            BigInt(reply.receipt.finalizedHeight) > BigInt(acknowledged.head)) return reply
        await new Promise(resolve => setTimeout(resolve, 500))
      }
      throw Error("finalized head did not advance")
    }}
  let client, opened, applied, retainedTarget
  let boundLoads = 0
  let stalePrivateRevisionRejected = false, staleJournalRevisionRejected = false
  try {
    const {deployment, deploymentAttemptId} = await loadDeployment(journal, record)
    {
      failure = "browser_conflict_failed"
      await journal.checkStalePrivateRevision(attemptId, async copy => {
        if (!staleJournalRevisionRejected) {
          const prior = dropAck ? retryMarker.submitted :
            {kind: "loaded", revision: "2", record: hex(acknowledged.submitted.bytes)}
          await delayedPersist(descriptor, context, copy, recovery, transactionId, prior, dropAck ? "Uncertain" : "Submitted")
          staleJournalRevisionRejected = true
        }
        const stale = BrowserClient.recover(descriptor, context, transactionId)
        try {
          const attempt = browserAttempt({...recovery, client: stale, journal: copy})
          await attempt.recover(transactionId).then(() => check(false, "stale private commit"), error =>
            check(error.code === "conflicted" && error.attemptId === attemptId, "wrong private conflict"))
          const terminal = await copy.read("attempt/" + attemptId)
          terminal?.bytes.fill(0)
          check(terminal?.revision === 5n && terminal.phase === "Conflicted", "wrong terminal revision")
        } finally { stale.free() }
      }, acknowledged?.submitted)
      stalePrivateRevisionRejected = true
      failure = "browser_recovery_failed"
      if (dropAck) applied = await losePrivateCommit(descriptor, context, journal, recovery, transactionId)
    }
    let cached = false, terminalLoss, terminalReceipt, terminalRetries = 0
    let terminalReobserved = false
    const recoveryOptions = {
      ...recovery,
      journal: {async reply(request, bytes) {
        if (applied && cached && request.operation === "journal.persist.v1") {
          check(!terminalLoss || terminalReobserved, "terminal observation requested a persist")
          const expectedRevision = terminalLoss?.revision ?? String(applied.revision)
          const record = decode(bytes)
          check(request.expectedRevision === expectedRevision && record.phase === "Committed" &&
            JSON.stringify(record.cas) === JSON.stringify(applied.cas), "wrong terminal persist")
          const reply = await journal.reply(request, bytes)
          const revision = String(applied.revision + 1n)
          check(reply.kind === "persisted" && reply.revision === revision &&
            JSON.stringify(reply.identity) === JSON.stringify(applied.cas.identity), "wrong terminal acknowledgement")
          if (terminalLoss) {
            check(request.requestId !== terminalLoss.requestId && request.immutableDigest === terminalLoss.body &&
              reply.recordSha256 === terminalLoss.digest, "terminal retry changed the row")
            ++terminalRetries
            return reply
          }
          const digest = await checkRetainedCommit(journal, attemptId, applied)
          check(reply.recordSha256 === digest, "terminal acknowledgement differs from durable row")
          terminalLoss = {revision, digest, body: request.immutableDigest, requestId: request.requestId}
          throw Error("lost terminal journal acknowledgement")
        }
        if (request.operation !== casOperation) return journal.reply(request, bytes)
        check(applied && !cached, "unexpected private CAS")
        const reply = await journal.reply(request, bytes)
        check(JSON.stringify(reply) === JSON.stringify({kind: "cas", ...applied.cas}) &&
          journal.casCounts.created === 1 && journal.casCounts.cached === 1, "wrong cached CAS reply")
        cached = true
        return reply
      }}
    }
    if (applied) {
      client = BrowserClient.recover(descriptor, context, transactionId)
      const attempt = browserAttempt({...recoveryOptions, client})
      const lossProgress = []
      await attempt.recover(transactionId, {onProgress: ({phase}) => lossProgress.push(phase)}).then(
        () => check(false, "lost terminal acknowledgement returned success"),
        error => check(error.code === "uncertain" && error.attemptId === attemptId, "wrong terminal uncertainty"))
      const failed = decode(client.status())
      check(terminalLoss && terminalRetries === 0 && lossProgress.join() === "Accepted" &&
        failed.status === "step_error" && failed.error === "noctium_client_Persistence" &&
        failed.phase === "Committed" && failed.attemptId === attemptId && failed.transactionId === transactionId &&
        failed.privateCommitted === true && failed.privateRevision === "r1" &&
        failed.privateAcknowledged === false && failed.durableAcknowledged === false,
        "terminal acknowledgement escaped before reload")
      terminalReceipt = failed.receipt
      await rejectCrossedTerminalAcknowledgements(client, journal, applied, terminalLoss, failed)
      const restored = await reload(client, {async reply(request, key) {
        check(request.requestId !== terminalLoss.requestId &&
          new TextDecoder().decode(key) === attemptId, "crossed terminal reload")
        const loaded = await journal.reply(request, key)
        const stored = await journal.read("attempt/" + attemptId)
        try {
          check(loaded.kind === "loaded" && loaded.revision === terminalLoss.revision &&
            stored?.phase === "Committed" && String(stored.revision) === terminalLoss.revision &&
            stored.body === terminalLoss.body && stored.digest === terminalLoss.digest &&
            loaded.record === hex(stored.bytes), "reload changed the durable terminal row")
          return loaded
        } finally { stored?.bytes.fill(0) }
      }})
      check(restored.status === "step_done" && restored.phase === "Committed" &&
        restored.attemptId === attemptId && restored.transactionId === transactionId &&
        restored.privateCommitted === true && restored.privateRevision === "r1" &&
        restored.privateAcknowledged === false && restored.durableAcknowledged === true &&
        !restored.receipt && client.detachable(), "wrong reloaded terminal status")
    }
    const plan = await asset("./bundle/plan/entrypoint.impact.json")
    const identity = {attemptId, transactionId, contractAddress, planSha256}
    opened = openRecoveryHost({
      metadata: {...protocolVersions, binding, contractAddress},
      attemptId,
      async openRecovery() {
        // Reuse a client only when the terminal probe just reloaded it.
        // Every subsequent recovery reopens the checkpoint and reobserves finality.
        const handle = client ?? (retainedTarget
          ? retainedTarget.recoverClient(transactionId, descriptor, context)
          : BrowserClient.recover(descriptor, context, transactionId))
        client = handle
        const journal = retainedTarget ? {async reply(request, bytes) {
          if (request.operation === "journal.load.v1") {
            check(++boundLoads === 1 && new TextDecoder().decode(bytes) === attemptId, "crossed call journal load")
          }
          return recoveryOptions.journal.reply(request, bytes)
        }} : recoveryOptions.journal
        if (retainedTarget) checkStateUnavailable(handle)
        const attempt = browserAttempt({...recoveryOptions, client: handle, journal})
        const recover = applied && !terminalReobserved ? (id, options) => attempt.recover(id, {
          ...options,
          onProgress(event) {
            if (event.phase === "Accepted") {
              const observed = decode(handle.status())
              check(!terminalReobserved && terminalRetries === 0 &&
                observed.status === "step_done" && observed.phase === "Committed" &&
                observed.attemptId === attemptId && observed.transactionId === transactionId &&
                observed.privateCommitted === true && observed.privateAcknowledged === false &&
                observed.durableAcknowledged === true && observed.receipt && handle.detachable(),
                "terminal observation changed the commit before acknowledgement")
              terminalReobserved = true
            }
            return options?.onProgress?.(event)
          }
        }) : attempt.recover
        return {identity, transaction: {recover},
          readCell: request => decode(handle.receiptCell(encode(request), plan)),
          close() {
            client = undefined
            handle.free()
          }}
      },
      close() {
        client?.free()
        client = undefined
      }
    })
    const receipt = await recoverClaim(identity, opened)
    failure = "browser_finality_failed"
    const status = decode(client.status())
    const call = confirmedFinality(status.receipt, "Call", receipt)
    check(call.contractAddress === deployment.contractAddress && call.transactionId === transactionId &&
      BigInt(deployment.finalizedHeight) < BigInt(call.height), "crossed finalized call")
    const observedHead = call.finalizedHeight
    check(dropAck || (acknowledged.identity === receiptIdentity(receipt) &&
      BigInt(observedHead) > BigInt(acknowledged.head)),
      "recovery changed acknowledged finality")
    const expected = dropAck ? 1 : 0
    check(cached === dropAck && journal.casCounts.created === expected &&
      journal.casCounts.cached === expected && status.phase === "Committed" &&
      status.privateCommitted === true && status.privateAcknowledged === true &&
      status.privateRevision === "r1" && status.durableAcknowledged === true, "wrong recovery CAS result")
    if (applied) check(receiptIdentity(receipt) === applied.inclusion, "changed interrupted inclusion")
    const terminalDigest = applied && await checkRetainedCommit(journal, attemptId, applied)
    if (applied) {
      check(terminalReobserved && terminalLoss.digest === terminalDigest && terminalRetries === 1,
        "reloaded terminal recovery changed the durable commit")
      checkReobservation(terminalReceipt, status.receipt, receipt)
    }
    await journal.rejectMismatchedReceipt(attemptId)
    failure = "browser_retry_failed"
    const progress = heldProgress("Committed", attemptId, () => decode(client.status()))
    let interrupted
    try {
      interrupted = await progress.interrupted(opened.transport.recover(attemptId, progress.options))
      checkReobservation(status.receipt, interrupted.receipt, receipt)
      check(interrupted.status === "step_done" && interrupted.attemptId === attemptId &&
        interrupted.transactionId === transactionId && interrupted.durableAcknowledged === true &&
        interrupted.privateCommitted === true && interrupted.privateAcknowledged === true &&
        interrupted.privateRevision === "r1" && journal.casCounts.created === expected &&
        journal.casCounts.cached === expected, "interrupted retry changed the commit")
      if (applied) check(await checkRetainedCommit(journal, attemptId, applied) === terminalDigest,
        "interrupted retry changed terminal record")
    } finally { progress.close() }
    const attemptIds = [deploymentAttemptId, attemptId]
    const beforeContinuation = await committedJournal(journal, attemptIds, scalarFixture.hostContext.namespace)
    const manifest = await asset("./bundle/manifest.json")
    const payloads = await Promise.all(decode(manifest).entries.map(row => asset("./bundle/" + row.path)))
    const config = {...scalarFixture, manifest, payloads, srs: await asset("./srs"), binding,
      ttl: Math.floor(Date.now() / 1000) + 1800}
    retainedTarget = await restoreRetainedTarget(descriptor, journal,
      {attemptId: deploymentAttemptId, transactionId: deployment.transactionId, contractAddress}, config)
    const wrongTransactionId = (transactionId[0] === "0" ? "1" : "0") + transactionId.slice(1)
    await rejectCrossedRecovery(retainedTarget, descriptor, journal, attemptId, wrongTransactionId, context)
    const savedDeploy = await journal.read("deployment")
    try {
      check(savedDeploy.attemptId === deploymentAttemptId && savedDeploy.transactionId === deployment.transactionId,
        "crossed deployment checkpoint")
      await rejectCrossedRecovery(retainedTarget, descriptor, journal, deploymentAttemptId,
        deployment.transactionId, savedDeploy.context)
    } finally { savedDeploy?.context.fill(0) }
    let accepted = false
    const retry = await opened.transport.recover(attemptId, {onProgress(event) {
      if (event.phase !== "Accepted") return
      check(!accepted && boundLoads === 1 && decode(client.status()).privateAcknowledged === false,
        "bound recovery skipped fresh finality or acknowledged CAS early")
      checkStateUnavailable(client)
      accepted = true
    }})
    const repeated = decode(client.status())
    check(accepted && boundLoads === 1 && repeated.status === "step_done" && repeated.phase === "Committed" &&
      repeated.durableAcknowledged && repeated.privateAcknowledged && repeated.privateCommitted &&
      repeated.privateRevision === "r1", "bound recovery did not commit the original CAS")
    checkReobservation(interrupted.receipt, repeated.receipt, retry)
    checkReobservation(status.receipt, repeated.receipt, retry)
    const state = await journal.read("state/noctium")
    check(receiptIdentity(retry) === receiptIdentity(receipt) && state?.revision === 1n &&
      state.values["cache/last"]?.value === "14" && journal.casCounts.created === expected &&
      journal.casCounts.cached === expected, "duplicate commit")
    if (applied) check(await checkRetainedCommit(journal, attemptId, applied) === terminalDigest,
      "repeat recovery changed terminal record")
    const digest = hex(new Uint8Array(await crypto.subtle.digest("SHA-256", client.receiptState())))
    check(digest === receipt.contractStateSha256, "wrong finalized state")
    failure = "browser_followup_failed"
    const followup = await runRecoveredFollowup({target: retainedTarget, client, config, descriptor,
      journal, plan, deployment, call, attemptIds, beforeContinuation, dropAck})
    await checkTransactionCheckpoint(journal, "checkpoint", record)
    const controls = {declinedBroadcasts: record.declinedBroadcasts, providerCalls: await journal.read("callbacks"),
      ...(!dropAck && {normalStalePrivateRevisionRejected: stalePrivateRevisionRejected,
        normalStaleJournalRevisionRejected: staleJournalRevisionRejected})}
    return {followup, controls, report: {passed: true, manifestSha256: scalarFixture.trustedManifestSha256, planSha256,
      ...(!dropAck && {crossedApprovalsRefused: acknowledged.crossedApprovalsRefused,
        preparedCancellationDurable: acknowledged.preparedCancellationDurable,
        preparedProgressInterrupted: acknowledged.preparedProgressInterrupted}),
      committedProgressInterrupted: true, stagedWitnessCancelled: record.stagedWitnessCancelled,
      stagedWitnessRefused: record.stagedWitnessRefused, signingRefused: record.signingRefused,
      acknowledgedHead: acknowledged?.head ?? null, observedHead,
      finalizedHeight: String(receipt.finalizedHeight), digest, finality: {deployment, call},
      recovered: true, recoveredTargetReused: true, privateCommits: Number(state.revision), staleRejected: !!applied,
      stalePrivateRevisionRejected: dropAck && stalePrivateRevisionRejected,
      staleJournalRevisionRejected: dropAck && staleJournalRevisionRejected,
      lostInitialPersistAcknowledgementRecovered,
      lostPrivateCommitAcknowledgementRecovered: cached, dropAck}}
  } finally {
    try {
      if (opened) await opened.close()
      else client?.free()
    } finally {
      try { retainedTarget?.free() }
      finally { context.fill(0) }
    }
  }
}

async function run() {
  const {dropAck, collectRecovery} = await (await fetch("./mode.json")).json()
  check(typeof dropAck === "boolean", "invalid scenario")
  await init()
  const query = new URLSearchParams(location.search)
  const journal = await Journal.open(query.get("runId"))
  let resumed
  try {
    const descriptor = await asset("./client.json")
    if (query.has("recoverFollowup")) {
      failure = "browser_followup_failed"
      return await recoverFollowup(descriptor, journal, dropAck)
    }
    if (!query.has("resume")) return await begin(descriptor, journal, dropAck)
    resumed = await resume(descriptor, journal, dropAck)
    if (collectRecovery) Object.assign(resumed.report, resumed.controls)
  } finally { journal.close() }
  const {observed, refusals} = await checkFollowupWorker(resumed.followup)
  return {...resumed.report, ...refusals, followupCommitted: true, followupPrivateCommitInterrupted: dropAck,
    followupReceipt: dropAck ? observed : resumed.followup.receipt}
}
run().then(post => postMessage(post), () => postMessage({passed: false, error: failure}))
