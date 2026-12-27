import init, {BrowserContractTarget} from "./noctium_witness.js"
import {chainParameters, Journal, providerReply} from "./browser-localnet.js"
import {browserAttempt, proveTransaction} from "./transaction.mjs"
import {counterBinding as binding, counterReadName, deployCounter, submitCounter, recoverCounter} from "./counter.js"
import {counterConfig, counterHostContext, counterKey, counterNamespace, counterPlanSha256, counterSchema} from "./counter-config.mjs"

const encoder = new TextEncoder()
const decoder = new TextDecoder()
const encode = value => encoder.encode(JSON.stringify(value))
const decode = bytes => JSON.parse(decoder.decode(bytes))
const hex = bytes => Array.from(bytes, byte => byte.toString(16).padStart(2, "0")).join("")
const id = () => hex(crypto.getRandomValues(new Uint8Array(32)))
const digest = async bytes => hex(new Uint8Array(await crypto.subtle.digest("SHA-256", bytes)))
const casOperation = "private_state.compare_exchange.v1"
const spending = descriptor => {
  const {networkId, maxDust} = decode(descriptor).policy
  return {networkId, maxDust}
}
const approve = async request => ["funding.native.v1", "approval.sign.v1"].includes(request.operation)
const metadata = contractAddress => ({sdkVersion: 1, abiVersion: 1, witnessProtocolVersion: 2, binding, contractAddress})
const query = new URLSearchParams(location.search)
let failure = "counter_setup_failed"

function check(condition) {
  if (!condition) throw Error("counter replay assertion")
}

async function asset(path) {
  const response = await fetch(path)
  check(response.ok)
  return new Uint8Array(await response.arrayBuffer())
}

async function assets() {
  await init()
  const {trustedManifestSha256} = decode(await asset("./counter-manifest.json"))
  const manifest = await asset("./bundle/manifest.json")
  const entries = decode(manifest).entries
  const payloads = await Promise.all(entries.map(row => asset("./bundle/" + row.path)))
  const plan = payloads[entries.findIndex(row => row.role === "plan")]
  check(await digest(plan) === counterPlanSha256)
  const [descriptor, srs] = await Promise.all([asset("./client.json"), asset("./srs")])
  const config = {...counterConfig(trustedManifestSha256), binding, manifest, payloads, srs}
  const targetDescriptor = encode({abiVersion: 1, profile: binding.profile, ttl: config.ttl,
    operations: [{trustedManifestSha256}]})
  return {config, plan, descriptor, targetDescriptor}
}

async function privateValue(journal, expected) {
  const current = await journal.read("state/" + counterNamespace)
  if (expected === 0n) {
    check(current === undefined)
    return 0n
  }
  check(current?.revision === expected && Object.keys(current.values).length === 1 &&
    current.values[counterKey]?.type === counterSchema && Object.keys(current.values[counterKey]).length === 2 &&
    current.values[counterKey].value === String(expected))
  return BigInt(current.values[counterKey].value)
}

async function attemptRow(journal, {attemptId, transactionId}, phase, baseRevision) {
  const row = await journal.read("attempt/" + attemptId)
  try {
    check(row?.phase === phase && await digest(row.bytes) === row.digest)
    const record = decode(row.bytes)
    check(record.phase === phase && record.identity.attemptId === attemptId &&
      record.identity.transactionId === transactionId && record.identity.baseRevision === baseRevision)
    return {revision: row.revision, body: row.body, digest: row.digest, record}
  } finally { row?.bytes.fill(0) }
}

function finality(status, expectedEvent, receipt) {
  const {event, transactionId, contractAddress, height, blockHash, finalizedHeight, finalizedHash,
    extrinsicHash, extrinsicIndex, contractStateBytes, contractStateSha256} = status.receipt
  check(event === expectedEvent && transactionId === receipt.transactionId &&
    contractAddress === receipt.contractAddress && BigInt(height) === receipt.finalizedHeight &&
    blockHash === receipt.finalizedHash && contractStateSha256 === receipt.contractStateSha256 &&
    /^[0-9a-f]{64}$/.test(extrinsicHash) && Number.isInteger(extrinsicIndex) &&
    extrinsicIndex >= 0 && extrinsicIndex < 2 ** 32 &&
    Number.isSafeInteger(contractStateBytes) && contractStateBytes > 0)
  return {event, transactionId, contractAddress, height, blockHash, finalizedHeight, finalizedHash,
    extrinsicHash, extrinsicIndex, contractStateBytes, contractStateSha256}
}

async function deploy({config, descriptor}, journal, target) {
  const contractAddress = target.contractAddress()
  const attemptId = id()
  let state, inclusion
  try {
    const receipt = await deployCounter({
      metadata: metadata(contractAddress),
      close() {},
      openCall() { throw Error("deployment opened a call") },
      async openDeployment(args) {
        check(Object.keys(args).length === 0)
        const setup = encode({hostContext: {
          protocolVersion: 1, namespace: "deployment", baseRevision: "r0", attemptId,
          capabilities: [{id: "setup", namespace: "deployment", keyPrefix: "cache/", operations: [casOperation]}],
          operations: [], providers: [], commitCapability: "setup"
        }, stages: []})
        let client
        target.checkKeys(config.srs, config.k, config.proofParametersSha256)
        try { client = target.startDeployment(binding.entrypoint, descriptor, setup) }
        finally { setup.fill(0) }
        const attempt = browserAttempt({client, intentSha256: decode(client.status()).intentSha256, event: "Deploy", attemptId, contractAddress,
          profile: binding.profile, ...spending(descriptor), approve, provider: providerReply, journal,
          checkpoint: record => journal.saveTransaction("deployment", record)})
        return {
          attemptId,
          transaction: {async submit(options) {
            const receipt = await attempt.submit(options)
            const status = decode(client.status())
            check(status.phase === "Committed" && status.privateAcknowledged && status.durableAcknowledged)
            inclusion = finality(status, "Deploy", receipt)
            state = client.takeState()
            return receipt
          }},
          close() { client.free() }
        }
      }
    })
    check(state && receipt.attemptId === attemptId && receipt.contractAddress === contractAddress)
    await journal.saveTransaction("counter/deployment", {receipt, inclusion})
    return state
  } catch (error) {
    state?.free()
    throw error
  }
}

async function submit({config, descriptor}, journal, target, state, previous, key, previousReceipt) {
  const attemptId = id()
  const contractAddress = target.contractAddress()
  const baseRevision = "r" + previous
  const invocation = {...config, hostContext: counterHostContext({baseRevision, attemptId})}
  const ownCounts = {...journal.casCounts}
  let broadcasts = 0, transactionId, uncertain = false
  await submitCounter({
    metadata: metadata(contractAddress),
    close() {},
    async openCall(input, {signal} = {}) {
      check(input.public.expected === String(previous + 1n) && Object.keys(input.private).length === 0)
      const witnessDescriptor = encode({abiVersion: 1, operation: binding.entrypoint, k: config.k,
        ttl: config.ttl, proofParametersSha256: config.proofParametersSha256})
      const begin = encode({abiVersion: 1, hostContext: invocation.hostContext, inputs: {...input.public, ...input.private}})
      let witness, proved, client
      try {
        witness = target.beginWitness(state, witnessDescriptor, await chainParameters(), config.srs, begin)
        const call = await proveTransaction(witness, invocation, {
          respond: (name, args, request) => input.respond(name, name === counterReadName ? {} : args, request)
        }, signal)
        proved = call.proved
        client = proved.startCallClient(descriptor)
        const attempt = browserAttempt({client, intentSha256: call.intentSha256, event: "Call", attemptId, contractAddress,
          profile: binding.profile, entrypoint: binding.entrypoint, ...spending(descriptor), approve,
          async checkpoint(record) {
            check(!transactionId && record.attemptId === attemptId && record.contractAddress === contractAddress &&
              record.event === "Call" && record.transactionId !== previousReceipt.transactionId &&
              record.context instanceof Uint8Array && record.context.length > 0)
            await journal.saveTransaction(key, record)
            transactionId = record.transactionId
          },
          async provider(operation, ...args) {
            if (operation === "chain.submit.v1") {
              check(transactionId && ++broadcasts === 1)
              await attemptRow(journal, {attemptId, transactionId}, "Submitted", baseRevision)
              await privateValue(journal, previous)
              check(!await journal.read("cas/" + attemptId))
              const reply = await providerReply(operation, ...args)
              check(reply.kind === "submitted" && reply.status === "broadcast")
              // The node has the transaction. Rust learns only that its host failed.
              return {kind: "failure"}
            }
            check(operation !== "chain.observe.v1")
            return providerReply(operation, ...args)
          },
          journal: {async reply(request, bytes) {
            check(request.operation === "journal.persist.v1")
            return journal.reply(request, bytes)
          }}})
        return {
          attemptId, result: call.result,
          transaction: {async submit(options) {
            try { return await attempt.submit(options) }
            catch (error) {
              const status = decode(client.status())
              uncertain = error.code === "uncertain" && error.attemptId === attemptId &&
                status.phase === "Uncertain" && status.durableAcknowledged === true && client.detachable()
              throw error
            }
          }},
          close() {
            try { client.free() }
            finally { proved.free() }
          }
        }
      } catch (error) {
        try { client?.free() }
        finally { proved?.free() }
        throw error
      } finally {
        begin.fill(0)
        witness?.free()
      }
    }
  }, attemptId, previous, () => privateValue(journal, previous))
  const row = await attemptRow(journal, {attemptId, transactionId}, "Uncertain", baseRevision)
  check(uncertain && broadcasts === 1 && row.record.cas === null && !await journal.read("cas/" + attemptId) &&
    journal.casCounts.created === ownCounts.created && journal.casCounts.cached === ownCounts.cached)
  await privateValue(journal, previous)
}

async function restoreTarget({config, targetDescriptor, descriptor}, journal, deployment) {
  const {attemptId, transactionId, contractAddress} = deployment.receipt
  const checkpoint = await journal.read("deployment")
  checkpoint?.context.fill(0)
  check(checkpoint?.attemptId === attemptId && checkpoint.transactionId === transactionId &&
    checkpoint.contractAddress === contractAddress && checkpoint.event === "Deploy")
  let loads = 0, target
  const initial = encode({state: config.state})
  try {
    target = await BrowserContractTarget.restoreDeployment(targetDescriptor, [config.manifest], [config.payloads],
      initial, descriptor, encode({attemptId, transactionId, contractAddress}), async requested => {
        check(++loads === 1 && requested === attemptId)
        const bytes = encoder.encode(requested)
        try { return encode(await journal.reply({operation: "journal.load.v1"}, bytes)) }
        finally { bytes.fill(0) }
      })
    check(loads === 1 && target.contractAddress() === contractAddress)
    return target
  } catch (error) {
    target?.free()
    throw error
  } finally { initial.fill(0) }
}

async function recover({config, descriptor, plan}, journal, target, checkpoint, previousReceipt, expected, retainState, replay) {
  const {attemptId, transactionId, contractAddress, event, context} = checkpoint
  const baseRevision = "r" + (expected - 1n)
  const baseline = await attemptRow(journal, checkpoint, replay ? "Committed" : "Uncertain", baseRevision)
  const priorCounts = {...journal.casCounts}
  const casKey = "cas/" + attemptId
  let loads = 0, observations = 0, casRequests = 0, accepted = false
  let state, inclusion
  try {
    check(event === "Call" && contractAddress === target.contractAddress() &&
      context instanceof Uint8Array && context.length > 0)
    await privateValue(journal, replay ? expected : expected - 1n)
    check(Boolean(await journal.read(casKey)) === replay)
    const result = await recoverCounter({
      metadata: metadata(contractAddress), attemptId, close() {},
      async openRecovery(requested) {
        check(requested === attemptId)
        const client = target.recoverClient(transactionId, descriptor, context)
        try {
          const attempt = browserAttempt({client, profile: binding.profile, attemptId, contractAddress, event,
            approve() { throw Error("recovery requested approval") },
            checkpoint() { throw Error("recovery requested a checkpoint") },
            provider(operation, ...args) {
              check(operation === "chain.observe.v1" && loads === 1)
              ++observations
              return providerReply(operation, ...args)
            },
            journal: {async reply(request, bytes) {
              if (request.operation === "journal.load.v1")
                check(++loads === 1 && decoder.decode(bytes) === attemptId)
              if (request.operation === casOperation) {
                check(!replay && ++casRequests === 1 && accepted)
                await privateValue(journal, expected - 1n)
                check(!await journal.read(casKey))
                const row = await attemptRow(journal, checkpoint, "Accepted", baseRevision)
                check(row.body === baseline.body && row.record.cas === null)
              }
              return journal.reply(request, bytes)
            }}})
          return {
            identity: {attemptId, transactionId, contractAddress, planSha256: counterPlanSha256},
            transaction: {async recover(requestedTransaction, options) {
              check(requestedTransaction === transactionId)
              const receipt = await attempt.recover(transactionId, {...options, async onProgress(progress) {
                if (progress.phase === "Accepted") {
                  const status = decode(client.status())
                  check(!accepted && observations > 0 && casRequests === 0 &&
                    status.phase === (replay ? "Committed" : "AwaitingCas") && status.durableAcknowledged === true)
                  if (!replay) check(!status.privateCommitted && !await journal.read(casKey))
                  accepted = true
                }
                await options?.onProgress?.(progress)
              }})
              const status = decode(client.status())
              check(status.phase === "Committed" && status.privateRevision === "r" + expected &&
                status.privateCommitted && status.privateAcknowledged && status.durableAcknowledged)
              inclusion = finality(status, "Call", receipt)
              if (retainState) state = client.takeState()
              return receipt
            }},
            readCell: request => decode(client.receiptCell(encode(request), plan)),
            readMap: request => decode(client.receiptMapLookup(encode(request), plan)),
            close() { client.free() }
          }
        } catch (error) {
          client.free()
          throw error
        }
      }
    }, previousReceipt, expected, Object.hasOwn(config.state, "spent"))
    const committed = await attemptRow(journal, checkpoint, "Committed", baseRevision)
    const cas = await journal.read(casKey)
    check(result.count === expected && accepted && loads === 1 && observations > 0 &&
      casRequests === Number(!replay) && journal.casCounts.created === priorCounts.created + casRequests &&
      journal.casCounts.cached === priorCounts.cached && cas?.committed === true && cas.revision === "r" + expected &&
      JSON.stringify(committed.record.cas) === JSON.stringify(cas) && committed.body === baseline.body &&
      committed.revision === baseline.revision + (replay ? 0n : 2n) &&
      (!replay || committed.digest === baseline.digest) && (!retainState || state))
    await privateValue(journal, expected)
    return {...result, inclusion, state}
  } catch (error) {
    state?.free()
    throw error
  }
}

async function stages(stage) {
  const journal = await Journal.open(query.get("runId"))
  let target, state, checkpoint
  try {
    const resources = await assets()
    if (stage === "initial") {
      failure = "counter_deployment_failed"
      const {config, targetDescriptor} = resources
      const initial = encode({state: config.state})
      try { target = new BrowserContractTarget(targetDescriptor, [config.manifest], [config.payloads], initial) }
      finally { initial.fill(0) }
      state = await deploy(resources, journal, target)
      const deployment = await journal.read("counter/deployment")
      failure = "counter_first_submit_failed"
      await submit(resources, journal, target, state, 0n, "checkpoint", deployment.receipt)
      return {restart: true}
    }
    const deployment = await journal.read("counter/deployment")
    failure = "counter_target_restore_failed"
    target = await restoreTarget(resources, journal, deployment)
    const first = stage === "first"
    const previous = first ? deployment : await journal.read("counter/first")
    const expected = first ? 1n : 2n
    checkpoint = await journal.read(first ? "checkpoint" : "followup")
    failure = first ? "counter_first_recovery_failed" : "counter_second_recovery_failed"
    const recovered = await recover(resources, journal, target, checkpoint, previous.receipt, expected, first, false)
    state = recovered.state
    const {receipt, inclusion} = recovered
    failure = "counter_terminal_replay_failed"
    const retry = await recover(resources, journal, target, checkpoint, previous.receipt, expected, false, true)
    const {finalizedHeight, finalizedHash, ...included} = inclusion
    const {finalizedHeight: retryHeight, finalizedHash: retryHash, ...retryIncluded} = retry.inclusion
    check(JSON.stringify(retryIncluded) === JSON.stringify(included) && BigInt(retryHeight) >= BigInt(finalizedHeight) &&
      (retryHeight === finalizedHeight) === (retryHash === finalizedHash))
    if (first) {
      await journal.saveTransaction("counter/first", {receipt, inclusion})
      failure = "counter_second_submit_failed"
      await submit(resources, journal, target, state, recovered.count, "followup", receipt)
      return {passed: true}
    }
    return {passed: true, recoveries: 2, broadcasts: 2,
      deployment: deployment.inclusion, calls: [previous.inclusion, inclusion]}
  } finally {
    try { state?.free() }
    finally {
      try { target?.free() }
      finally {
        checkpoint?.context.fill(0)
        journal.close()
      }
    }
  }
}

async function freshWorker(stage) {
  const url = new URL(location.href)
  url.searchParams.set("counterStage", stage)
  const worker = new Worker(url, {type: "module"})
  try {
    return await new Promise((resolve, reject) => {
      const failed = () => reject(Error("counter worker failed"))
      worker.onmessage = ({data}) => resolve(data)
      worker.onerror = failed
      worker.onmessageerror = failed
    })
  } finally { worker.terminate() }
}

async function run() {
  const stage = query.get("counterStage")
  if (!query.has("resume")) return stages("initial")
  if (stage === "first" || stage === "second") return stages(stage)
  const first = await freshWorker("first")
  return first.passed ? freshWorker("second") : first
}

run().then(result => postMessage(result), () => postMessage({passed: false, error: failure}))
