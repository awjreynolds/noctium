import init, {BrowserContractTarget} from "./noctium_witness.js"
import {chainParameters, Journal, providerReply} from "./browser-localnet.js"
import {browserAttempt, proveTransaction} from "./transaction.mjs"
import {pairBinding as binding, deployPair, submitPair, recoverPair} from "./pair.js"
import {pairConfig, pairHostContext, pairKey, pairNamespace} from "./pair-config.mjs"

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
let failure = "pair_setup_failed"

function check(condition) {
  if (!condition) throw Error("pair replay assertion")
}

async function asset(path) {
  const response = await fetch(path)
  check(response.ok)
  return new Uint8Array(await response.arrayBuffer())
}

async function assets() {
  await init()
  const {trustedManifestSha256} = decode(await asset("./pair-manifest.json"))
  const manifest = await asset("./bundle/manifest.json")
  const entries = decode(manifest).entries
  const payloads = await Promise.all(entries.map(row => asset("./bundle/" + row.path)))
  const planIndex = entries.findIndex(row => row.role === "plan")
  check(planIndex >= 0)
  const plan = payloads[planIndex]
  const planSha256 = await digest(plan)
  check(planSha256 === entries[planIndex].sha256)
  const [descriptor, srs] = await Promise.all([asset("./client.json"), asset("./srs")])
  const config = {...pairConfig(trustedManifestSha256), binding, manifest, payloads, srs}
  const targetDescriptor = encode({abiVersion: 1, profile: binding.profile, ttl: config.ttl,
    operations: [{trustedManifestSha256}]})
  return {config, plan, planSha256, descriptor, targetDescriptor}
}

async function privateValue(journal, expected) {
  const current = await journal.read("state/" + pairNamespace)
  if (expected === 0n) {
    check(current === undefined)
    return 0n
  }
  check(current?.revision === 1n && Object.keys(current.values).length === 1 &&
    current.values[pairKey]?.type === "UIntRange<256>" && Object.keys(current.values[pairKey]).length === 2 &&
    current.values[pairKey].value === String(expected))
  return BigInt(current.values[pairKey].value)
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
    const receipt = await deployPair({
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
    await journal.saveTransaction("pair/deployment", {receipt, inclusion})
    return state
  } catch (error) {
    state?.free()
    throw error
  }
}

function checkPair(request) {
  check(request?.kind === "struct" && request.id === "TypedWitness.Pair" &&
    request.fields?.length === 2 && request.fields[0].name === "amount" &&
    request.fields[0].value.kind === "uint" && request.fields[0].value.maximum === "255" &&
    request.fields[0].value.value === "7" && request.fields[1].name === "okay" &&
    request.fields[1].value.kind === "bool" && request.fields[1].value.value === true)
}

async function submit({config, descriptor}, journal, target, state, previous, key, previousReceipt) {
  const attemptId = id()
  const contractAddress = target.contractAddress()
  const baseRevision = "r" + previous
  const invocation = {...config, hostContext: pairHostContext({baseRevision, attemptId})}
  const ownCounts = {...journal.casCounts}
  let broadcasts = 0, transactionId, uncertain = false
  await submitPair({
    metadata: metadata(contractAddress),
    close() {},
    async openCall(input, {signal} = {}) {
      check(input.public.expected === "14")
      checkPair(input.private.request)
      const witnessDescriptor = encode({abiVersion: 1, operation: binding.entrypoint, k: config.k,
        ttl: config.ttl, proofParametersSha256: config.proofParametersSha256})
      const begin = encode({abiVersion: 1, hostContext: invocation.hostContext, inputs: {...input.public, ...input.private}})
      let witness, proved, client
      try {
        witness = target.beginWitness(state, witnessDescriptor, await chainParameters(), config.srs, begin)
        const call = await proveTransaction(witness, invocation, {
          respond: (name, args, request) => {
            check(name === "pair")
            checkPair(args.request)
            return input.respond(name, args, request)
          }
        }, signal)
        proved = call.proved
        check(Object.keys(call.result).length === 1 && call.result.amount === "14")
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
  }, attemptId)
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

async function recover({descriptor, plan, planSha256}, journal, target, checkpoint, previousReceipt) {
  const {attemptId, transactionId, contractAddress, event, context} = checkpoint
  const baseRevision = "r0"
  const baseline = await attemptRow(journal, checkpoint, "Uncertain", baseRevision)
  const priorCounts = {...journal.casCounts}
  const casKey = "cas/" + attemptId
  let loads = 0, observations = 0, casRequests = 0, accepted = false
  let inclusion
  try {
    check(event === "Call" && contractAddress === target.contractAddress() &&
      context instanceof Uint8Array && context.length > 0)
    await privateValue(journal, 0n)
    check(!await journal.read(casKey))
    const result = await recoverPair({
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
                check(++casRequests === 1 && accepted)
                await privateValue(journal, 0n)
                check(!await journal.read(casKey))
                const row = await attemptRow(journal, checkpoint, "Accepted", baseRevision)
                check(row.body === baseline.body && row.record.cas === null)
              }
              return journal.reply(request, bytes)
            }}})
          return {
            identity: {attemptId, transactionId, contractAddress, planSha256},
            transaction: {async recover(requestedTransaction, options) {
              check(requestedTransaction === transactionId)
              const receipt = await attempt.recover(transactionId, {...options, async onProgress(progress) {
                if (progress.phase === "Accepted") {
                  const status = decode(client.status())
                  check(!accepted && observations > 0 && casRequests === 0 &&
                    status.phase === "AwaitingCas" && status.durableAcknowledged === true)
                  check(!status.privateCommitted && !await journal.read(casKey))
                  accepted = true
                }
                await options?.onProgress?.(progress)
              }})
              const status = decode(client.status())
              check(status.phase === "Committed" && status.privateRevision === "r1" &&
                status.privateCommitted && status.privateAcknowledged && status.durableAcknowledged)
              inclusion = finality(status, "Call", receipt)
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
    }, previousReceipt)
    const committed = await attemptRow(journal, checkpoint, "Committed", baseRevision)
    const cas = await journal.read(casKey)
    check(result.receipt?.transactionId === transactionId &&
      result.receipt.contractAddress === contractAddress && result.total === 14n && accepted && loads === 1 && observations > 0 &&
      casRequests === 1 && journal.casCounts.created === priorCounts.created + casRequests &&
      journal.casCounts.cached === priorCounts.cached && cas?.committed === true && cas.revision === "r1" &&
      JSON.stringify(committed.record.cas) === JSON.stringify(cas) && committed.body === baseline.body &&
      committed.revision === baseline.revision + 2n &&
      committed.digest !== baseline.digest)
    await privateValue(journal, 14n)
    return inclusion
  } catch (error) {
    throw error
  }
}

async function stages(stage) {
  const journal = await Journal.open(query.get("runId"))
  let target, state, checkpoint
  try {
    const resources = await assets()
    if (stage === "initial") {
      failure = "pair_deployment_failed"
      const {config, targetDescriptor} = resources
      const initial = encode({state: config.state})
      try { target = new BrowserContractTarget(targetDescriptor, [config.manifest], [config.payloads], initial) }
      finally { initial.fill(0) }
      state = await deploy(resources, journal, target)
      const deployment = await journal.read("pair/deployment")
      failure = "pair_submit_failed"
      await submit(resources, journal, target, state, 0n, "checkpoint", deployment.receipt)
      return {restart: true}
    }
    check(stage === "recover")
    const deployment = await journal.read("pair/deployment")
    failure = "pair_target_restore_failed"
    target = await restoreTarget(resources, journal, deployment)
    checkpoint = await journal.read("checkpoint")
    failure = "pair_recovery_failed"
    const inclusion = await recover(resources, journal, target, checkpoint, deployment.receipt)
    return {passed: true, recoveries: 1, broadcasts: 1, resultChecked: true,
      deployment: deployment.inclusion, call: inclusion}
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

stages(query.has("resume") ? "recover" : "initial").then(
  result => postMessage(result), () => postMessage({passed: false, error: failure}))
