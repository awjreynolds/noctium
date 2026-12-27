import init, {BrowserContractTarget} from "./noctium_witness.js"
import {chainParameters, Journal, providerReply} from "./browser-localnet.js"
import {browserAttempt, proveTransaction} from "./transaction.mjs"
import {pairBinding as binding, deployPair, submitPair} from "./pair.js"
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
  const plan = payloads[entries.findIndex(row => row.role === "plan")]
  const [descriptor, srs] = await Promise.all([asset("./client.json"), asset("./srs")])
  const config = {...pairConfig(trustedManifestSha256), binding, manifest, payloads, srs}
  const targetDescriptor = encode({abiVersion: 1, profile: binding.profile, ttl: config.ttl,
    operations: [{trustedManifestSha256}]})
  return {config, plan, descriptor, targetDescriptor}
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

async function submit({config, descriptor}, journal, target, state, deploymentReceipt) {
  const attemptId = id()
  const contractAddress = target.contractAddress()
  const invocation = {...config, hostContext: pairHostContext({baseRevision: "r0", attemptId})}
  const priorCounts = {...journal.casCounts}
  let broadcasts = 0, commits = 0, inclusion, accepted = false
  const submitted = await submitPair({
    metadata: metadata(contractAddress),
    close() {},
    async openCall(input, {signal} = {}) {
      check(input.public.expected === "14")
      checkPair(input.private.request)
      const witnessDescriptor = encode({abiVersion: 1, operation: binding.entrypoint, k: config.k,
        ttl: config.ttl, proofParametersSha256: config.proofParametersSha256})
      const begin = encode({abiVersion: 1, hostContext: invocation.hostContext,
        inputs: {...input.public, ...input.private}})
      let witness, proved, client
      try {
        failure = "browser_witness_failed"
        witness = target.beginWitness(state, witnessDescriptor, await chainParameters(), config.srs, begin)
        const call = await proveTransaction(witness, invocation, {
          respond: (name, args, request) => {
            check(name === "pair")
            checkPair(args.request)
            return input.respond(name, args, request)
          }
        }, signal)
        proved = call.proved
        check(JSON.stringify(call.result) === JSON.stringify({amount: "14"}))
        failure = "browser_signing_failed"
        client = proved.startCallClient(descriptor)
        const attempt = browserAttempt({client, intentSha256: call.intentSha256, event: "Call", attemptId, contractAddress,
          profile: binding.profile, entrypoint: binding.entrypoint, ...spending(descriptor), approve,
          checkpoint: record => journal.saveTransaction("pair/call", record),
          async provider(operation, ...args) {
            if (operation === "chain.submit.v1") {
              failure = "browser_submission_failed"
              check(++broadcasts === 1)
              await privateValue(journal, 0n)
            }
            return providerReply(operation, ...args)
          },
          journal: {async reply(request, bytes) {
            if (request.operation === casOperation) {
              failure = "browser_conflict_failed"
              check(accepted && ++commits === 1)
              await privateValue(journal, 0n)
              check(!await journal.read("cas/" + attemptId))
            }
            return journal.reply(request, bytes)
          }}})
        return {
          attemptId, result: call.result,
          transaction: {async submit(options) {
            const receipt = await attempt.submit({...options, async onProgress(progress) {
              if (progress.phase === "Accepted") {
                const status = decode(client.status())
                check(!accepted && !commits && status.phase === "AwaitingCas" && status.durableAcknowledged)
                accepted = true
              }
              await options?.onProgress?.(progress)
            }})
            failure = "browser_finality_failed"
            const status = decode(client.status())
            check(status.phase === "Committed" && status.privateRevision === "r1" &&
              status.privateCommitted && status.privateAcknowledged && status.durableAcknowledged)
            inclusion = finality(status, "Call", receipt)
            return receipt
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
  check(submitted.receipt?.contractAddress === contractAddress &&
    submitted.receipt.transactionId !== deploymentReceipt.transactionId &&
    submitted.receipt.finalizedHeight > deploymentReceipt.finalizedHeight &&
    submitted.result?.amount === 14n && Object.keys(submitted.result).length === 1)
  failure = "browser_recovery_failed"
  check(broadcasts === 1 && commits === 1 && journal.casCounts.created === priorCounts.created + 1 &&
    journal.casCounts.cached === priorCounts.cached)
  const saved = await journal.read("pair/call")
  try {
    check(saved?.attemptId === attemptId && saved.transactionId === submitted.receipt.transactionId)
    await attemptRow(journal, saved, "Committed", "r0")
    const cas = await journal.read("cas/" + attemptId)
    check(cas?.committed === true && cas.revision === "r1")
  } finally { saved?.context.fill(0) }
  await privateValue(journal, 14n)
  return {inclusion, broadcasts, commits, resultChecked: true}
}

async function run() {
  const journal = await Journal.open(query.get("runId"))
  let target, state
  try {
    const resources = await assets()
    const initial = encode({state: resources.config.state})
    try { target = new BrowserContractTarget(resources.targetDescriptor,
      [resources.config.manifest], [resources.config.payloads], initial) }
    finally { initial.fill(0) }
    failure = "pair_deployment_failed"
    state = await deploy(resources, journal, target)
    const deployment = await journal.read("pair/deployment")
    failure = "pair_submit_failed"
    const call = await submit(resources, journal, target, state, deployment.receipt)
    return {passed: true, deployment: deployment.inclusion, call: call.inclusion,
      broadcasts: call.broadcasts, commits: call.commits, resultChecked: call.resultChecked}
  } finally {
    try { state?.free() }
    finally { target?.free(); journal.close() }
  }
}

run().then(result => postMessage(result), () => postMessage({passed: false, error: failure}))
