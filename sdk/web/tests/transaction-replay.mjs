import init, {AuthenticatedWitness, BrowserClient} from "./noctium_witness.js"
import {Journal, providerReply} from "./browser-localnet.js"
import {browserAttempt, proveTransaction} from "./transaction.mjs"
import {binding} from "./TypedWitness.ScalarWitness.claim.js"
import {recoverClaim} from "./recover.js"
import {runFresh} from "./app.js"
import {k7, planSha256, receiptIdentity} from "./k7.mjs"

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

// Lose the first IndexedDB acknowledgement and the later network acknowledgement
// in one call. Only Rust can request the second persist. Never retry submit here.
function lostAcknowledgements(options) {
  const {journal, attemptId} = options
  const key = "attempt/" + attemptId
  let first, transactionId, initialRequests = 0, broadcasts = 0, retried = false
  const attempt = browserAttempt({...options, dropSubmitAcknowledgement: true,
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
      }
      return options.provider(operation, ...args)
    }
  })
  return {
    async submit() {
      try { return await attempt.submit() }
      finally {
        const stored = await journal.read(key)
        stored?.bytes.fill(0)
        check(retried && initialRequests === 2 && broadcasts === 1 &&
          stored?.phase === "Uncertain" && stored.revision === 3n &&
          !await journal.read("cas/" + attemptId), "wrong durable uncertainty")
        await journal.saveTransaction("initialRetry", {attemptId, transactionId})
      }
    }
  }
}

async function begin(descriptor, journal, dropAck) {
  const manifest = await asset("./bundle/manifest.json")
  const payloads = await Promise.all(decode(manifest).entries.map(row => asset("./bundle/" + row.path)))
  const attemptId = id()
  const config = {...k7, manifest, payloads, srs: await asset("./srs"), binding,
    ttl: Math.floor(Date.now() / 1000) + 1800, hostContext: {...k7.hostContext, attemptId}}
  let proved
  try {
    let preparedInputs, head
    const scenario = await runFresh(async prepare => {
      failure = "browser_witness_failed"
      await prepare({async prove(call) {
        check(JSON.stringify(call.public) === '{"expected":"14"}', "public projection")
        preparedInputs = JSON.stringify([call.public, call.private])
        proved = await proveTransaction(AuthenticatedWitness, config, call)
        return {publicIntent: proved.publicIntent(), result: null}
      }})
      failure = "browser_deployment_failed"
      const deployId = id()
      const setup = encode({hostContext: {
        protocolVersion: 1, namespace: "deployment", baseRevision: "r0", attemptId: deployId,
        capabilities: [{id: "setup", namespace: "deployment", keyPrefix: "cache/",
          operations: ["private_state.compare_exchange.v1"]}],
        operations: [], providers: [], commitCapability: "setup"
      }, stages: []})
      const deploy = proved.startDeploymentClient(descriptor, setup)
      const contractAddress = decode(deploy.status()).contractAddress
      const common = {contractAddress, profile: binding.profile, journal, provider: providerReply,
        approve: async request => ["funding.native.v1", "approval.sign.v1"].includes(request.operation)}
      return {
        async deploy(args) {
          check(Object.keys(args).length === 0, "unexpected constructor arguments")
          try {
            return await browserAttempt({...common, client: deploy, event: "Deploy", attemptId: deployId,
              checkpoint: async record => journal.saveTransaction("deployment", record)}).submit()
          } finally { deploy.free() }
        },
        async submit(input) {
          failure = "browser_signing_failed"
          check(preparedInputs === JSON.stringify([input.public, input.private]), "crossed inputs")
          preparedInputs = undefined
          const call = proved.startCallClient(descriptor)
          try {
            const options = {...common, client: call, event: "Call", attemptId,
              checkpoint: async record => journal.saveTransaction("checkpoint", record)}
            const refused = browserAttempt({...options, approve: async req => req.operation === "funding.native.v1"})
            await refused.submit().then(() => check(false, "approval bypass"), error =>
              check(error.code === "signing_refused", "wrong refusal"))
            check(!await journal.read("attempt/" + attemptId), "refusal persisted")
            failure = "browser_submission_failed"
            const sending = dropAck ? lostAcknowledgements(options) : browserAttempt(options)
            try {
              const receipt = await sending.submit()
              head = decode(call.status()).receipt.finalizedHeight
              return {receipt, result: null}
            } catch (error) {
              check(decode(call.status()).phase === "Uncertain" && call.detachable(), "missing durable uncertainty")
              check(!await journal.read("state/noctium"), "early commit")
              throw error
            }
          } finally { call.free() }
        }
      }
    }, attemptId, dropAck)
    if (!dropAck) await journal.saveTransaction("acknowledged", {head, identity: receiptIdentity(scenario.receipt)})
    return {restart: true}
  } finally { proved?.free() }
}

async function observeOnly(operation, ...args) {
  check(operation === "chain.observe.v1", "unexpected recovery provider")
  return providerReply(operation, ...args)
}

async function resume(descriptor, journal, dropAck) {
  failure = "browser_recovery_failed"
  const record = await journal.read("checkpoint")
  const {attemptId, transactionId, contractAddress, event, context} = record
  const retryMarker = await journal.read("initialRetry")
  const lostInitialPersistAcknowledgementRecovered = retryMarker?.attemptId === attemptId &&
    retryMarker?.transactionId === transactionId
  check(dropAck ? lostInitialPersistAcknowledgementRecovered : retryMarker === undefined, "wrong retry marker")
  const acknowledged = await journal.read("acknowledged")
  check(dropAck ? acknowledged === undefined : !!acknowledged, "wrong acknowledgement record")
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
  let client
  let stalePrivateRevisionRejected = false
  try {
    if (dropAck) {
      failure = "browser_conflict_failed"
      await journal.checkStalePrivateRevision(attemptId, async copy => {
        const stale = BrowserClient.recover(descriptor, context)
        try {
          const attempt = browserAttempt({...recovery, client: stale, journal: copy})
          await attempt.recover(transactionId).then(() => check(false, "stale private commit"), error =>
            check(error.code === "conflicted" && error.attemptId === attemptId, "wrong private conflict"))
        } finally { stale.free() }
      })
      stalePrivateRevisionRejected = true
      failure = "browser_recovery_failed"
    }
    client = BrowserClient.recover(descriptor, context)
  } finally { context.fill(0) }
  try {
    let checked = false
    const attempt = browserAttempt({
      ...recovery, client,
      journal: {async reply(request, bytes) {
        if (request.operation === "private_state.compare_exchange.v1") {
          await journal.rejectBeforeMutation(attemptId)
          checked = true
        }
        return journal.reply(request, bytes)
      }}
    })
    const plan = await asset("./bundle/plan/entrypoint.impact.json")
    const receipt = await recoverClaim({
      attemptId, transactionId, contractAddress, planSha256, recover: attempt.recover,
      readCell: request => decode(client.receiptCell(encode(request), plan))
    })
    failure = "browser_finality_failed"
    const observedHead = decode(client.status()).receipt.finalizedHeight
    check(dropAck || (acknowledged.identity === receiptIdentity(receipt) &&
      BigInt(observedHead) > BigInt(acknowledged.head)),
      "recovery changed acknowledged finality")
    const expected = dropAck ? 1 : 0
    check(checked === dropAck && journal.casCounts.created === expected, "wrong recovery CAS count")
    await journal.rejectMismatchedReceipt(attemptId)
    failure = "browser_retry_failed"
    const retry = await attempt.recover(transactionId)
    const state = await journal.read("state/noctium")
    check(receiptIdentity(retry) === receiptIdentity(receipt) && state?.revision === 1n &&
      state.values["cache/last"]?.value === "14" && journal.casCounts.created === expected, "duplicate commit")
    const digest = hex(new Uint8Array(await crypto.subtle.digest("SHA-256", client.receiptState())))
    check(digest === receipt.contractStateSha256, "wrong finalized state")
    return {passed: true, manifestSha256: k7.trustedManifestSha256, planSha256,
      acknowledgedHead: acknowledged?.head ?? null, observedHead,
      finalizedHeight: String(receipt.finalizedHeight), digest,
      recovered: true, privateCommits: Number(state.revision), staleRejected: checked,
      stalePrivateRevisionRejected, lostInitialPersistAcknowledgementRecovered, dropAck}
  } finally { client.free() }
}

async function run() {
  const {dropAck} = await (await fetch("./mode.json")).json()
  check(typeof dropAck === "boolean", "invalid scenario")
  await init()
  const query = new URLSearchParams(location.search)
  const journal = await Journal.open(query.get("runId"))
  try {
    const descriptor = await asset("./client.json")
    return await (query.has("resume") ? resume : begin)(descriptor, journal, dropAck)
  } finally { journal.close() }
}
run().then(post => postMessage(post), () => postMessage({passed: false, error: failure}))
