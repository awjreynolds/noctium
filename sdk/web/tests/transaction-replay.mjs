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
const dropAck = (await (await fetch("./mode.json")).json()).dropAck
async function begin(descriptor, journal) {
  const manifest = await asset("./bundle/manifest.json")
  const payloads = await Promise.all(decode(manifest).entries.map(row => asset("./bundle/" + row.path)))
  const attemptId = id()
  const config = {...k7, manifest, payloads, srs: await asset("./srs"), binding,
    ttl: Math.floor(Date.now() / 1000) + 1800, hostContext: {...k7.hostContext, attemptId}}
  let proved
  try {
    let preparedInputs
    const scenario = await runFresh(async prepare => {
      await prepare({async prove(call) {
        check(JSON.stringify(call.public) === '{"expected":"14"}', "public projection")
        preparedInputs = JSON.stringify([call.public, call.private])
        proved = await proveTransaction(AuthenticatedWitness, config, call)
        return {publicIntent: proved.publicIntent(), result: null}
      }})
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
            const sending = browserAttempt({...options, dropSubmitAcknowledgement: dropAck})
            try {
              return {receipt: await sending.submit(), result: null}
            } catch (error) {
              check(decode(call.status()).phase === "Uncertain" && call.detachable(), "missing durable uncertainty")
              check(!await journal.read("state/noctium"), "early commit")
              throw error
            }
          } finally { call.free() }
        }
      }
    }, attemptId, dropAck)
    if (!dropAck) await journal.saveTransaction("acknowledged", receiptIdentity(scenario.receipt))
    return {restart: true}
  } finally { proved?.free() }
}

async function resume(descriptor, journal) {
  const record = await journal.read("checkpoint")
  const {attemptId, transactionId, contractAddress, event, context} = record
  const client = BrowserClient.recover(descriptor, context)
  context.fill(0)
  try {
    let checked = false
    const attempt = browserAttempt({
      profile: binding.profile, client, attemptId, contractAddress, event,
      approve: async () => false,
      async provider(operation, ...args) {
        check(operation === "chain.observe.v1", "unexpected recovery provider")
        return providerReply(operation, ...args)
      },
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
    const acknowledged = await journal.read("acknowledged")
    check(dropAck ? acknowledged === undefined : acknowledged === receiptIdentity(receipt),
      "recovery changed acknowledged finality")
    const expected = dropAck ? 1 : 0
    check(checked === dropAck && journal.casCounts.created === expected, "wrong recovery CAS count")
    await journal.rejectMismatchedReceipt(attemptId)
    const retry = await attempt.recover(transactionId)
    const state = await journal.read("state/noctium")
    check(receiptIdentity(retry) === receiptIdentity(receipt) && state?.revision === 1n &&
      state.values["cache/last"]?.value === "14" && journal.casCounts.created === expected, "duplicate commit")
    const digest = hex(new Uint8Array(await crypto.subtle.digest("SHA-256", client.receiptState())))
    check(digest === receipt.contractStateSha256, "wrong finalized state")
    return {passed: true, manifestSha256: k7.trustedManifestSha256, planSha256,
      finalizedHeight: String(receipt.finalizedHeight), digest,
      recovered: true, privateCommits: Number(state.revision), staleRejected: checked, dropAck}
  } finally { client.free() }
}

async function run() {
  await init()
  const query = new URLSearchParams(location.search)
  const journal = await Journal.open(query.get("runId"))
  try {
    const descriptor = await asset("./client.json")
    return await (query.has("resume") ? resume : begin)(descriptor, journal)
  } finally { journal.close() }
}
run().then(post => postMessage(post), error => postMessage({passed: false,
  error: error.code ?? error.message ?? "WASM error"}))
