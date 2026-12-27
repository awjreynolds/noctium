// Propose one maintenance change, have the process outside this browser sign it, then fund,
// approve, checkpoint and broadcast it. The page ends this worker before the acknowledgement.
// Fresh workers then recover the change from IndexedDB. The browser never holds the owner's key.
import init, {BrowserContractTarget} from "./noctium_witness.js"
import {Journal, providerReply} from "./browser-localnet.js"
import {authorizeBrowserMaintenance, browserAttempt, browserMaintenanceAttempt} from "./transaction.mjs"

const EVENT = "Maintain"
const FUND = "funding.native.v1"
const SIGN = "approval.sign.v1"
const SUBMIT = "chain.submit.v1"
const CAS = "private_state.compare_exchange.v1"
const LOAD = "journal.load.v1"
const RECOVERY = [LOAD, "chain.observe.v1", "journal.persist.v1", CAS]

const utf8 = value => new TextEncoder().encode(value)
const encode = value => utf8(JSON.stringify(value))
const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
const hex = bytes => Array.from(bytes, value => value.toString(16).padStart(2, "0")).join("")
const unhex = text => Uint8Array.from(text.match(/../g) ?? [], pair => Number.parseInt(pair, 16))
const sha256 = async bytes => hex(new Uint8Array(await crypto.subtle.digest("SHA-256", bytes)))
const same = (left, right) => JSON.stringify(left) === JSON.stringify(right)
const forbidden = what => () => { throw Error("unexpected " + what) }

// Only the stage name leaves this worker. Errors can contain private values.
let stage = "setup"
function check(ok, message) { if (!ok) throw Error(message) }

async function refused(run, matches) {
  let caught
  try { await run() } catch (error) { caught = error }
  check(caught !== undefined && matches(caught), "missing refusal")
}
const sdkError = code => error => error?.name === "SdkError" && (code === undefined || error.code === code)
const invalidState = error => error === 3

async function asset(path) {
  const response = await fetch(path)
  check(response.ok, "missing asset")
  return new Uint8Array(await response.arrayBuffer())
}

async function bundle(name) {
  const manifest = await asset(`./bundles/${name}/manifest.json`)
  const payloads = decode(manifest).entries.map(({path}) => asset(`./bundles/${name}/${path}`))
  return {manifest, payloads: await Promise.all(payloads)}
}

async function openTarget(config, journal) {
  const bundles = await Promise.all(config.bundles.map(bundle))
  const target = await BrowserContractTarget.restoreDeployment(encode(config.target),
    bundles.map(({manifest}) => manifest), bundles.map(({payloads}) => payloads),
    encode(config.stateConfiguration), encode(config.client), encode(config.deployment),
    async attemptId => encode(await journal.reply({operation: LOAD}, utf8(attemptId))))
  check(target.contractAddress() === config.deployment.contractAddress, "restored another contract")
  return target
}

// Start IndexedDB from the finalized deployment and calls that this contract already has.
async function importRecords(journal, records) {
  for (const {attemptId, revision, immutableDigest, recordHex} of records) {
    const bytes = unhex(recordHex)
    const {identity, phase, cas} = decode(bytes)
    check(identity.attemptId === attemptId && phase === "Committed" && cas?.committed, "unfinished record")
    await journal.saveTransaction("attempt/" + attemptId,
      {revision: BigInt(revision), body: immutableDigest, digest: await sha256(bytes), bytes, phase})
    await journal.saveTransaction("cas/" + attemptId, cas)
  }
}

// Record each service an attempt uses. The test server counts broadcasts separately.
function services(journal, requests) {
  return {
    journal: {
      reply(request, bytes) {
        requests.push(request.operation)
        return journal.reply(request, bytes)
      }
    },
    provider(operation, ...rest) {
      requests.push(operation)
      return providerReply(operation, ...rest)
    }
  }
}

async function askOwner(signingBytes) {
  const response = await fetch("./sign", {
    method: "POST", mode: "same-origin", redirect: "error", cache: "no-store",
    headers: {"Content-Type": "application/json"},
    body: JSON.stringify({signingBytesHex: hex(signingBytes)})
  })
  check(response.ok, "missing owner reply")
  return unhex((await response.json()).signatureHex)
}

// Reuse the setup's namespace shape for a probe that must never reach the journal.
function probeSetup(setup, attemptId) {
  const id = hex(crypto.getRandomValues(new Uint8Array(32)))
  return {id, setup: encode(JSON.parse(JSON.stringify(setup).replaceAll(attemptId, id)))}
}

async function propose(config, journal) {
  const {attemptId, action, setup, call, spent, client: descriptor, target: {ttl, profile},
    deployment: {contractAddress}} = config
  const clientDescriptor = encode(descriptor)
  const {networkId, maxDust} = descriptor.policy
  stage = "import_records"
  await importRecords(journal, config.records)
  stage = "restore_target"
  const target = await openTarget(config, journal)
  stage = "check_keys"
  target.checkKeys(await asset("./srs"), 9, "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd")

  // Each accepted signature consumes a state, so refused approvals need a fresh one.
  async function calledState(from) {
    const requests = []
    const client = target.recoverClient(from.transactionId, clientDescriptor, encode(from.recoveryContext))
    try {
      await browserAttempt({client, profile, attemptId: from.attemptId, contractAddress, event: "Call",
        approve: forbidden("approval"), checkpoint: forbidden("checkpoint"), ...services(journal, requests)
      }).recover(from.transactionId)
      check(requests.every(operation => RECOVERY.includes(operation) && operation !== CAS), "call changed state")
      return client.takeState()
    } finally { client.free() }
  }
  const request = {target, action, ttl, profile, contractAddress, clientDescriptor}
  const refusals = []

  stage = "recover_call"
  let state = await calledState(call)
  let proposal, signature
  const seen = new Set()
  async function authorize(offered) {
    proposal = offered
    seen.add(await sha256(offered.signingBytes))
    signature = await askOwner(offered.signingBytes)
    return signature
  }
  const reuse = async () => signature
  for (const reason of ["foreignSigner", "alteredBytes"]) {
    stage = "refuse_" + reason
    // The next request opens with the same state, so a refusal has not consumed it.
    await refused(() => authorizeBrowserMaintenance({...request, state, setup: encode(setup), authorize}),
      sdkError("signing_refused"))
    refusals.push(reason)
  }
  stage = "owner_signature"
  const refusedFunding = probeSetup(setup, attemptId)
  let client = await authorizeBrowserMaintenance({...request, state, setup: refusedFunding.setup, authorize})
  await refused(() => target.proposeMaintenance(state, encode({abiVersion: 1, ttl, action})), invalidState)
  check(seen.size === 1 && seen.has(proposal.signingBytesSha256), "signing bytes changed")

  // Fund and approve a probe that must stop before its checkpoint and leave the journal alone.
  async function refuseAttempt(probe, id, approve, code, nativeError) {
    const requests = []
    try {
      await refused(() => browserMaintenanceAttempt({client: probe, profile, attemptId: id, contractAddress,
        networkId, maxDust, intentSha256: decode(probe.status()).intentSha256, approve, checkpoint: forbidden("checkpoint"), ...services(journal, requests)}).submit(), sdkError(code))
      if (nativeError) check(decode(probe.poll()).error === nativeError, "refused for another reason")
      check(!requests.includes(SUBMIT) && !requests.includes(CAS), "refused attempt changed the ledger or state")
      for (const key of ["attempt/" + id, "state/maintenance-" + id])
        check(await journal.read(key) === undefined, "refused attempt reached the journal")
    } finally { probe.free() }
  }
  async function refuseApproval(probe, id, denied) {
    const asked = []
    await refuseAttempt(probe, id, ({operation}) => { asked.push(operation); return operation !== denied },
      "signing_refused")
    check(asked.at(-1) === denied, "approval continued")
  }
  stage = "refuse_funding"
  await refuseApproval(client, refusedFunding.id, FUND)
  refusals.push("fundingApproval")
  stage = "refuse_signing"
  const refusedSigning = probeSetup(setup, attemptId)
  state = await calledState(call)
  client = await authorizeBrowserMaintenance({...request, state, setup: refusedSigning.setup, authorize: reuse})
  await refuseApproval(client, refusedSigning.id, SIGN)
  refusals.push("signingApproval")

  if (spent) {
    // The current signature covers this change, not the earlier update at the earlier counter.
    stage = "refuse_crossed_update"
    const old = {...request, action: spent.action, state: await calledState(spent.call)}
    const probe = probeSetup(setup, attemptId)
    await refused(() => authorizeBrowserMaintenance({...old, setup: probe.setup, authorize: reuse}),
      sdkError("signing_refused"))
    refusals.push("crossedUpdate")
    // The old signature still matches the old state. Rust applies the funded transaction to
    // the current chain state and must refuse the repeated update before asking for a signature.
    stage = "refuse_spent_update"
    client = await authorizeBrowserMaintenance({...old, setup: probe.setup,
      authorize: async () => unhex(spent.signatureHex)})
    const asked = []
    await refuseAttempt(client, probe.id, ({operation}) => { asked.push(operation); return true }, undefined,
      "noctium_client_InvalidTransaction")
    check(same(asked, [FUND]), "spent update reached the signer")
    refusals.push("spentUpdate")
  }

  stage = "authorize"
  state = await calledState(call)
  client = await authorizeBrowserMaintenance({...request, state, setup: encode(setup), authorize: reuse})
  const {signingBytes, contractAddress: _, ...facts} = proposal
  const approvals = [], requests = []
  const {journal: store, provider} = services(journal, requests)
  let checkpoint
  stage = "submit"
  await browserMaintenanceAttempt({client, profile, attemptId, contractAddress, networkId, maxDust, intentSha256: decode(client.status()).intentSha256, journal: store,
    async provider(operation, ...rest) {
      const reply = await provider(operation, ...rest)
      if (operation !== SUBMIT) return reply
      check(checkpoint && reply.kind === "submitted" && reply.status === "broadcast", "missing broadcast")
      // The node has the transaction. The page ends this worker, so Rust never learns that.
      self.postMessage({checkpoint,
        proposal: {...facts, signingBytesHex: hex(signingBytes), ttl: String(ttl), approvals, refusals}})
      return new Promise(() => {})
    },
    approve({operation}) { approvals.push(operation); return true },
    async checkpoint({context, ...record}) {
      const saved = {...record, context: decode(context)}
      await journal.saveTransaction("checkpoint", saved)
      checkpoint = saved
    }
  }).submit()
  throw Error("the broadcast was acknowledged")
}

// The recovered handle must refuse to submit while the outcome is still unknown.
async function refuseResubmission(client, journal, phase) {
  try {
    const request = decode(client.request())
    check(request.operation === LOAD, "recovery did not reload the journal")
    client.complete(request.requestId, encode(await journal.reply(request, client.privateRequest())))
    check(decode(client.poll()).phase === phase, "recovery changed the phase")
    await refused(() => client.command("submit"), invalidState)
    await refused(() => client.command("prepare"), invalidState)
  } finally { client.free() }
}

function observation(status, result) {
  const {receipt} = status
  check(status.phase === "Committed" && status.durableAcknowledged && status.privateAcknowledged &&
    status.privateCommitted && status.privateRevision === "r1" && status.event === EVENT, "incomplete commit")
  const {event, transactionId, intentId, contractAddress, height, blockHash, finalizedHeight, finalizedHash,
    extrinsicHash, extrinsicIndex, contractStateSha256, contractStateBytes} = receipt
  check(result.transactionId === transactionId && result.contractAddress === contractAddress &&
    result.finalizedHeight === BigInt(height) && result.finalizedHash === blockHash &&
    result.contractStateSha256 === contractStateSha256, "the SDK receipt differs from Rust")
  return {event, transactionId, intentId, contractAddress, height, blockHash, finalizedHeight, finalizedHash,
    extrinsicHash, extrinsicIndex, contractStateSha256, contractStateBytes}
}

async function recover(config, journal) {
  const {attemptId, client: descriptor, target: {profile}, deployment: {contractAddress}} = config
  const attemptKey = "attempt/" + attemptId, stateKey = "state/maintenance-" + attemptId
  stage = "recover_checkpoint"
  const {context, transactionId, ...identity} = await journal.read("checkpoint")
  check(identity.attemptId === attemptId && identity.contractAddress === contractAddress && identity.event === EVENT,
    "another checkpoint")
  const before = await journal.read(attemptKey)
  const resumePhase = before.phase
  check(["Submitted", "Committed"].includes(resumePhase), "unexpected durable phase")
  const settled = resumePhase === "Committed"
  check((await journal.read(stateKey))?.revision === (settled ? 1n : undefined), "unexpected private state")
  stage = "recover_target"
  const target = await openTarget(config, journal)
  const open = () => target.recoverMaintenance(transactionId, encode(descriptor), encode(context))
  stage = "recover_submit_refusal"
  await refuseResubmission(open(), journal, resumePhase)

  stage = "recover_observe"
  const requests = [], client = open()
  try {
    const result = await browserAttempt({client, profile, attemptId, contractAddress, event: EVENT,
      approve: forbidden("approval"), checkpoint: forbidden("checkpoint"), ...services(journal, requests)
    }).recover(transactionId)
    stage = "recover_receipt"
    const observed = observation(decode(client.poll()), result)
    const state = client.receiptState()
    check(state.length === observed.contractStateBytes && await sha256(state) === observed.contractStateSha256,
      "finalized state differs from its receipt")
    client.takeState().free()
    await refused(() => client.takeState(), invalidState)
    stage = "recover_journal"
    check(requests.every(operation => RECOVERY.includes(operation)), "recovery used another service")
    const casRequests = requests.filter(operation => operation === CAS).length
    check(casRequests === (settled ? 0 : 1), "wrong private commit count")
    const after = await journal.read(attemptKey)
    check(after.phase === "Committed" && (await journal.read(stateKey))?.revision === 1n, "missing private commit")
    if (settled)
      check(after.revision === before.revision && after.digest === before.digest, "replay changed the journal")
    return {observation: {attemptId, resumePhase, casRequests, ...observed},
      record: {revision: String(after.revision), recordHex: hex(after.bytes)}}
  } finally { client.free() }
}

const parameters = new URL(import.meta.url).searchParams
try {
  await init()
  const config = decode(await asset("./config.json"))
  const journal = await Journal.open(parameters.get("runId"))
  self.postMessage(await (parameters.get("stage") === "propose" ? propose : recover)(config, journal))
} catch { self.postMessage({error: stage}) }
