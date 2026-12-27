import {checkFreshReply} from "./fresh-reply.mjs"
import init, {AuthenticatedWitness} from "./noctium_witness.js"
import {proveTransaction} from "./transaction.mjs"
import {scalarFixture} from "./scalar-fixture.mjs"
import {binding} from "./TypedWitness.ScalarWitness.claim.js"
import {Journal, chainParameters, recoverTransaction, submitLocalnet} from "./browser-localnet.js"

const encode = value => new TextEncoder().encode(JSON.stringify(value))
const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
const seed = "237"
const revision = "private-revision-57238694201735619"
class CheckFailure extends Error {}
function check(ok, reason) { if (!ok) throw new CheckFailure(reason) }
function inspect(value) {
  const text = value instanceof Uint8Array ? new TextDecoder().decode(value) : JSON.stringify(value)
  check(!text.includes(JSON.stringify(seed)) && !text.includes(revision), "private seed")
  return value
}
function refused(run) {
  try { run() } catch (status) { if (status === 3) return }
  throw new CheckFailure("mixed witness modes")
}
async function asset(path) {
  const response = await fetch(path)
  check(response.ok, "fixture")
  return new Uint8Array(await response.arrayBuffer())
}

async function fresh(runId) {
  await init()
  const manifest = await asset("./bundle/manifest.json")
  const payloads = await Promise.all(decode(manifest).entries.map(entry => asset("./bundle/" + entry.path)))
  const {trustedManifestSha256, proofParametersSha256, k, ttl, state} = scalarFixture
  const descriptor = encode({abiVersion: 1, profile: binding.profile, trustedManifestSha256,
    proofParametersSha256, k, ttl: runId ? Math.floor(Date.now() / 1000) + 1800 : ttl})
  const hostContext = {...scalarFixture.hostContext, baseRevision: runId ? "r0" : revision, attemptId: "a".repeat(64)}
  const config = {binding, manifest, payloads, hostContext}
  const parameters = runId ? await chainParameters() : await asset("./chain.params")
  const srs = await asset("./srs")
  function start() {
    const begin = encode({abiVersion: 1, hostContext, inputs: {expected: "14", seed}})
    try { return new AuthenticatedWitness(descriptor, manifest, payloads, parameters, srs, encode({state}), begin) }
    finally { begin.fill(0) }
  }
  const evaluation = start()
  try {
    inspect(evaluation.advance())
    refused(() => evaluation.advanceTransaction())
  } finally { evaluation.free() }
  const witness = start()
  const calls = []
  let retried = false, completed = false
  try {
    const adapter = {
      advanceTransaction() {
        const bytes = inspect(witness.advanceTransaction())
        const step = decode(bytes)
        if (step.status === "completed") {
          check(step.abiVersion === 1 && Object.keys(step).length === 2, "completion shape")
          refused(() => witness.advance())
          completed = true
        }
        return bytes
      },
      privateRequest: () => witness.privateRequest(),
      resume: bytes => inspect(witness.resume(bytes)),
      prepareProof: () => witness.prepareProof()
    }
    const startTime = performance.now()
    const output = await proveTransaction(adapter, config, {async respond(name, args, identity) {
      calls.push(name)
      if (name === "cache") return "1"
      check(name === "lookup" && args.seed === seed, "private lookup")
      if (!retried) {
        const pending = decode(adapter.advanceTransaction())
        check(pending.request.requestId === identity.requestId &&
          pending.request.attemptId === identity.attemptId, "lost reply")
        retried = true
      }
      return "14"
    }})
    try {
      check(completed && retried && calls.join() === "cache,cache,lookup,cache,lookup", "callback schedule")
      check(output.result === null && inspect(output.proved.publicIntent()).length > 0, "public proof")
      check(/^[a-f0-9]{64}$/.test(output.intentSha256), "intent")
      if (runId) {
        await submitLocalnet(output.proved, runId, hostContext.attemptId, {
          k, proofMs: Math.round(performance.now() - startTime), publicIntentBytes: output.proved.publicIntent().length,
          entrypoint: "TypedWitness.ScalarWitness.claim", profile: binding.profile,
          manifestSha256: trustedManifestSha256, parametersSha256: proofParametersSha256
        }, async () => {
          const cut = {cut: "broadcast"}
          checkFreshReply(cut, false)
          self.postMessage(cut)
          await new Promise(() => {})
        })
        throw new CheckFailure("broadcast answer delivered")
      }
      const setup = encode({hostContext: {
        protocolVersion: 1, namespace: "deployment", baseRevision: "r0", attemptId: "b".repeat(64),
        capabilities: [{id: "setup", namespace: "deployment", keyPrefix: "cache/",
          operations: ["private_state.compare_exchange.v1"]}],
        operations: [], providers: [], commitCapability: "setup"
      }, stages: []})
      let client
      try {
        client = output.proved.startDeploymentClient(await asset("./client.json"), setup)
        const status = decode(inspect(client.status()))
        check(status.intentSha256 === output.deploymentIntentSha256, "deployment intent")
        inspect(client.command("prepare"))
        check(decode(inspect(client.request())).operation === "chain.snapshot.v1", "snapshot")
        return inspect({intentSha256: output.intentSha256})
      } finally {
        setup.fill(0)
        client?.free()
      }
    } finally { output.proved.free() }
  } finally { witness.free() }
}

async function checkpointDigest(record) {
  const digest = await crypto.subtle.digest("SHA-256", encode(record))
  return Array.from(new Uint8Array(digest), byte => byte.toString(16).padStart(2, "0")).join("")
}

async function run({id, recover, live}) {
  if (live) {
    if (!recover) return fresh(id)
    await init()
    return recoverTransaction(id)
  }
  const db = await Journal.open(id)
  try {
    if (recover) {
      const record = inspect(await db.read("checkpoint"))
      check(Object.keys(record).length === 1 && /^[a-f0-9]{64}$/.test(record.intentSha256), "checkpoint")
      check(await checkpointDigest(record) === recover, "changed checkpoint")
      return {recovered: true}
    }
    const result = await fresh()
    await db.saveTransaction("checkpoint", result)
    self.postMessage(inspect({cut: "persisted", digest: await checkpointDigest(result)}))
    await new Promise(() => {})
  } finally { db.close() }
}

if (typeof WorkerGlobalScope !== "undefined") {
  self.onmessage = async ({data}) => {
    try {
      const reply = inspect(await run(inspect(data)))
      if (data.live) checkFreshReply(reply, data.recover)
      self.postMessage(reply)
    }
    catch (error) { self.postMessage({failure: error instanceof CheckFailure ? error.message : "worker failure"}) }
  }
} else {
  const live = new URL(location.href).searchParams.has("localnet")
  const id = crypto.randomUUID().replaceAll("-", "")
  async function attempt(recover) {
    const worker = new Worker(import.meta.url, {type: "module"})
    try {
      const reply = await new Promise((resolve, reject) => {
        worker.onmessage = ({data}) => resolve(data)
        worker.onerror = () => reject(Error("worker"))
        worker.postMessage(inspect({id, recover, live}))
      })
      inspect(reply)
      if (live) {
        checkFreshReply(reply, recover)
        return reply
      }
      check(recover ? reply.recovered === true : reply.cut === "persisted" && /^[a-f0-9]{64}$/.test(reply.digest),
        reply.failure ?? "worker reply")
      return reply.digest
    } finally { worker.terminate() }
  }
  try {
    const digest = await attempt(false)
    const report = await attempt(live ? true : digest)
    const result = live ? {...report, workerRestarted: true, lostBroadcastReply: true} : {fresh: true, recovered: true}
    await fetch("/result", {method: "POST", headers: {"Content-Type": "application/json"}, body: JSON.stringify(inspect(result))})
  } catch (error) {
    await fetch("/result", {method: "POST", headers: {"Content-Type": "application/json"}, body: JSON.stringify({failure: error instanceof CheckFailure ? error.message : "worker failure"})})
  } finally { indexedDB.deleteDatabase("noctium-localnet-" + id) }
}
