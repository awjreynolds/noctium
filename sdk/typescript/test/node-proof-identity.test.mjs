// Run the real Node proof worker against the checked control fixture. Replace
// only the addon to vary public and private request fields independently.
import assert from "node:assert/strict"
import {createHash} from "node:crypto"
import {once} from "node:events"
import {mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync} from "node:fs"
import {join} from "node:path"
import {test} from "node:test"
import {fileURLToPath} from "node:url"
import {isMainThread, Worker, workerData} from "node:worker_threads"
import {k7} from "./proof/k7.mjs"

const encode = value => Buffer.from(JSON.stringify(value))
const sha = bytes => createHash("sha256").update(bytes).digest("hex")
const attemptId = "a".repeat(64)
const other = "b".repeat(64)
const identity = {protocolVersion: 2, attemptId, requestId: "18446744073709551615",
  name: "lookup", operation: "noctium.lookup.v1", capability: "lookup"}
const request = {...identity, schema: "UIntRange<256>", arguments: [{name: "seed", type: "UIntRange<256>"}]}
const hidden = {...identity, namespace: "noctium", arguments: {seed: "7"}, invocationWrites: {private: "excluded"}}

// The worker loads this module through createRequire as its test addon.
let raw, resumed
export function loadRuntime() {}
export function contextBegin() { return 1 }
export function controlBegin() { return 2 }
export function controlAdvance() {
  if (resumed) {
    assert.ok(resumed.every(byte => byte === 0))
    return encode({status: "completed", ...workerData.completion})
  }
  return encode({abiVersion: workerData.abi, status: "need_host", request: workerData.publicRequest})
}
export function controlPrivate() {
  raw = encode(workerData.hidden)
  return raw
}
export function controlResume(_, bytes) {
  assert.deepEqual(JSON.parse(bytes), {
    attemptId, requestId: identity.requestId, protocolVersion: 2, operation: identity.operation,
    capability: identity.capability, schema: request.schema, outcome: "value", value: "14"
  })
  resumed = bytes
  return encode({})
}
export function proofBegin() { return 3 }
export function proofAdvance() {
  return encode({status: "need_proof", requestId: 7, operation: "prove", capability: "host.prover", profile: "test"})
}
export function proofRequest() { return 4 }
export function localProve() { return 5 }
export function proofResume() {
  return encode({status: "proved", publicIntentHex: "01", publicIntentSha256: sha(Buffer.from([1]))})
}
export function controlFree() { workerData.effects[0]++ }
export function contextFree() {
  workerData.effects[1]++
  if (raw) workerData.effects[2] = raw.every(byte => byte === 0) ? 1 : 2
}
export function proofFree() {
  workerData.effects[3]++
  if (raw) workerData.effects[2] = raw.every(byte => byte === 0) ? 1 : 2
}

function fixture(t) {
  const root = fileURLToPath(new URL("../../../build/experiments/", import.meta.url))
  mkdirSync(root, {recursive: true})
  const dir = mkdtempSync(join(root, "node-proof-identity."))
  t.after(() => rmSync(dir, {recursive: true, force: true}))
  function artifact(role, path, suffix) {
    const bytes = readFileSync(new URL(
      "../../../runtime/tests/fixtures/witness/321/TypedWitness.ScalarWitness.claim." + suffix, import.meta.url))
    mkdirSync(join(dir, role), {recursive: true})
    writeFileSync(join(dir, path), bytes)
    return {path, sha256: sha(bytes)}
  }
  const binding = {profile: "midnight-ledger-9-zkir-3.2.1", contract: "TypedWitness.ScalarWitness", entrypoint: "claim"}
  const manifest = encode({profile: binding.profile, entries: [
    artifact("plan", "plan/entrypoint.impact.json", "impact.json"),
    artifact("witness", "witness/entrypoint.control.json", "witness.control.json")
  ]})
  writeFileSync(join(dir, "manifest.json"), manifest)
  const srsPath = join(dir, "srs")
  writeFileSync(srsPath, "stub")
  return {...k7, binding, addonPath: fileURLToPath(import.meta.url), bundleDirectory: dir,
    srsPath, trustedManifestSha256: sha(manifest), proofParametersSha256: sha("stub")}
}

if (isMainThread) test("Node checks pinned callback identity before requesting and disclosing private arguments",
  {timeout: 15000}, async t => {
    const config = fixture(t)
    const error = {kind: "error", code: "invalid_reply"}
    async function start(pub = {}, priv = {}, startup = {}, abi = 1, validReply = false, completion = {abiVersion: 1}) {
      const effects = new Uint8Array(new SharedArrayBuffer(4))
      const worker = new Worker(new URL("../../node/proof-worker.mjs", import.meta.url), {
        workerData: {...config, effects, abi, completion, publicRequest: {...request, ...pub}, hidden: {...hidden, ...priv},
          hostContext: {...k7.hostContext, attemptId, ...startup}}
      })
      const messages = []
      worker.on("message", message => {
        messages.push(message)
        if (message.kind === "witness")
          worker.postMessage({kind: "reply", requestId: message.request.requestId,
            attemptId: validReply ? attemptId : other, value: "14"})
      })
      const [exit] = await once(worker, "exit")
      assert.equal(exit, 0)
      return {messages, effects: [...effects]}
    }
    const early = {messages: [error], effects: [1, 1, 0, 0]}
    const late = {messages: [error], effects: [1, 1, 1, 0]}
    for (const change of [{attemptId: other}, {name: "cache"}, {protocolVersion: 1},
      {operation: "private_state.read.v1"}, {capability: "private"}, {schema: "Bool"},
      {arguments: []}, {arguments: [{name: "other", type: "UIntRange<256>"}]},
      {arguments: [{name: "seed", type: "Bool"}]}, {arguments: [{...request.arguments[0], extra: true}]}]) {
      assert.deepEqual(await start(change), early)
    }
    for (const requestId of [undefined, 1, "01", "0", "18446744073709551616"]) {
      assert.deepEqual(await start({requestId}, {requestId}), early)
    }
    assert.deepEqual(await start({}, {}, {}, 2), early)
    assert.deepEqual(await start({}, {}, {attemptId: other}), early)
    const bad = {attemptId: "not-a-digest"}
    assert.deepEqual(await start(bad, bad, bad), early)
    for (const change of [{attemptId: other}, {attemptId: undefined}, {requestId: "1"}, {name: "cache"},
      {protocolVersion: 1}, {namespace: "other"}, {operation: "private_state.read.v1"}, {capability: "private"},
      {arguments: {wrong: "7"}}, {arguments: {seed: "7", extra: "excluded"}}, {arguments: []}]) {
      assert.deepEqual(await start({}, change), late)
    }
    const cache = {name: "cache", operation: "private_state.read.v1", capability: "private"}
    const read = key => start({...cache, arguments: []}, {...cache, arguments: {key}})
    assert.deepEqual(await read("cache/other"), late)
    const accepted = await read("cache/last")
    assert.deepEqual(accepted.messages[0].args, {key: "cache/last"})
    assert.deepEqual(accepted.messages[1], error)
    const {requestId, operation, capability} = request
    const witness = {kind: "witness", name: "lookup", args: {seed: "7"}, request: {attemptId, requestId, operation, capability}}
    assert.deepEqual(await start(), {messages: [witness, error], effects: [1, 1, 1, 0]})
    for (const completion of [{}, {abiVersion: 2}]) {
      assert.deepEqual(await start({}, {}, {}, 1, true, completion), {
        messages: [witness, error], effects: [1, 1, 1, 0]
      })
    }
    assert.deepEqual(await start({}, {}, {}, 1, true), {
      messages: [witness, {kind: "proving"}, {kind: "verified", publicIntent: Uint8Array.of(1)}],
      effects: [0, 0, 1, 1]
    })
  })
