import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
import {join, resolve} from "node:path"
import {test} from "node:test"
import {pathToFileURL} from "node:url"
import {k7} from "../../../sdk/typescript/test/proof/k7.mjs"

// Run with Node 24 and local outputs from sdk/web/package.sh and the K7 replay:
// node runtime/web/tests/retained-target.mjs WASM_DIRECTORY K7_WEB_DIRECTORY
const [wasmDirectory, fixture] = process.argv.slice(2)
assert.ok(wasmDirectory && fixture, "expected the WASM and K7 web directories")
const {initSync, BrowserContractTarget, BrowserContractState} =
  await import(pathToFileURL(resolve(wasmDirectory, "noctium_witness.js")))
initSync({module: readFileSync(join(wasmDirectory, "noctium_witness_bg.wasm"))})

const bundle = join(fixture, "bundle")
const manifest = readFileSync(join(bundle, "manifest.json"))
const payloads = JSON.parse(manifest).entries.map(({path}) => readFileSync(join(bundle, path)))
const profile = "midnight-ledger-9-zkir-3.2.1"
const targetDescriptor = {
  abiVersion: 1, profile, ttl: k7.ttl,
  operations: [{trustedManifestSha256: k7.trustedManifestSha256}]
}
const encode = value => new TextEncoder().encode(JSON.stringify(value))
const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
const invalidArgument = error => error === 1
const invalidState = error => error === 3
const invalidResponse = error => error === 4

function openTarget({descriptor = targetDescriptor, manifests = [manifest], bundles = [payloads]} = {}) {
  return new BrowserContractTarget(encode(descriptor), manifests, bundles, encode({state: k7.state}))
}

test("retained WASM target authenticates the complete operation map", () => {
  assert.throws(() => openTarget({manifests: []}), invalidArgument)
  assert.throws(() => openTarget({bundles: [payloads.slice(1)]}), invalidArgument)
  const wrong = {...targetDescriptor, operations: [{trustedManifestSha256: "0".repeat(64)}]}
  assert.throws(() => openTarget({descriptor: wrong}), invalidArgument)
})

test("retained WASM target starts one deployment and withholds unverified state", () => {
  const operation = "claim"
  const descriptor = readFileSync(join(fixture, "client.json"))
  const setup = encode({hostContext: {
    protocolVersion: 1, namespace: "deployment", baseRevision: "r0", attemptId: "a".repeat(64),
    capabilities: [{id: "setup", namespace: "deployment", keyPrefix: "cache/",
      operations: ["private_state.compare_exchange.v1"]}],
    operations: [], providers: [], commitCapability: "setup"
  }, stages: []})
  const target = openTarget()
  let deployment
  try {
    assert.throws(() => target.startDeployment("unknown", descriptor, setup), invalidArgument,
      "an invalid operation must leave the deployment available")
    assert.doesNotThrow(() => { deployment = target.startDeployment(operation, descriptor, setup) },
      "a rejected startup must not consume the deployment")
    const context = deployment.recoveryContext()
    try {
      assert.throws(() => target.recoverClient("B".repeat(64), descriptor, context), invalidArgument)
      assert.throws(() => target.recoverClient("b".repeat(64), encode({}), context), invalidArgument)
    } finally { context.fill(0) }
    assert.match(target.contractAddress(), /^[a-f0-9]{64}$/)
    assert.equal(decode(deployment.status()).contractAddress, target.contractAddress())
    assert.throws(() => deployment.takeState(), invalidState)
    const request = encode({})
    const plan = encode({})
    assert.throws(() => deployment.receiptMapLookup(new Uint8Array(), plan), invalidArgument)
    assert.throws(() => deployment.receiptMapLookup(request, new Uint8Array()), invalidArgument)
    assert.throws(() => deployment.receiptMapLookup(request, plan), invalidState)
    deployment.command("prepare")
    assert.equal(decode(deployment.request()).operation, "chain.snapshot.v1")
    assert.throws(() => deployment.takeState(), invalidState,
      "a deployment awaiting its snapshot must not release state")
    assert.throws(() => target.startDeployment(operation, descriptor, setup), invalidState,
      "a retained target must only start one deployment")
  } finally {
    deployment?.free()
    target.free()
    setup.fill(0)
  }
})

test("a JavaScript object cannot supply an opaque WASM state checkpoint", () => {
  const target = openTarget()
  const forged = Object.create(BrowserContractState.prototype)
  try {
    assert.throws(() => target.beginWitness(forged, new Uint8Array(), new Uint8Array(), new Uint8Array()))
  } finally {
    target.free()
  }
})

const deploymentCheckpoint = {
  attemptId: "a".repeat(64), transactionId: "b".repeat(64), contractAddress: "c".repeat(64)
}

function restoreTarget(load, {checkpoint = deploymentCheckpoint, descriptor = targetDescriptor,
  clientDescriptor = readFileSync(join(fixture, "client.json"))} = {}) {
  return BrowserContractTarget.restoreDeployment(encode(descriptor), [manifest], [payloads],
    encode({state: k7.state}), clientDescriptor, encode(checkpoint), load)
}

test("retained WASM validates artifacts, deployment identity and client policy before journal load", async () => {
  let loads = 0
  const load = () => { ++loads }
  await assert.rejects(restoreTarget(load, {checkpoint: {...deploymentCheckpoint, attemptId: "A".repeat(64)}}),
    invalidArgument)
  await assert.rejects(restoreTarget(load, {checkpoint: {...deploymentCheckpoint, state: k7.state}}), invalidArgument)
  const wrong = {...targetDescriptor, operations: [{trustedManifestSha256: "0".repeat(64)}]}
  await assert.rejects(restoreTarget(load, {descriptor: wrong}), invalidArgument)
  const client = decode(readFileSync(join(fixture, "client.json")))
  const invalidPolicy = {...client, policy: {...client.policy, maxDust: "0"}}
  await assert.rejects(restoreTarget(load, {clientDescriptor: encode(invalidPolicy)}), invalidArgument)
  await assert.rejects(restoreTarget(load, {clientDescriptor: encode({...client, abiVersion: 0})}), invalidArgument)
  await assert.rejects(restoreTarget(load, {clientDescriptor: encode({})}), invalidArgument)
  assert.equal(loads, 0)
})

test("retained WASM validates and clears the authoritative deployment load reply", async () => {
  const replies = [
    {kind: "failure"},
    {kind: "persisted"},
    {kind: "loaded", revision: "0", record: "00"},
    {kind: "loaded", revision: "1", record: "00"}
  ]
  for (const reply of replies) {
    const buffer = encode(reply)
    let loads = 0
    await assert.rejects(restoreTarget(async attemptId => {
      ++loads
      assert.equal(attemptId, deploymentCheckpoint.attemptId)
      return buffer
    }), invalidResponse)
    assert.equal(loads, 1)
    assert.ok(buffer.every(byte => byte === 0))
  }
  await assert.rejects(restoreTarget(async () => { throw Error("missing journal row") }), invalidResponse)
})

test("a fresh retained WASM target cannot recover a client before deployment", () => {
  const target = openTarget()
  try {
    const descriptor = readFileSync(join(fixture, "client.json"))
    assert.throws(() => target.recoverClient("b".repeat(64), descriptor, encode({})), invalidState)
    assert.throws(() => target.recoverMaintenance("b".repeat(64), descriptor, encode({})), invalidState)
  } finally { target.free() }
})

test("a JavaScript object cannot propose or start WASM maintenance", () => {
  const target = openTarget()
  const forged = Object.create(BrowserContractState.prototype)
  const request = encode({abiVersion: 1, ttl: k7.ttl, action: {kind: "lock"}})
  try {
    assert.throws(() => target.proposeMaintenance(forged, request))
    assert.throws(() => target.startMaintenance(forged, request, new Uint8Array(64), encode({}), encode({})))
  } finally { target.free() }
})

test("retained WASM checks the staged verifier before journal load", async () => {
  const stagedVerifier = {prior: {trustedManifestSha256: k7.trustedManifestSha256}, bootstrapKeyHex: ""}
  const staged = {...targetDescriptor, stagedVerifier}
  openTarget().free()
  assert.throws(() => openTarget({descriptor: staged, manifests: [manifest, manifest], bundles: [payloads, payloads]}),
    invalidArgument, "only a restored deployment can be staged")
  let loads = 0
  const restore = (descriptor, manifests, bundles) => BrowserContractTarget.restoreDeployment(encode(descriptor),
    manifests, bundles, encode({state: k7.state}), readFileSync(join(fixture, "client.json")),
    encode(deploymentCheckpoint), () => { ++loads })
  // The prior verifier's bundle is required, and only with a staged descriptor.
  await assert.rejects(restore(staged, [manifest], [payloads]), invalidArgument)
  await assert.rejects(restore(targetDescriptor, [manifest, manifest], [payloads, payloads]), invalidArgument)
  for (const bootstrapKeyHex of ["", "00", "zz"]) {
    const descriptor = {...staged, stagedVerifier: {...stagedVerifier, bootstrapKeyHex}}
    await assert.rejects(restore(descriptor, [manifest, manifest], [payloads, payloads]), invalidArgument)
  }
  const extra = {...staged, stagedVerifier: {...stagedVerifier, ownerKeyHex: "00"}}
  await assert.rejects(restore(extra, [manifest, manifest], [payloads, payloads]), invalidArgument)
  assert.equal(loads, 0)
})
