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
    assert.match(target.contractAddress(), /^[a-f0-9]{64}$/)
    assert.equal(decode(deployment.status()).contractAddress, target.contractAddress())
    assert.throws(() => deployment.takeState(), invalidState)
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
