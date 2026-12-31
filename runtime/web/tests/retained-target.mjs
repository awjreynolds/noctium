import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
import {join, resolve} from "node:path"
import {test} from "node:test"
import {pathToFileURL} from "node:url"
import {scalarFixture as pinned} from "../../../sdk/typescript/test/proof/scalar-fixture.mjs"

// Run with Node 24 and local outputs from sdk/web/package.sh and the proof replay:
// node runtime/web/tests/retained-target.mjs WASM_DIRECTORY FIXTURE_WEB_DIRECTORY
const [wasmDirectory, fixture, measured] = process.argv.slice(2)
const scalarFixture = measured ? {...pinned, trustedManifestSha256: measured} : pinned
assert.ok(wasmDirectory && fixture, "expected the WASM and fixture web directories")
const {initSync, AuthenticatedWitness, BrowserContractTarget, BrowserContractState} =
  await import(pathToFileURL(resolve(wasmDirectory, "noctium_witness.js")))
initSync({module: readFileSync(join(wasmDirectory, "noctium_witness_bg.wasm"))})

const bundle = join(fixture, "bundle")
const manifest = readFileSync(join(bundle, "manifest.json"))
const payloads = JSON.parse(manifest).entries.map(({path}) => readFileSync(join(bundle, path)))
const chainParameters = readFileSync(
  new URL("../../tests/fixtures/ledger-parameters/development.params", import.meta.url))
const profile = "midnight-ledger-10-zkir-4.0.0-rc.2"
const targetDescriptor = {
  abiVersion: 1, profile, ttl: scalarFixture.ttl,
  operations: [{trustedManifestSha256: scalarFixture.trustedManifestSha256}]
}
const encode = value => new TextEncoder().encode(JSON.stringify(value))
const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
const invalidArgument = error => error === 1
const invalidState = error => error === 3
const invalidResponse = error => error === 4
const invalidChainParameters = error => error === 8
const missingPointer = {message: "null pointer passed to rust"}

function openTarget({descriptor = targetDescriptor, manifests = [manifest], bundles = [payloads]} = {}) {
  return new BrowserContractTarget(encode(descriptor), manifests, bundles, encode({state: scalarFixture.state}))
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
    assert.throws(() => target.startDeployment(operation, descriptor, setup), invalidState,
      "a deployment needs keys that were compared with the circuit")
    target.checkKeys(readFileSync(join(fixture, "srs")), scalarFixture.k, scalarFixture.proofParametersSha256)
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
    assert.throws(() => target.beginWitness(forged, encode({}), chainParameters,
      readFileSync(join(fixture, "srs")), encode({})), /null pointer passed to rust/)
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
    encode({state: scalarFixture.state}), clientDescriptor, encode(checkpoint), load)
}

test("retained WASM validates artifacts, deployment identity and client policy before journal load", async () => {
  let loads = 0
  const load = () => { ++loads }
  await assert.rejects(restoreTarget(load, {checkpoint: {...deploymentCheckpoint, attemptId: "A".repeat(64)}}),
    invalidArgument)
  await assert.rejects(restoreTarget(load, {checkpoint: {...deploymentCheckpoint, state: scalarFixture.state}}), invalidArgument)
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
  const request = encode({abiVersion: 1, ttl: scalarFixture.ttl, action: {kind: "lock"}})
  try {
    assert.throws(() => target.proposeMaintenance(forged, request), missingPointer)
    assert.throws(() => target.startMaintenance(forged, request, new Uint8Array(64), encode({}), encode({})),
      missingPointer)
  } finally { target.free() }
})

function openWitness({parameters = chainParameters, srs = readFileSync(join(fixture, "srs"))} = {}) {
  const {k, ttl, state, hostContext, trustedManifestSha256, proofParametersSha256} = scalarFixture
  return new AuthenticatedWitness(
    encode({abiVersion: 1, profile, trustedManifestSha256, proofParametersSha256, k, ttl}),
    manifest, payloads, parameters, srs, encode({state}),
    encode({abiVersion: 1, inputs: {expected: "14", seed: "7"},
      hostContext: {...hostContext, attemptId: "a".repeat(64)}}))
}

function answer(witness, values, stepWitness = () => witness.advanceTransaction()) {
  let step = decode(stepWitness())
  for (; step.status === "need_host"; step = decode(stepWitness())) {
    const {name, attemptId, requestId, operation, capability, schema} = step.request
    witness.privateRequest().fill(0)
    witness.resume(encode({protocolVersion: 2, attemptId, requestId, operation, capability, schema,
      outcome: "value", value: values[name]}))
  }
  return step
}

test("WASM refuses a wrong SRS and unreadable chain parameters before it opens a witness", () => {
  assert.throws(() => openWitness({srs: new Uint8Array(32)}), invalidArgument)
  for (const parameters of [new Uint8Array(), chainParameters.subarray(1), chainParameters.subarray(0, -1),
    new Uint8Array(1048577)])
    assert.throws(() => openWitness({parameters}), invalidChainParameters)
})

test("WASM proves the authenticated witness and verifies its public intent", async () => {
  const witness = openWitness()
  let proof
  try {
    assert.deepEqual(answer(witness, {cache: "1", lookup: "14"}), {abiVersion: 1, status: "completed"})
    assert.throws(() => witness.advance(), invalidState)
    proof = witness.prepareProof()
    const proved = await proof.proveLocally()
    try { assert.ok(proved.publicIntent().length > 0) } finally { proved.free() }
  } finally {
    proof?.free()
    witness.free()
  }
})

test("WASM refuses a witness reply that breaks the contract assertion", () => {
  const witness = openWitness()
  try {
    assert.deepEqual(answer(witness, {cache: "1", lookup: "13"}),
      {abiVersion: 1, status: "failed", error: {code: "execution_rejected"}})
    assert.throws(() => witness.prepareProof(), invalidState)
  } finally { witness.free() }
})

test("WASM evaluation returns its source value and cannot become a transaction", () => {
  const witness = openWitness()
  try {
    assert.deepEqual(answer(witness, {cache: "1", lookup: "14"}, () => witness.advance()),
      {abiVersion: 1, status: "completed", result: "14"})
    assert.throws(() => witness.advanceTransaction(), invalidState)
    assert.throws(() => witness.prepareProof(), invalidState)
  } finally { witness.free() }
})
