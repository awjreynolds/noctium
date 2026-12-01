import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'

const path = process.argv[2] ?? 'docs/development/k7-host-recovery-receipt.json'
const evidence = JSON.parse(readFileSync(path, 'utf8'))
const rust = evidence.rust
const browser = evidence.browserResult
const localnet = browser.localnet
const digest = /^[0-9a-f]{64}$/

assert.equal(evidence.issue, 1657)
assert.equal(rust.entrypoint.split('.').at(-1), browser.entrypoint)
assert.equal(rust.profile, browser.profile)
assert.equal(rust.manifestSha256, browser.manifestSha256)
assert.equal(rust.manifestSha256, evidence.bundleManifestSha256)
assert.equal(rust.parametersSha256, browser.parametersSha256)
assert.equal(rust.parametersSha256, evidence.proofParametersSha256)
assert.equal(rust.genesis, evidence.browserClientGenesis)
assert.equal(rust.circuitSha256, evidence.bundleCircuitSha256)
assert.equal(rust.impactSha256, evidence.bundleImpactSha256)
assert.match(evidence.browserWasmSha256, digest)
assert.match(evidence.providerSha256, digest)
assert.deepEqual(rust.providerCalls, ['cache', 'cache', 'lookup', 'cache', 'lookup'])
assert.equal(browser.callbacks, rust.providerCalls.length)
assert.equal(rust.sourceResult, String(browser.result))
assert.equal(rust.privateValue, String(browser.result))
assert.equal(browser.passed, true)
assert.equal(browser.k, 7)
assert.ok(browser.publicIntentBytes > 0)

for (const [host, deployment, call] of [
  ['Rust', rust.deployment, rust.receipt],
  ['browser', localnet.deployment, localnet.receipt],
]) {
  assert.equal(deployment.event, 'Deploy', `${host} deployment`)
  assert.equal(call.event, 'Call', `${host} call`)
  assert.equal(call.contractAddress, deployment.contractAddress, `${host} address`)
  assert.ok(BigInt(call.finalizedHeight) > BigInt(deployment.finalizedHeight), `${host} finality order`)
  assert.match(deployment.transactionId, digest)
  assert.match(call.transactionId, digest)
  assert.equal(call.finalizedHash, call.blockHash)
  assert.equal(deployment.finalizedHash, deployment.blockHash)
  assert.equal(call.contractStateBytes, 1482)
}

assert.notEqual(rust.receipt.contractAddress, localnet.receipt.contractAddress)
assert.notEqual(rust.receipt.transactionId, localnet.receipt.transactionId)
assert.equal(rust.deployment.contractStateSha256, localnet.deployment.contractStateSha256)
assert.equal(rust.receipt.contractStateSha256, localnet.receipt.contractStateSha256)
assert.equal(rust.exactState.sha256, rust.receipt.contractStateSha256)
assert.equal(rust.exactState.bytes, rust.receipt.contractStateBytes)
assert.equal(rust.privateCommitAfterFinality, true)
assert.equal(rust.privateCommits, 1)
assert.equal(rust.privateRevision, 'r2') // Deployment and call each advance the Rust namespace.
assert.equal(browser.workerRestarted, true)
assert.equal(localnet.pendingBeforeRestart, true)
assert.equal(localnet.recoveredWithoutReproof, true)
assert.equal(localnet.approvalDenied, true)
assert.equal(localnet.broadcasts, 1)
assert.equal(localnet.privateCommits, 1)
assert.equal(localnet.exactState, true)

console.log('K7 Rust/browser receipt and recovery comparison passed')
