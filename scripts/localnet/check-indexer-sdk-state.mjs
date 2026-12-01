import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'

const fixturePath = process.argv[2] ?? 'tests/indexer-sdk-state-fixture.json'
const fixture = JSON.parse(readFileSync(fixturePath, 'utf8'))
const digest = /^[0-9a-f]{64}$/

function localUrl(value) {
  const url = new URL(value)
  assert.equal(url.protocol, 'http:')
  assert.equal(url.hostname, '127.0.0.1')
  return url
}

function bytes(value) {
  assert.equal(typeof value, 'string')
  const raw = value.replace(/^0x/, '')
  assert.match(raw, /^(?:[0-9a-f]{2})*$/i)
  return Buffer.from(raw, 'hex')
}

function sha256(value) {
  return createHash('sha256').update(value).digest('hex')
}

async function post(url, body) {
  const response = await fetch(url, {
    method: 'POST',
    headers: { 'content-type': 'application/json' },
    body: JSON.stringify(body),
    signal: AbortSignal.timeout(15_000),
  })
  assert.equal(response.status, 200)
  return response.json()
}

let rpcId = 0
async function rpc(method, params) {
  const body = await post(fixture.nodeEndpoint, {
    jsonrpc: '2.0', id: ++rpcId, method, params,
  })
  assert.equal(body.error, undefined, `${method}: ${JSON.stringify(body.error)}`)
  return body.result
}

async function indexed(address, offsetHash) {
  assert.match(address, digest)
  assert.match(offsetHash, digest)
  const query = `query { contract(address: "${address}", offset: {hash: "${offsetHash}"}) { state stateAt { hash height } } }`
  const body = await post(fixture.indexerEndpoint, { query })
  assert.equal(body.errors, undefined, JSON.stringify(body.errors))
  return body.data.contract
}

function confirm({ receipt, indexedState, nodeState, finalizedHeight, blockHash }) {
  assert.ok(finalizedHeight >= Number(receipt.height), 'receipt block is not finalized')
  assert.equal(blockHash, receipt.blockHash, 'receipt block differs from canonical chain')
  assert.equal(indexedState.stateAt.hash, receipt.blockHash, 'indexer stateAt hash differs from receipt')
  assert.equal(Number(indexedState.stateAt.height), Number(receipt.height), 'indexer stateAt height differs from receipt')
  const indexedBytes = bytes(indexedState.state)
  assert.deepEqual(indexedBytes, nodeState, 'indexer state differs from node')
  assert.equal(indexedBytes.length, receipt.contractStateBytes)
  assert.equal(sha256(indexedBytes), receipt.contractStateSha256)
  assert.equal(sha256(indexedBytes), fixture.sdkPredictedStateSha256)
  return { stateBytes: indexedBytes.length, stateSha256: sha256(indexedBytes) }
}

assert.equal(fixture.schemaVersion, 1)
assert.equal(fixture.profile, 'midnight-ledger-9-zkir-3.2.1')
assert.match(fixture.sdkSourceCommit, /^[0-9a-f]{40}$/)
assert.equal(fixture.entrypoint, 'TypedWitness.ScalarWitness.claim')
assert.match(fixture.manifestSha256, digest)
assert.match(fixture.proofParametersSha256, digest)
assert.match(fixture.genesis, digest)
assert.match(fixture.receipt.contractAddress, digest)
assert.match(fixture.receipt.transactionId, digest)
assert.match(fixture.receipt.extrinsicHash, digest)
assert.match(fixture.receipt.blockHash, digest)
assert.match(fixture.deployment.blockHash, digest)
assert.equal(fixture.receipt.event, 'Call')
assert.equal(fixture.deployment.event, 'Deploy')
assert.equal(fixture.receipt.finalizedHash, fixture.receipt.blockHash)
assert.equal(fixture.receipt.finalizedHeight, fixture.receipt.height)
assert.equal(fixture.receipt.contractAddress, fixture.deployment.contractAddress)
assert.equal(fixture.sdkConfirmedPrediction, true)
localUrl(fixture.nodeEndpoint)
localUrl(fixture.indexerEndpoint)
for (const [container, image] of [
  ['noctium-dev-node', fixture.nodeImage],
  ['noctium-dev-indexer', fixture.indexerImage],
]) {
  const runningImage = execFileSync('docker', [
    'inspect', '--format', '{{.Config.Image}}', container,
  ], { encoding: 'utf8' }).trim()
  assert.equal(runningImage, image, `${container} image differs from pin`)
}

const genesis = String(await rpc('chain_getBlockHash', [0])).replace(/^0x/, '')
assert.equal(genesis, fixture.genesis)
const finalizedHash = String(await rpc('chain_getFinalizedHead', [])).replace(/^0x/, '')
const finalizedHeader = await rpc('chain_getHeader', [`0x${finalizedHash}`])
const finalizedHeight = Number.parseInt(finalizedHeader.number, 16)
const receiptHash = String(await rpc('chain_getBlockHash', [Number(fixture.receipt.height)])).replace(/^0x/, '')
const previousHash = String(await rpc('chain_getBlockHash', [Number(fixture.receipt.height) - 1])).replace(/^0x/, '')
assert.equal(previousHash, fixture.previousBlockHash)

const [atReceipt, nodeHex, atPrevious, previousNodeHex, unrelated] = await Promise.all([
  indexed(fixture.receipt.contractAddress, receiptHash),
  rpc('midnight_contractState', [fixture.receipt.contractAddress, `0x${receiptHash}`]),
  indexed(fixture.receipt.contractAddress, previousHash),
  rpc('midnight_contractState', [fixture.receipt.contractAddress, `0x${previousHash}`]),
  indexed(fixture.unrelatedAddress, receiptHash),
])
assert.ok(atReceipt?.state && atReceipt.stateAt)
assert.ok(atPrevious?.state && atPrevious.stateAt)
const observed = confirm({
  receipt: fixture.receipt, indexedState: atReceipt, nodeState: bytes(nodeHex),
  finalizedHeight, blockHash: receiptHash,
})
const priorBytes = bytes(atPrevious.state)
assert.deepEqual(priorBytes, bytes(previousNodeHex))
assert.equal(atPrevious.stateAt.hash, fixture.deployment.blockHash)
assert.equal(Number(atPrevious.stateAt.height), Number(fixture.deployment.height))
assert.equal(sha256(priorBytes), fixture.deployment.contractStateSha256)
assert.notEqual(sha256(priorBytes), observed.stateSha256)
assert.ok(!unrelated?.state && !unrelated?.stateAt)

const valid = {
  receipt: fixture.receipt, indexedState: atReceipt, nodeState: bytes(nodeHex),
  finalizedHeight, blockHash: receiptHash,
}
assert.throws(() => confirm({ ...valid, finalizedHeight: Number(fixture.receipt.height) - 1 }), /not finalized/)
assert.throws(() => confirm({ ...valid, indexedState: atPrevious }), /stateAt hash differs/)
assert.throws(() => confirm({ ...valid, blockHash: previousHash }), /block differs/)

console.log(JSON.stringify({
  passed: true, sdkSourceCommit: fixture.sdkSourceCommit,
  entrypoint: fixture.entrypoint, manifestSha256: fixture.manifestSha256,
  proofParametersSha256: fixture.proofParametersSha256,
  sdkConfirmedPrediction: fixture.sdkConfirmedPrediction,
  profile: fixture.profile, genesis, nodeImage: fixture.nodeImage,
  indexerImage: fixture.indexerImage, contractAddress: fixture.receipt.contractAddress,
  transactionId: fixture.receipt.transactionId, receiptHash, receiptHeight: Number(fixture.receipt.height),
  finalizedHead: finalizedHash, finalizedHeight, ...observed,
  previousBlockHash: previousHash, previousStateAt: atPrevious.stateAt,
  previousStateSha256: sha256(priorBytes), unrelatedAddressAbsent: true,
  rejected: ['unfinalized', 'previous-state-observation', 'mismatched-block'],
}, null, 2))
