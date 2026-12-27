import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'

// Compare a browser call with the disposable node and indexer that recorded it.
// Usage: node check-indexer-sdk-state.mjs FIXTURE NODE_CONTAINER INDEXER_CONTAINER
const [fixturePath, nodeContainer, indexerContainer] = process.argv.slice(2)
assert.ok(indexerContainer, 'expected a fixture, a node container and an indexer container')
const fixture = JSON.parse(readFileSync(fixturePath, 'utf8'))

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
  const selected = `address: "${address}", offset: {hash: "${offsetHash}"}`
  const query = `query { contract(${selected}) { state stateAt { hash height } } }`
  const body = await post(fixture.indexerEndpoint, { query })
  assert.equal(body.errors, undefined, JSON.stringify(body.errors))
  return body.data.contract
}

function confirm({ receipt, indexedState, nodeState, finalizedHeight, blockHash }) {
  assert.ok(finalizedHeight >= Number(receipt.height), 'receipt block is not finalized')
  assert.equal(blockHash, receipt.blockHash, 'receipt block differs from canonical chain')
  const { stateAt } = indexedState
  assert.equal(stateAt.hash, receipt.blockHash, 'indexer stateAt hash differs from receipt')
  assert.equal(Number(stateAt.height), Number(receipt.height), 'indexer stateAt height differs')
  const indexedBytes = bytes(indexedState.state)
  assert.ok(indexedBytes.equals(nodeState), 'indexer state differs from node')
  assert.equal(sha256(indexedBytes), receipt.contractStateSha256)
  return { stateBytes: indexedBytes.length, stateSha256: sha256(indexedBytes) }
}

const digest = /^[0-9a-f]{64}$/
const unrelatedAddress = '0'.repeat(64)
const { browser, environment } = fixture
assert.deepEqual(Object.keys(environment).sort(), ['architecture', 'chrome', 'system', 'version'])
assert.match(environment.system, /^(macOS|Linux)$/, 'invalid system')
assert.match(environment.version, /^\d+(?:\.\d+){1,3}(?:[-+][\w.-]+)?$/, 'invalid version')
assert.match(environment.architecture, /^(arm64|aarch64|x86_64)$/, 'invalid architecture')
assert.match(environment.chrome, /^Google Chrome(?: for Testing)? \d+(?:\.\d+){3}$/, 'invalid chrome')
const { deployment, call: receipt } = browser.finality
const { claim } = fixture.artifacts
// The page sets each flag only after its own check. See sdk/web/tests/transaction-replay.mjs.
const host = {
  workerRestarted: true, recovered: true, privateCommits: 1, dropAck: false,
  crossedApprovalsRefused: true, preparedCancellationDurable: true,
}

assert.equal(fixture.schemaVersion, 2)
assert.equal(fixture.receiptPath, 'docs/development/indexer-sdk-state-receipt.json')
assert.equal(fixture.target, 'midnight-ledger-10-zkir-4.0.0-rc.2')
assert.match(fixture.revision, /^[0-9a-f]{40}$/)
assert.match(fixture.genesis, digest)
const [source] = fixture.source
assert.equal(sha256(readFileSync(source)), fixture.sourceSha256[source])
assert.equal(claim.entrypoint, 'TypedWitness.ScalarWitness.claim')
for (const name of ['manifestSha256', 'circuitSha256', 'impactPlanSha256', 'verifierKeySha256']) {
  assert.match(claim[name], digest, name)
}
assert.equal(browser.passed, true)
for (const [name, expected] of Object.entries(host)) assert.equal(browser[name], expected, name)
assert.equal(browser.manifestSha256, claim.manifestSha256, 'the browser used another bundle')
assert.equal(browser.planSha256, claim.impactPlanSha256, 'the browser used another plan')
assert.equal(browser.digest, receipt.contractStateSha256, 'the browser predicted another state')
for (const [record, event] of [[deployment, 'Deploy'], [receipt, 'Call']]) {
  assert.equal(record.event, event)
  for (const name of ['blockHash', 'contractAddress', 'transactionId', 'extrinsicHash']) {
    assert.match(record[name], digest, name)
  }
}
assert.equal(receipt.contractAddress, deployment.contractAddress)
localUrl(fixture.nodeEndpoint)
localUrl(fixture.indexerEndpoint)
for (const [container, image] of [
  [nodeContainer, fixture.nodeImage],
  [indexerContainer, fixture.indexerImage],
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
const height = Number(receipt.height)
const [receiptHash, previousHash] = await Promise.all([height, height - 1].map(async (block) =>
  String(await rpc('chain_getBlockHash', [block])).replace(/^0x/, '')))

// The indexer starts with the ledger and can still be reading the call's block.
let atReceipt = await indexed(receipt.contractAddress, receiptHash)
for (let attempt = 0; !atReceipt?.state && attempt < 60; attempt++) {
  await new Promise((resolve) => setTimeout(resolve, 2_000))
  atReceipt = await indexed(receipt.contractAddress, receiptHash)
}
const [nodeHex, atPrevious, previousNodeHex, unrelated] = await Promise.all([
  rpc('midnight_contractState', [receipt.contractAddress, `0x${receiptHash}`]),
  indexed(receipt.contractAddress, previousHash),
  rpc('midnight_contractState', [receipt.contractAddress, `0x${previousHash}`]),
  indexed(unrelatedAddress, receiptHash),
])
assert.ok(atReceipt?.state && atReceipt.stateAt)
assert.ok(atPrevious?.state && atPrevious.stateAt)
const observed = confirm({
  receipt, indexedState: atReceipt, nodeState: bytes(nodeHex),
  finalizedHeight, blockHash: receiptHash,
})
const priorBytes = bytes(atPrevious.state)
assert.ok(priorBytes.equals(bytes(previousNodeHex)), 'earlier indexer state differs from node')
assert.equal(atPrevious.stateAt.hash, deployment.blockHash)
assert.equal(Number(atPrevious.stateAt.height), Number(deployment.height))
assert.equal(sha256(priorBytes), deployment.contractStateSha256)
assert.notEqual(sha256(priorBytes), observed.stateSha256)
assert.ok(!unrelated?.state && !unrelated?.stateAt)

const valid = {
  receipt, indexedState: atReceipt, nodeState: bytes(nodeHex),
  finalizedHeight, blockHash: receiptHash,
}
assert.throws(() => confirm({ ...valid, finalizedHeight: height - 1 }), /not finalized/)
assert.throws(() => confirm({ ...valid, indexedState: atPrevious }), /stateAt hash differs/)
assert.throws(() => confirm({ ...valid, blockHash: previousHash }), /block differs/)

console.log(JSON.stringify({
  passed: true,
  schemaVersion: 2,
  fixturePath: 'tests/indexer-sdk-state-fixture.json',
  fixtureSha256: sha256(readFileSync(fixturePath)),
  source: fixture.source,
  sourceSha256: fixture.sourceSha256,
  revision: fixture.revision,
  environment,
  target: fixture.target,
  genesis,
  nodeImage: fixture.nodeImage,
  indexerImage: fixture.indexerImage,
  artifacts: fixture.artifacts,
  host: { kind: 'headless Chrome', ...host },
  contractAddress: receipt.contractAddress,
  deployment,
  call: receipt,
  finalizedHead: finalizedHash,
  finalizedHeight,
  ...observed,
  previousBlockHash: previousHash,
  previousStateAt: atPrevious.stateAt,
  previousStateSha256: sha256(priorBytes),
  unrelatedAddressAbsent: true,
  rejected: ['unfinalized', 'previous-state-observation', 'mismatched-block'],
}, null, 2))
