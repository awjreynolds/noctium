import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'

// Compare a receipt's indexed event records with the ledger and indexer that produced them.
// Usage: node check-standard-helper-events-indexer.mjs RECEIPT NODE_CONTAINER INDEXER_CONTAINER
const [fixturePath, nodeContainer, indexerContainer] = process.argv.slice(2)
assert.ok(indexerContainer, 'expected a receipt, a node container and an indexer container')
const fixture = JSON.parse(readFileSync(fixturePath, 'utf8'))
const reference = 'tests/standard-helper-event-localnet-evidence.json'
const compact = JSON.parse(readFileSync(reference, 'utf8'))
const nullifier = Buffer.from(Array.from({ length: 32 }, (_, index) => index + 1)).toString('hex')
const digest = /^[0-9a-f]{64}$/
const kindByTag = new Map([[0, 'ShieldedSpendEvent'], [8, 'PausedEvent'], [9, 'UnpausedEvent']])
const rawPrefix = Buffer.from('midnight:event[v15]:', 'ascii')

function sha256(value) {
  return createHash('sha256').update(value).digest('hex')
}

function bytes(value) {
  assert.equal(typeof value, 'string')
  assert.match(value, /^(?:[0-9a-f]{2})+$/)
  return Buffer.from(value, 'hex')
}

function localUrl(value) {
  const url = new URL(value)
  assert.equal(url.protocol, 'http:')
  assert.equal(url.hostname, '127.0.0.1')
  return url
}

async function post(url, body) {
  const response = await fetch(url, {
    method: 'POST',
    headers: { 'content-type': 'application/json' },
    body: JSON.stringify(body),
    signal: AbortSignal.timeout(15_000),
  })
  assert.equal(response.status, 200)
  const result = await response.json()
  assert.equal(result.errors, undefined, JSON.stringify(result.errors))
  return result
}

let rpcId = 0
async function rpc(method, params = []) {
  const result = await post(fixture.nodeEndpoint, {
    jsonrpc: '2.0', id: ++rpcId, method, params,
  })
  assert.equal(result.error, undefined, `${method}: ${JSON.stringify(result.error)}`)
  return result.result
}

const query = `query($filter: ContractEventFilter!) {
  contractEvents(filter: $filter, limit: 20) {
    __typename id raw version protocolVersion contractAddress
    transaction { hash block { hash height } }
    ... on ShieldedSpendEvent { nullifier }
  }
}`

async function indexed(filter) {
  const result = await post(fixture.indexerEndpoint, { query, variables: { filter } })
  return result.data.contractEvents
}

function checkEvents(name, events, receipt) {
  const retained = fixture.indexerEvents[name]
  const reference = compact.receipts[name].events
  assert.deepEqual(receipt.events, reference, `${name} native and Compact event receipts differ`)
  assert.equal(events.length, reference.length, `${name} event count differs`)
  assert.equal(retained.length, reference.length, `${name} retained event count differs`)
  let previousId = -1
  for (let index = 0; index < events.length; index++) {
    const event = events[index]
    const expected = reference[index]
    const retainedEvent = retained[index]
    assert.equal(event.__typename, kindByTag.get(expected.tag), `${name} event type differs`)
    assert.equal(event.version, expected.version, `${name} event version differs`)
    assert.equal(event.protocolVersion, fixture.network.specVersion, `${name} protocol differs`)
    assert.equal(event.contractAddress, fixture.receipts.contractAddress, `${name} address differs`)
    assert.equal(event.transaction.hash, receipt.transactionId, `${name} transaction differs`)
    assert.equal(event.transaction.block.hash, receipt.blockHash, `${name} block differs`)
    assert.equal(event.transaction.block.height, receipt.height, `${name} height differs`)
    assert.ok(Number.isInteger(event.id) && event.id > previousId, `${name} order differs`)
    previousId = event.id

    const raw = bytes(event.raw)
    assert.ok(raw.subarray(0, rawPrefix.length).equals(rawPrefix), `${name} raw prefix differs`)
    assert.ok(raw.includes(bytes(receipt.transactionId)), `${name} raw transaction differs`)
    assert.ok(raw.includes(bytes(fixture.receipts.contractAddress)), `${name} raw address differs`)
    assert.deepEqual(raw.subarray(-3), Buffer.from([4, expected.tag, expected.version]),
      `${name} raw event tag or version differs`)
    if (expected.tag === 0) {
      const payload = bytes(event.nullifier)
      assert.equal(payload.length, expected.payloadLength, 'nullifier width differs')
      assert.equal(event.nullifier, nullifier, 'nullifier value differs')
      assert.equal(sha256(payload), expected.payloadSha256, 'nullifier payload differs')
      assert.ok(raw.includes(payload), 'raw nullifier payload differs')
    } else {
      assert.equal(expected.payloadLength, 0, 'empty event payload length differs')
      assert.equal(sha256(Buffer.alloc(0)), expected.payloadSha256,
        'empty event payload digest differs')
      assert.equal(event.nullifier, undefined, 'empty event has nullifier')
    }
    assert.deepEqual(event, retainedEvent, `${name} retained raw indexer record differs`)
  }
}

assert.equal(fixture.schemaVersion, 2)
assert.equal(fixture.target, compact.target)
assert.equal(fixture.network.genesis, compact.network.genesis)
const [source] = fixture.source
assert.equal(sha256(readFileSync(source)), fixture.sourceSha256[source])
assert.equal(fixture.sourceSha256[source], compact.sourceSha256[source])
for (const [entry, artifacts] of Object.entries(fixture.artifacts)) {
  assert.equal(artifacts.circuitSha256, compact.artifacts[entry].circuitSha256)
  assert.equal(artifacts.impactPlanSha256, compact.artifacts[entry].impactPlanSha256)
  assert.match(artifacts.manifestSha256, digest)
}
assert.match(fixture.receipts.contractAddress, digest)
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
assert.equal(genesis, fixture.network.genesis)
const finalizedHash = await rpc('chain_getFinalizedHead')
const finalizedHeader = await rpc('chain_getHeader', [finalizedHash])
const finalizedHeight = Number.parseInt(finalizedHeader.number, 16)
const observed = {}
for (const name of ['active', 'inactive']) {
  const receipt = fixture.receipts[name]
  assert.ok(finalizedHeight >= receipt.height, `${name} block is not finalized`)
  const chainHash = String(await rpc('chain_getBlockHash', [receipt.height])).replace(/^0x/, '')
  assert.equal(chainHash, receipt.blockHash, `${name} receipt block differs from chain`)
  const filter = {
    contractAddress: fixture.receipts.contractAddress,
    transactionHash: receipt.transactionId,
    fromBlock: receipt.height,
    toBlock: receipt.height,
  }
  const events = await indexed(filter)
  checkEvents(name, events, receipt)
  observed[name] = events.map(event => ({
    id: event.id, type: event.__typename, rawSha256: sha256(bytes(event.raw)),
  }))
  assert.deepEqual(await indexed({ ...filter, contractAddress: '00'.repeat(32) }), [],
    `${name} wrong address returned events`)
  assert.deepEqual(await indexed({ ...filter, transactionHash: '00'.repeat(32) }), [],
    `${name} wrong transaction returned events`)
  assert.deepEqual(await indexed({ ...filter, fromBlock: receipt.height + 1,
    toBlock: receipt.height + 1 }), [], `${name} wrong block returned events`)
  assert.throws(() => checkEvents(name, events, { ...receipt, blockHash: '00'.repeat(32) }),
    /block differs/)
}

const changedTyped = structuredClone(fixture.indexerEvents.active)
changedTyped[1].nullifier = 'ff' + changedTyped[1].nullifier.slice(2)
assert.throws(() => checkEvents('active', changedTyped, fixture.receipts.active),
  /nullifier value differs/)
const changedRaw = structuredClone(fixture.indexerEvents.active)
changedRaw[1].raw = changedRaw[1].raw.replace(nullifier,
  'ff' + nullifier.slice(2))
assert.notEqual(changedRaw[1].raw, fixture.indexerEvents.active[1].raw)
assert.throws(() => checkEvents('active', changedRaw, fixture.receipts.active),
  /raw nullifier payload differs/)

console.log(JSON.stringify({
  passed: true,
  contractAddress: fixture.receipts.contractAddress,
  finalizedHeight,
  indexerImage: fixture.indexerImage,
  observed,
  rejected: ['wrong-address', 'wrong-transaction', 'wrong-block', 'altered-typed-payload',
    'altered-raw-payload', 'mismatched-receipt-block'],
}, null, 2))
