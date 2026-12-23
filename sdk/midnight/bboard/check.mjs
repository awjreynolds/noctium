// Check both empty and populated messages against independently computed owner hashes.
// Write what each refused call reported, and which call the same board then accepted.
import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {writeFileSync} from 'node:fs'
import * as r from '@midnight-ntwrk/compact-runtime'
import {Contract, ledger} from './contract/src/managed/bboard/contract/index.js'

const OCCUPIED = 'failed assert: Attempted to post to an occupied board'
const EMPTY = 'failed assert: Attempted to take down post from an empty board'
const NOT_OWNER = 'failed assert: Attempted to take down post, but not the current owner'
let keyRequests = 0
const contract = new Contract({
  localSecretKey({privateState}) {
    ++keyRequests
    return [privateState, privateState]
  }
})
const initial = contract.initialState(r.createConstructorContext(new Uint8Array(32), '0'.repeat(64)))
let ctx = r.createCircuitContext(r.sampleContractAddress(), initial.currentZswapLocalState,
  initial.currentContractState, initial.currentPrivateState)
const state = () => ledger(ctx.currentQueryContext.state)
const {post, takeDown} = contract.impureCircuits
const rejections = []

function rejects(name, call, error, requests) {
  const before = keyRequests
  const board = state()
  assert.throws(call, {name: 'Error', message: error})
  assert.equal(keyRequests - before, requests, name + ' made an unexpected number of key requests')
  assert.deepEqual(state(), board, name + ' changed the board')
  rejections.push({round: Number(board.sequence), case: name, error, keyRequests: requests})
}
function accepts(call) {
  const before = keyRequests
  const next = call()
  assert.equal(keyRequests, before + 1)
  assert.throws(() => next.proofData, /Offline only/)
  ctx = next.context
  return next.result
}

assert.throws(() => contract.provableCircuits, /Offline only/)
for (const [sequence, key, message] of [[1n, 42, ''], [2n, 17, 'héllo!']]) {
  ctx.currentPrivateState = new Uint8Array(32).fill(key)
  const other = () => ({...ctx, currentPrivateState: new Uint8Array(32).fill(key + 1)})
  rejects('removal from an empty board', () => takeDown(ctx), EMPTY, 0)
  accepts(() => post(ctx, message))
  const preimage = Buffer.alloc(96)
  preimage.write('bboard:pk:')
  preimage.writeBigUInt64LE(sequence, 32)
  preimage.fill(key, 64)
  const owner = Uint8Array.from(createHash('sha256').update(preimage).digest())
  const occupied = {state: 1, owner, sequence, message: {is_some: true, value: message}}
  assert.deepEqual(state(), occupied)
  rejects('duplicate post by the owner', () => post(ctx, message), OCCUPIED, 0)
  rejects('duplicate post by another user', () => post(other(), 'other'), OCCUPIED, 0)
  rejects('removal by another user', () => takeDown(other()), NOT_OWNER, 1)
  assert.deepEqual(state(), occupied)
  // Only the key differs from the refused removal.
  assert.equal(accepts(() => takeDown(ctx)), message)
  assert.deepEqual(state(), {state: 0, owner, sequence: sequence + 1n, message: {is_some: false, value: ''}})
}
writeFileSync(process.argv[2], JSON.stringify(rejections))
