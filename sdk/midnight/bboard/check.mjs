// Check both empty and populated messages against independently computed owner hashes.
import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import * as r from '@midnight-ntwrk/compact-runtime'
import {Contract, ledger} from './contract/src/managed/bboard/contract/index.js'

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
assert.throws(() => contract.provableCircuits, /Offline only/)
for (const [sequence, key, message] of [[1n, 42, ''], [2n, 17, 'héllo!']]) {
  ctx.currentPrivateState.fill(key)
  const before = keyRequests
  assert.throws(() => takeDown(ctx), /empty board/)
  assert.equal(keyRequests, before, 'vacant removal requested a key')
  const posted = post(ctx, message)
  assert.equal(keyRequests, before + 1)
  assert.throws(() => posted.proofData, /Offline only/)
  ctx = posted.context
  const preimage = Buffer.alloc(96)
  preimage.write('bboard:pk:')
  preimage.writeBigUInt64LE(sequence, 32)
  preimage.fill(key, 64)
  const owner = Uint8Array.from(createHash('sha256').update(preimage).digest())
  const occupied = {state: 1, owner, sequence, message: {is_some: true, value: message}}
  assert.deepEqual(state(), occupied)
  assert.throws(() => post(ctx, message), /occupied board/)
  assert.equal(keyRequests, before + 1, 'duplicate post requested a key')
  assert.throws(() => takeDown({...ctx, currentPrivateState: new Uint8Array(32).fill(key + 1)}), /current owner/)
  assert.equal(keyRequests, before + 2)
  assert.deepEqual(state(), occupied)
  const removed = takeDown(ctx)
  assert.equal(keyRequests, before + 3)
  assert.equal(removed.result, message)
  ctx = removed.context
  assert.deepEqual(state(), {state: 0, owner, sequence: sequence + 1n, message: {is_some: false, value: ''}})
}
