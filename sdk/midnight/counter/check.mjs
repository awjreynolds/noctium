// Run from the disposable archive using its own CLI, package and locked runtime.
import assert from 'node:assert/strict'
import { createConstructorContext, createCircuitContext, sampleContractAddress } from '@midnight-ntwrk/compact-runtime'
import { counterContractInstance as contract, getCounterLedgerState, setLogger } from './dist/api.js'

setLogger(console)
assert.throws(() => contract.provableCircuits, /simulator only/)
const address = sampleContractAddress()
const initial = contract.initialState(createConstructorContext({privateCounter: 0}, '0'.repeat(64)))
let context = createCircuitContext(address, initial.currentZswapLocalState,
  initial.currentContractState, initial.currentPrivateState)
const providers = {publicDataProvider: {
  async queryContractState(requested) {
    assert.equal(requested, address)
    return {data: context.currentQueryContext.state}
  }
}}
for (let round = 0n; round <= 3n; ++round) {
  if (round > 0n) {
    const next = contract.impureCircuits.increment(context)
    assert.throws(() => next.proofData, /Offline only/)
    context = next.context
  }
  assert.equal(await getCounterLedgerState(providers, address), round)
  assert.deepEqual(context.currentPrivateState, {privateCounter: 0})
}
