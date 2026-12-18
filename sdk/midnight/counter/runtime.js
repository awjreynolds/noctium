import * as runtime from '@midnight-ntwrk/compact-runtime'
runtime.checkRuntimeVersion("0.15.0")

const u64 = { tag: 'atom', value: { tag: 'bytes', length: 8 } }

export function ledger(data) {
  const fields = (data instanceof runtime.ChargedState ? data.state : data).asArray()
  const cell = fields?.[operation.slot]?.asCell()
  const atom = cell?.alignment[0]
  if (fields?.length !== 1 || cell?.alignment.length !== 1 ||
      atom?.tag !== 'atom' || atom.value.tag !== 'bytes' || atom.value.length !== 8 ||
      cell.value.length !== 1 || cell.value[0].length > 8) {
    throw Error('Expected a single UInt64 Counter cell')
  }
  return { round: runtime.valueToBigInt(cell.value) }
}

function increment(previous) {
  const context = { ...previous }
  ledger(context.currentQueryContext.state)
  const slot = {
    value: runtime.bigIntToValue(BigInt(operation.slot)),
    alignment: [{ tag: 'atom', value: { tag: 'field' } }],
  }
  const proofData = {
    input: { value: [], alignment: [] }, output: { value: [], alignment: [] },
    publicTranscript: [], privateTranscriptOutputs: [],
  }
  runtime.queryLedgerState(context, proofData, [
    { idx: { cached: false, pushPath: operation.pushPath, path: [{ tag: 'value', value: slot }] } },
    { addi: { immediate: operation.immediate } },
    { ins: { cached: false, n: operation.depth } },
  ])
  const { gasCost, ...next } = context
  return { context: next, result: [], gasCost,
    get proofData() { throw Error('Offline only: Ledger 8 cannot prove Noctium Ledger 9 circuits') } }
}

export class Contract {
  constructor(witnesses) {
    this.witnesses = witnesses
    this.circuits = this.impureCircuits = { increment }
  }
  get provableCircuits() {
    throw Error('Noctium Counter simulator only. Ledger 9 ZKIR cannot deploy through this Ledger 8 client.')
  }
  initialState({ initialPrivateState, initialZswapLocalState }) {
    const currentContractState = new runtime.ContractState()
    const zero = runtime.StateValue.newCell({ value: runtime.bigIntToValue(0n), alignment: [u64] })
    currentContractState.data = new runtime.ChargedState(runtime.StateValue.newArray().arrayPush(zero))
    return { currentContractState, currentPrivateState: initialPrivateState,
             currentZswapLocalState: initialZswapLocalState }
  }
}
