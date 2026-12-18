// Offline adapter for the archived application's Ledger 8 simulator.
import * as r from '@midnight-ntwrk/compact-runtime'
r.checkRuntimeVersion("0.16.0")

export const State = { VACANT: 0, OCCUPIED: 1 }
const field = r.CompactTypeField
const bytes = new r.CompactTypeBytes(32)
const vector = new r.CompactTypeVector(3, bytes)
const types = {
  field, bytes32: bytes, compress: r.CompactTypeOpaqueString,
  u64: new r.CompactTypeUnsignedInteger(2n ** 64n - 1n, 8)
}
const aligned = (type, value) => ({value: type.toValue(value), alignment: type.alignment()})
const cell = (type, value) => ({tag: 'cell', content: aligned(type, value)})

function evaluate(e, env) {
  const run = x => evaluate(x, env)
  switch (e.tag) {
    case 'reference':
      if (!Object.hasOwn(env, e.name)) throw Error('Unknown reference ' + e.name)
      return env[e.name]
    case 'bytes32Literal': return Uint8Array.from(e.values)
    case 'persistentHashVector32': return r.persistentHash(vector, e.values.map(run))
    case 'toBytes32': return r.convertFieldToBytes(32, run(e.value), 'BBoard')
    case 'bool': return e.value
    case 'opaqueEmpty': return ''
    case 'constant': return BigInt(e.value)
    case 'cast': return BigInt(run(e.value))
    case 'select': return run(e.condition) ? run(e.yes) : run(e.no)
    case 'eq': return run(e.left) === run(e.right)
    case 'bytesField': {
      // Noctium splits Bytes32 equality into the final byte and the low 31 bytes.
      const value = run(e.value)
      return Array.from(e.index === 0 ? value.slice(31) : value.slice(0, 31)).join(',')
    }
    default: throw Error('Unsupported expression ' + e.tag)
  }
}

function checkKey(key) {
  if (!(key instanceof Uint8Array) || key.length !== 32) throw TypeError('Expected Bytes<32>')
}
export const pureCircuits = {
  publicKey(sk, sequence) {
    checkKey(sk)
    checkKey(sequence)
    return evaluate(plans.key, {sk, sequence})
  }
}

export function ledger(charged) {
  const array = (charged.state ?? charged).asArray()
  const read = (index, type) => type.fromValue(array[index].asCell().value)
  const state = Number(read(0, field))
  return {
    state, message: {is_some: state === State.OCCUPIED, value: read(1, types.compress)},
    sequence: read(2, types.u64), owner: read(3, bytes)
  }
}

function operation(op, env) {
  switch (op.op) {
    case 'dup': return {dup: {n: 0}}
    case 'index':
    case 'indexPath': return {idx: {cached: false, pushPath: op.pushPath,
      path: [{tag: 'value', value: aligned(field, BigInt(op.slot))}]}}
    case 'popeq': return {popeq: {cached: false, result: null}}
    case 'push': return {push: {storage: op.storage, value: cell(types[op.alignment], evaluate(op.expression, env))}}
    case 'insert': return {ins: {cached: false, n: op.n}}
    case 'addImmediate': return {addi: {immediate: op.amount}}
    default: throw Error('Unsupported operation ' + op.op)
  }
}

const errors = {
  post: ['Attempted to post to an occupied board'],
  takeDown: ['Attempted to take down post from an empty board', 'Attempted to take down post, but not the current owner']
}
function results(context, result) {
  return {context, result, gasCost: context.gasCost ?? r.emptyRunningCost(),
    get proofData() { throw Error('Offline only: Ledger 8 cannot prove Noctium Ledger 9 circuits') }}
}

export class Contract {
  get provableCircuits() { throw Error("Offline only: Ledger 8 cannot prove Noctium Ledger 9 circuits") }
  constructor(witnesses) {
    this.witnesses = witnesses
    this.impureCircuits = {
      post: (ctx, message) => {
        if (typeof message !== 'string') throw TypeError('Expected string')
        return this.run(plans.post, ctx, message)
      },
      takeDown: ctx => this.run(plans.takeDown, ctx)
    }
    this.circuits = {...this.impureCircuits,
      publicKey: (ctx, sk, sequence) => results(ctx, pureCircuits.publicKey(sk, sequence))}
  }

  initialState(ctx) {
    const state = new r.ContractState()
    const sequence = BigInt(plans.post.constructor.counterIncrements[0].amount.value)
    state.data = new r.ChargedState(r.StateValue.decode({tag: 'array', content: [
      cell(field, 0n), cell(types.compress, ''), cell(types.u64, sequence), cell(bytes, new Uint8Array(32))
    ]}))
    return {currentContractState: state, currentPrivateState: ctx.initialPrivateState,
      currentZswapLocalState: ctx.initialZswapLocalState}
  }

  run(plan, original, newMessage) {
    const context = {...original}
    const query = context.currentQueryContext
    const board = ledger(query.state)
    const env = {newMessage, occupied: board.state === State.OCCUPIED,
      round: board.sequence, currentOwner: board.owner, formerMsg: board.message.value}
    const guard = index => {
      if (!evaluate(plan.guards[index], env)) throw Error('failed assert: ' + errors[plan.entrypoint][index])
    }
    // Both archived operations reject invalid occupancy before asking for a key.
    guard(0)
    const [privateState, localSecretKey] = this.witnesses.localSecretKey(
      r.createWitnessContext(board, context.currentPrivateState, query.address))
    checkKey(localSecretKey)
    env.localSecretKey = localSecretKey
    for (let i = 1; i < plan.guards.length; ++i) guard(i)
    r.queryLedgerState(context, {publicTranscript: []}, plan.operations.map(op => operation(op, env)))
    context.currentPrivateState = privateState
    return results(context, plan.returns ? evaluate(plan.returns[0].expression, env) : [])
  }
}
