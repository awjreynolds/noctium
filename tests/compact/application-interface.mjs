import assert from 'node:assert/strict';
import { withCompact } from './support/compiler.mjs';

const contract = `
  export enum Phase { open, closed }
  contract Other { circuit go(x: Uint<8>): Uint<16>; }
  export ledger phase: Phase;
  export ledger total: Uint<64>;
  export ledger known: Set<Uint<8>>;
  export ledger tree: MerkleTree<3, Uint<8>>;
  ledger hidden: Uint<8>;
  export sealed ledger other: Other;
  constructor(callee: Other) { total = 5; hidden = 1; other = disclose(callee); }
  export pure circuit double(x: Uint<8>): Uint<16> { return x * 2; }
  export pure circuit encode(x: Uint<16>): Bytes<4> { return serialize<Uint<16>, 4>(x); }
  export circuit add(x: Uint<8>): [] {
    total = (total + disclose(x)) as Uint<64>;
    phase = Phase.closed;
    known.insert(disclose(x));
    tree.insert(disclose(x));
  }
  export circuit relay(x: Uint<8>): Uint<16> { return other.go(disclose(x)); }`;

await withCompact('application-interface', async ({ accepted, load, runtime }) => {
  const module = await load(accepted('contract', contract));
  assert.deepEqual(Object.keys(module.pureCircuits), ['double', 'encode']);
  assert.equal(module.pureCircuits.double(21n), 42n);
  assert.throws(() => module.pureCircuits.double(256n), /Uint<0\.\.256>/);

  const wallet = '00'.repeat(32);
  const callee = { bytes: new Uint8Array(32).fill(6) };
  const instance = new module.Contract({});
  const { currentContractState } = await instance.initialState(
    runtime.createConstructorContext(null, wallet), callee);
  const { context } = await instance.circuits.add(runtime.createCircuitContext({
    circuitId: 'add', contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: currentContractState.data, privateState: null,
  }), 4n);
  const view = module.ledger(context.callContext.currentQueryContext.state);
  assert.deepEqual(Object.keys(view).toSorted(), ['known', 'other', 'phase', 'total', 'tree']);
  assert.deepEqual([view.phase, view.total, view.other], [module.Phase.closed, 9n, callee]);
  assert.deepEqual([...view.known], [4n]);
  assert.equal(view.tree.firstFree(), 1n);
  assert.equal(view.tree.findPathForLeaf(4n).leaf, 4n);
  assert.equal(view.tree.findPathForLeaf(5n), undefined);

  const byte = { tag: 'Uint', maxval: '255' };
  const wide = { tag: 'Uint', maxval: '65535' };
  assert.deepEqual(module.circuitSignatures.relay,
    { pure: false, provable: true, argumentTypes: [byte], resultType: wide });
  assert.deepEqual(module.declaredInterfaces,
    { Other: { go: { argumentTypes: [byte], resultType: wide } } });

  const uint16 = new runtime.CompactTypeUnsignedInteger(65535n, 2);
  const encoded = runtime.serialize(uint16, 4, 300n, 0, 0);
  assert.deepEqual([...encoded], [0, 0, 44, 1]);
  assert.deepEqual(encoded, module.pureCircuits.encode(300n));
  assert.equal(runtime.deserialize(uint16, encoded, 0, 0), 300n);
  assert.throws(() => runtime.deserialize(uint16, encoded, 1, 0), /version mismatch/);
  return { pureCircuits: 2, viewFields: Object.keys(view).length, signatures: 4 };
});
