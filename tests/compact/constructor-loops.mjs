import assert from 'node:assert/strict';
import { withCompact } from './support/compiler.mjs';

await withCompact('constructor-loops', async ({ accepted, load, runtime }) => {
  const { Contract, ledger } = await load(accepted('constructor-loops', `
    export ledger total: Counter;
    export ledger slots: Map<Field, Field>;
    ledger members: Set<Uint<16>>;
    ledger saved: Uint<16>;
    circuit bump(n: Uint<16>): [] { total.increment(disclose(n)); }
    constructor(amount: Uint<16>, enabled: Boolean) {
      saved = disclose(amount);
      const delta = saved;
      total += 2;
      total -= 1;
      assert(total.read() == 1, "counter order");
      total.resetToDefault();
      members.insert(delta);
      assert(members.member(delta), "missing member");
      members.remove(delta);
      assert(!members.member(delta), "member survived removal");
      members.insert(delta);
      members.resetToDefault();
      assert(!members.member(delta), "member survived reset");
      slots.insert(7 as Field, 4 as Field);
      assert(slots.lookup(7 as Field) == (4 as Field), "wrong map value");
      slots.remove(7 as Field);
      for (const index of 1..4) {
        const i = index as Field;
        const squared = i * i;
        slots.insert(i, squared);
        if (disclose(enabled)) { bump(delta); } else { total.increment(1); }
      }
      bump(delta);
    }
    export circuit inspect(): [Uint<64>, Field, Uint<64>] {
      return [total.read(), slots.lookup(3 as Field), slots.size()];
    }`));
  const contract = new Contract({});
  for (const enabled of [false, true]) {
    const { currentContractState } = await contract.initialState(
      runtime.createConstructorContext(null, '00'.repeat(32)), 5n, enabled);
    const { total, slots } = ledger(currentContractState.data);
    assert.equal(total, enabled ? 20n : 8n);
    assert.deepEqual(new Map(slots), new Map([[1n, 1n], [2n, 4n], [3n, 9n]]));
  }
  return { enabled: 20, disabled: 8, squares: [1, 4, 9] };
});
