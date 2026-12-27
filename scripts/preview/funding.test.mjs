import assert from 'node:assert/strict';
import test from 'node:test';
import { bech32m } from '@scure/base';
import { checkGenesis } from '../localnet10/stack.mjs';
import { fundingTarget } from '../localnet10/wallet.mjs';

const bytes = Buffer.alloc(32, 42);
const encode = (prefix, payload = bytes) => bech32m.encode(prefix, bech32m.toWords(payload), false);
const local = encode('mn_addr_undeployed');
const target = (address) => fundingTarget(['fund', 'undeployed', address]);

test('fund decodes a local unshielded address', () => assert.deepEqual(target(local).data, bytes));
test('fund requires the explicit undeployed network', () => {
  for (const id of ['mainnet', 'preview', 'undeployed2', ''])
    assert.throws(() => fundingTarget(['fund', id, local]), /requires undeployed/);
});
test('fund rejects foreign networks even for the same key', () => {
  for (const prefix of ['mn_addr', 'mn_addr_preview', 'mn_addr_undeployed2'])
    assert.throws(() => target(encode(prefix)), /Expected undeployed/);
});
test('fund rejects extra address segments', () =>
  assert.throws(() => target(encode('mn_addr_undeployed_other')), /Non-canonical/));
test('fund rejects other credential types, lengths and corrupt checksums', () => {
  assert.throws(() => target(encode('mn_dust_undeployed')), /Expected type/);
  assert.throws(() => target(encode('mn_addr_undeployed', bytes.subarray(1))), /32 bytes/);
  assert.throws(() => target(local.slice(0, -1) + (local.endsWith('q') ? 'p' : 'q')), /checksum/i);
});
test('fund refuses incomplete or ambiguous arguments', () => {
  for (const args of [['fund'], ['send', 'undeployed', local], ['fund', 'undeployed', local, 'preview']])
    assert.throws(() => fundingTarget(args), /Usage/);
});
test('fund rejects an unexpected genesis block', () =>
  assert.throws(() => checkGenesis('0x' + '00'.repeat(32)), /Unexpected genesis/));
