import { deepStrictEqual, throws } from 'node:assert/strict';
import test from 'node:test';
import { checkCoinEvidence, coinEvidence } from './coin-receipt.mjs';

const artifacts = [
  { name: 'Relay.pass', circuit: '1'.repeat(64), plan: '2'.repeat(64) },
  { name: 'Inbox.take', circuit: '3'.repeat(64), plan: '4'.repeat(64) },
];
const finality = { transactionId: 'a'.repeat(64), blockHash: '0x' + 'b'.repeat(64), blockHeight: 8 };
const calls = artifacts.map(({ name }) => {
  const [contract, operation] = name.split('.');
  return { contract, operation, finality, result: 'applied', state: 'as expected' };
});
const receipt = () => ({ calls: structuredClone(calls), ...coinEvidence(calls, artifacts) });

test('one finalized transaction binds both operations and both plans', () => {
  const record = receipt();
  checkCoinEvidence(record, calls, artifacts);
  deepStrictEqual(record.transactions, [{ transactionId: finality.transactionId, height: 8,
    blockHash: 'b'.repeat(64), outcome: 'TxApplied', operations: ['Relay.pass', 'Inbox.take'] }]);
});

for (const [name, alter] of Object.entries({
  'missing digest': r => delete r.impacts['Relay.pass'],
  'digest of another call': r => r.impacts['Relay.pass'] = r.impacts['Inbox.take'],
  'missing transaction': r => r.transactions.pop(),
  'wrong operation': r => r.transactions[0].operations[0] = 'Inbox.take',
  'wrong call': r => r.calls[0].operation = 'take',
})) test(`refuses ${name}`, () => {
  const record = receipt();
  alter(record);
  throws(() => checkCoinEvidence(record, calls, artifacts), { name: 'AssertionError' });
});

test('the live coin receipt separates partial calls and groups the two-contract payment', async () => {
  const { readFile } = await import('node:fs/promises');
  const path = new URL('../../docs/development/coin-claims-localnet-receipt-v2.json', import.meta.url);
  const record = JSON.parse(await readFile(path, 'utf8'));
  const bundled = Object.entries(record.circuits).map(([name, circuit]) => ({ name, circuit, plan: record.impacts[name] }));
  deepStrictEqual([bundled.length, record.calls.length, record.refusals.length, record.transactions.length], [24, 31, 17, 28]);
  deepStrictEqual(record.calls.filter(call => call.result !== 'applied').map(call => call.operation), ['twoParts', 'readBack']);
  deepStrictEqual(record.transactions.at(-1).operations, ['CoinRelay.passOn', 'CoinInbox.take']);
  const { circuits, impacts, transactions } = record;
  deepStrictEqual(coinEvidence(record.calls, bundled), { circuits, impacts, transactions });
  checkCoinEvidence(record, record.calls, bundled);
});
