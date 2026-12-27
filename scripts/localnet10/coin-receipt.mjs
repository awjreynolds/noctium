import { deepStrictEqual, match, ok } from 'node:assert/strict';

const digest = /^[0-9a-f]{64}$/;

export function coinEvidence(calls, artifacts) {
  const circuits = {}, impacts = {};
  for (const { name, circuit, plan } of artifacts) {
    match(circuit, digest);
    match(plan, digest);
    circuits[name] = circuit;
    impacts[name] = plan;
  }
  const transactions = new Map();
  for (const { contract, operation, result, state, finality } of calls) {
    const name = `${contract}.${operation}`;
    ok(Object.hasOwn(circuits, name), `Unknown coin operation ${name}`);
    ok(state === 'as expected', 'Unexpected coin state');
    const { transactionId, blockHash, blockHeight: height } = finality;
    match(transactionId, digest);
    const hash = blockHash.replace(/^0x/, '');
    match(hash, digest);
    ok(Number.isSafeInteger(height) && height > 0, 'Invalid block height');
    if (result === 'applied before the checkpoint only') continue;
    ok(result === 'applied', 'Unexpected coin outcome');
    const identity = { transactionId, blockHash: hash, height, outcome: 'TxApplied' };
    const previous = transactions.get(transactionId);
    if (previous) {
      const { operations, ...prior } = previous;
      deepStrictEqual(identity, prior);
      operations.push(name);
    } else transactions.set(transactionId, { ...identity, operations: [name] });
  }
  ok(transactions.size, 'Missing applied transactions');
  return { circuits, impacts, transactions: [...transactions.values()] };
}

export function checkCoinEvidence(receipt, calls, artifacts) {
  deepStrictEqual(receipt.calls, calls);
  for (const { name, circuit, plan } of artifacts) {
    ok(receipt.circuits[name] === circuit, `Wrong circuit for ${name}`);
    ok(receipt.impacts[name] === plan, `Wrong Impact digest for ${name}`);
  }
  const expected = calls.filter(call => call.result === 'applied');
  const seen = new Set();
  const actual = receipt.transactions.flatMap(({ transactionId, blockHash, height, outcome, operations }) => {
    ok(outcome === 'TxApplied' && !seen.has(transactionId) && operations.length, 'Invalid coin transaction');
    seen.add(transactionId);
    return operations.map(name => [name, transactionId, blockHash, height]);
  });
  deepStrictEqual(actual, expected.map(({ contract, operation, finality }) =>
    [`${contract}.${operation}`, finality.transactionId, finality.blockHash.replace(/^0x/, ''), finality.blockHeight]));
}
