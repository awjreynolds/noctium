import { createRequire } from 'node:module';

const preview = createRequire(new URL('../preview/package.json', import.meta.url));

export function partialAddress(extrinsic, transactionId) {
  const ledger = preview('@midnightntwrk/ledger-v10');
  const bytes = extrinsic.method.args[0].toU8a(true);
  const transaction = ledger.Transaction.deserialize('signature', 'proof', 'binding', bytes);
  if (transaction.transactionHash() !== transactionId) {
    throw new Error('Partial transaction ID differs from the event');
  }
  const calls = [...transaction.intents.values()]
    .flatMap((intent) => intent.actions)
    .filter((action) => action instanceof ledger.ContractCall);
  if (calls.length !== 1) throw new Error('Expected exactly one contract call in a partial transaction');
  return calls[0].address;
}
