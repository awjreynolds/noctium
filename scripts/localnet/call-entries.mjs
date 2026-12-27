export function callEntries(ledger, extrinsic, transactionId, address) {
  const bytes = Buffer.from(extrinsic.replace(/^0x/, ''), 'hex');
  const start = bytes.indexOf('midnight:transaction[');
  if (start < 0) throw new Error('Missing Midnight transaction');
  const transaction = ledger.Transaction.deserialize('signature', 'proof', 'binding', bytes.subarray(start));
  if (transaction.transactionHash() !== transactionId) throw new Error('Transaction hash mismatch');
  const names = new Set();
  for (const intent of transaction.intents.values()) {
    for (const action of intent.actions) {
      if (action instanceof ledger.ContractCall && action.address === address) {
        const name = action.entryPoint;
        names.add(typeof name === 'string' ? name : new TextDecoder('utf-8', { fatal: true }).decode(name));
      }
    }
  }
  if (!names.size) throw new Error('Missing call for contract address');
  return [...names];
}
