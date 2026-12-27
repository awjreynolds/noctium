function logged(log) {
  const reasons = new Map();
  const add = (transaction, reason) => reasons.set(transaction, (reasons.get(transaction) ?? new Set()).add(reason.trim()));
  for (const [, transaction, reason] of log.matchAll(/Rejected transaction (\w+) from mempool: (.*)/g)) add(transaction, reason);
  const failed = /Non guaranteed part of the transaction failed tx_hash = \[(.*)\], segments = \[(.*)\]/g;
  for (const [, identifiers, segments] of log.matchAll(failed)) {
    const hex = [...identifiers.matchAll(/Ok\(\[([\d, ]+)\]\)/g)].map(([, bytes]) => Buffer.from(bytes.split(',').map(Number)).toString('hex'));
    add(hex.join(), segments);
  }
  return reasons;
}

/** Replace the reason that the ledger rules predict for each entry by the equal one that the node logged. */
export function addNodeReasons(report, log) {
  const reasons = logged(log);
  const entries = [...report.calls, ...report.refusals].filter(({ expectedReason }) => expectedReason);
  for (const entry of entries) {
    const { expectedReason, identifiers, refusedTransaction } = entry;
    const transaction = refusedTransaction ?? identifiers.join();
    const [reason, ...others] = reasons.get(transaction) ?? [];
    const name = entry.case ?? entry.operation;
    if (!reason || others.length) throw new Error(`${name}: the node logged ${reason ? 'more than one reason' : 'no reason'}`);
    if (reason !== expectedReason) throw new Error(`${name}: the node logged\n${reason}\nnot\n${expectedReason}`);
    entry.nodeReason = reason;
    delete entry.expectedReason;
    delete entry.identifiers;
    delete entry.case;
    reasons.delete(transaction);
  }
  if (reasons.size) throw new Error(`The node also refused ${[...reasons].map(([key, value]) => `${key}: ${[...value]}`)}`);
}
