import { setTimeout as sleep } from 'node:timers/promises';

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
export async function addNodeReasons(report, readLog, seconds = 10) {
  const entries = [...report.calls, ...report.refusals].filter(({ expectedReason }) => expectedReason);
  const key = entry => entry.refusedTransaction ?? entry.identifiers.join();
  const end = Date.now() + seconds * 1000;
  let reasons = logged(await readLog());
  while (entries.some(entry => !reasons.has(key(entry))) && Date.now() < end) {
    await sleep(Math.min(500, end - Date.now()));
    reasons = logged(await readLog());
  }
  for (const entry of entries) {
    const { expectedReason } = entry;
    const transaction = key(entry);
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
