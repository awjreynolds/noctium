import { createHash } from 'node:crypto';
import { readFileSync, readdirSync } from 'node:fs';
import { join } from 'node:path';
import { CONTRACTS } from './contracts.mjs';

export const ROOT = join(import.meta.dirname, '../../..');
const FOLDERS = ['tests/compact/usual', 'runtime/src/bin/noctium-replay'];
const FILES = ['tests/compact/usual-contracts.mjs', 'runtime/src/bin/noctium-replay.rs'];
const UNUSED = ['usual.test', 'ledger', 'ledger.test']
  .map(name => `tests/compact/usual/${name}.mjs`);
const ON_LEDGER = [
  ...['compact-side', 'compare', 'contracts', 'ledger', 'noctium-side', 'planned',
    'public-actions'].map(name => `tests/compact/usual/${name}.mjs`),
  'tests/compact/usual/public.json',
  ...['compare-usual-ledger', 'replay-usual-localnet', 'usual-trace', 'usual_plan']
    .map(name => `scripts/proofs/${name}.py`),
  ...['usual', 'usual/live', 'usual/verify']
    .map(name => `runtime/src/localnet/tests/${name}.rs`),
];

const digest = path =>
  createHash('sha256').update(readFileSync(join(ROOT, path))).digest('hex');

/** Returns the digest of each file that a run of the comparison depends on. */
export function inventory() {
  const within = FOLDERS.flatMap(folder =>
    readdirSync(join(ROOT, folder), { recursive: true, withFileTypes: true })
      .filter(entry => entry.isFile() && /\.(compact|json|lean|mjs|rs)$/.test(entry.name))
      .map(entry => join(entry.parentPath, entry.name).slice(ROOT.length + 1)));
  const all = new Set([...within, ...FILES, ...CONTRACTS.map(({ noctium }) => noctium)]);
  const paths = [...all].filter(path => !UNUSED.includes(path)).sort();
  return Object.fromEntries(paths.map(path => [path, digest(path)]));
}

/** Returns the digest of each file that the comparison of a network run depends on. */
export function ledgerInventory() {
  const sources = CONTRACTS.flatMap(({ name, twin, noctium }) =>
    [noctium, `tests/compact/usual/${twin ?? name}.compact`]);
  return Object.fromEntries([...ON_LEDGER, ...sources].sort().map(path => [path, digest(path)]));
}

/** Returns each file that is changed, missing or too many in the inputs of a record. */
export function changedInputs(record, present = inventory()) {
  return [...new Set([...Object.keys(present), ...Object.keys(record.inputs)])].sort()
    .filter(path => present[path] !== record.inputs[path]);
}
