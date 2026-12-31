import { createHash } from 'node:crypto';
import { readFileSync, readdirSync } from 'node:fs';
import { join } from 'node:path';
import { CONTRACTS } from './contracts.mjs';

export const ROOT = join(import.meta.dirname, '../../..');
const FOLDERS = ['tests/compact/usual', 'runtime/src/bin/noctium-replay'];
const FILES = ['tests/compact/usual-contracts.mjs', 'runtime/src/bin/noctium-replay.rs'];
const UNUSED = ['tests/compact/usual/usual.test.mjs'];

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

/** Returns each file that is changed, missing or too many in the inputs of a record. */
export function changedInputs(record, present = inventory()) {
  return [...new Set([...Object.keys(present), ...Object.keys(record.inputs)])].sort()
    .filter(path => present[path] !== record.inputs[path]);
}
