// Preload for the programs in tests/compact. Counts what a program compiles and compares.
// scripts/run-compact-comparisons.py loads this file and reads the counts.
import { createRequire } from 'node:module';
import { promisify } from 'node:util';
import { writeFileSync } from 'node:fs';

const require = createRequire(import.meta.url);
const assert = require('node:assert/strict');
const childProcess = require('node:child_process');
const compiler = process.argv[2];
const before = process.env.NOCTIUM_COMPACT_COMPILED;
const counts = { compiled: before ? 1 : 0, statusChecks: 0, compared: 0,
  sources: before ? [before] : [] };

// A program checks its tool versions before it compiles, so only later comparisons count.
for (const name of ['deepEqual', 'deepStrictEqual', 'doesNotMatch', 'equal', 'match',
  'notDeepEqual', 'notDeepStrictEqual', 'notEqual', 'notStrictEqual', 'ok', 'rejects',
  'strictEqual', 'throws']) {
  const compare = assert[name];
  assert[name] = (...values) => {
    if (counts.compiled > 0) counts.compared += 1;
    return compare(...values);
  };
}

// spawn and spawnSync report a failed compile only through a status, which the program must check.
function counted(start, checksStatus) {
  return (command, options, ...rest) => {
    const sources = command === compiler && Array.isArray(options)
      ? options.map(String).filter(option => option.endsWith('.compact')) : [];
    if (sources.length > 0) {
      counts.compiled += 1;
      counts.sources.push(...sources);
      if (checksStatus) counts.statusChecks += 1;
    }
    return start(command, options, ...rest);
  };
}

for (const [name, checksStatus] of [
  ['execFile', false], ['execFileSync', false], ['spawn', true], ['spawnSync', true]]) {
  const start = childProcess[name];
  childProcess[name] = counted(start, checksStatus);
  if (start[promisify.custom]) {
    childProcess[name][promisify.custom] = counted(start[promisify.custom], checksStatus);
  }
}

process.on('exit', () => {
  writeFileSync(process.env.NOCTIUM_COMPACT_COUNTS, JSON.stringify(counts));
});
