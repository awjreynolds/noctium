import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import path from 'node:path';
import { test } from 'node:test';

const SCRIPT = path.resolve(import.meta.dirname, '../scripts/check-unbound-names.mjs');
const WORKER = 'sdk/web/tests/transaction-replay.mjs';
const FRAGMENT = 'sdk/typescript/test/park-accepted.mjs';

function check(t, files) {
  const root = mkdtempSync(path.join(tmpdir(), 'unbound-names.'));
  t.after(() => rmSync(root, { recursive: true }));
  execFileSync('git', ['init', '--quiet', root]);
  for (const [name, text] of Object.entries(files)) {
    mkdirSync(path.dirname(path.join(root, name)), { recursive: true });
    writeFileSync(path.join(root, name), text);
  }
  const run = spawnSync(process.execPath, [SCRIPT, root], { encoding: 'utf8' });
  return { status: run.status, lines: run.stderr.split('\n').filter(Boolean) };
}

test('a file whose names are all defined passes', t => {
  const good = `import {a} from './missing.mjs'
    export const f = ({config}) => config.srs + a + process.pid + URL.length + (typeof b)
    var b`;
  assert.deepEqual(check(t, { 'good.mjs': good, 'sdk/web/page.js': 'postMessage(location.href)' }),
    { status: 0, lines: [] });
});

test('each way to use an unbound name is reported with its line', t => {
  const cases = {
    'a.mjs': 'const deploy = ({descriptor}) => [\n  descriptor, config.srs]',
    'b.js': 'const o = {config}',
    'c.ts': 'export const near = 1\nexport const x: Missing | Lost.Part = nearr',
    'd.mjs': 'config = 1',
    'e.cjs': 'test("a runner name", $, Bun)',
    'f.mjs': '// @ts-nocheck\n// @ts-ignore\nconfig()',
    'g.mjs': 'name + event + status',
    'sdk/web/h.mjs': 'close(config)',
    'i.mjs': 'postMessage(document)',
    'j.ts': 'const shared = 1',
    'k.ts': 'shared',
  };
  assert.deepEqual(check(t, cases), { status: 1, lines: [
    'a.mjs:2: nothing defines config', 'b.js:1: nothing defines config',
    'c.ts:2: nothing defines Missing', 'c.ts:2: nothing defines Lost',
    'c.ts:2: nothing defines nearr',
    'd.mjs:1: nothing defines config',
    'e.cjs:1: nothing defines test', 'e.cjs:1: nothing defines $',
    'e.cjs:1: nothing defines Bun',
    'f.mjs:3: nothing defines config',
    'g.mjs:1: nothing defines name', 'g.mjs:1: nothing defines event',
    'g.mjs:1: nothing defines status',
    'i.mjs:1: nothing defines postMessage', 'i.mjs:1: nothing defines document',
    'k.ts:1: nothing defines shared',
    'sdk/web/h.mjs:1: nothing defines config',
  ] });
});

test('a file that cannot be parsed is refused', t => {
  assert.deepEqual(check(t, { 'a.mjs': 'const = 1' }), { status: 1, lines: [
    'a.mjs: the file cannot be parsed, so its names are not checked'] });
});

test('a fragment may use the names of the worker that a replay adds it to', t => {
  const worker = 'const journal = 1\nfunction check() {}\nmissing()';
  const files = { [WORKER]: worker, [FRAGMENT]: 'check(journal)\nlost()' };
  assert.deepEqual(check(t, files), {
    status: 1, lines: [
      `${FRAGMENT}:2: nothing defines lost`, `${WORKER}:3: nothing defines missing`] });
});

test('an import of a name that its file does not export is reported', t => {
  const cases = {
    'a.ts': 'const kept = 1\nexport const moved = kept',
    'b.mjs': `import { moved } from './a.ts'\nimport { gone } from './a.ts'\nmoved(gone)`,
    'c.ts': `import { kept } from './a.ts'\nkept`,
    'd.mjs': `import { move } from './a.ts'\nmove`,
  };
  assert.deepEqual(check(t, cases), { status: 1, lines: [
    'b.mjs:2: no such export: gone', 'c.ts:1: no such export: kept', 'd.mjs:1: no such export: move',
  ] });
});
