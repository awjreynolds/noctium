import assert from 'node:assert/strict';
import { mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { withCompact } from './support/compiler.mjs';

const part = value => `circuit part(): Uint<8> { return ${value}; }\n`;

await withCompact('include-search-path', async ({ scratch, run, load }) => {
  const [source, first, second] = ['source', 'first', 'second'].map(name => {
    mkdirSync(join(scratch, name));
    return join(scratch, name);
  });
  const main = join(source, 'main.compact');
  writeFileSync(main, 'pragma language_version 0.30;\nimport CompactStandardLibrary;\n'
    + 'include "part";\nimport "names";\n'
    + 'export pure circuit f(): [Uint<8>, Uint<8>] { return [part(), named()]; }\n');
  writeFileSync(join(first, 'part.compact'), part(1));
  writeFileSync(join(second, 'part.compact'), part(2));
  writeFileSync(join(second, 'names.compact'),
    'module names { export circuit named(): Uint<8> { return 3; } }\n');

  const missing = run(main, join(scratch, 'missing'));
  assert.equal(missing.status, 255);
  assert.match(missing.message, /failed to locate file "part\.compact"/);

  const result = async (name, options) => {
    const compiled = run(main, join(scratch, name), options);
    assert.equal(compiled.status, 0, compiled.message);
    return (await load(compiled.output)).pureCircuits.f();
  };
  const both = `${first}:${second}`;
  assert.deepEqual(await result('flag', { flags: ['--compact-path', both] }), [1n, 3n]);
  assert.deepEqual(await result('variable', { environment: { COMPACT_PATH: both } }), [1n, 3n]);
  assert.deepEqual(await result('flag-wins',
    { flags: ['--compact-path', second], environment: { COMPACT_PATH: both } }), [2n, 3n]);
  writeFileSync(join(source, 'part.compact'), part(9));
  assert.deepEqual(await result('beside', { flags: ['--compact-path', both] }), [9n, 3n]);
  return { order: ['folder of the including file', 'search path from left to right'] };
});
