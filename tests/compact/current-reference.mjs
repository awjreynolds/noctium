// Ledger 9 diagnostics only. Leave the frozen 0.36.1 fixtures unchanged.
import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const candidate = process.argv[2] === '--candidate';
assert.equal(process.argv.length, candidate ? 3 : 2, 'usage: node tests/compact/current-reference.mjs [--candidate]');
const [version, revision, language, pkg, runtime] = candidate
  ? ['0.38.0-rc.1', 'cdf873dcc', '0.30', '@midnightntwrk/compact-runtime-v1', '0.23.0']
  : ['0.37.0', '60d8bf030', '0.29', '@midnight-ntwrk/compact-runtime', '0.22.0'];
const root = fileURLToPath(new URL('../../', import.meta.url));
const tools = resolve(root, 'build/toolchains/compact', version);
const compiler = join(tools, 'compactc');
const query = flag => execFileSync(compiler, [flag], { encoding: 'utf8' }).trim();
const identity = query('--version');
assert.ok(identity.startsWith(version + ' (' + revision + ' '), identity);
assert.equal(query('--language-version'), language + '.0');
assert.equal(query('--runtime-version'), runtime);
assert.equal(query('--ledger-version'), 'zkir-3.2.1');
const installed = JSON.parse(readFileSync(join(tools, 'node_modules', pkg, 'package.json'), 'utf8'));
assert.equal(installed.name, pkg);
assert.equal(installed.version, runtime);

const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const dir = mkdtempSync(join(experiments, 'compact-current-'));
function source(name) {
  return readFileSync(new URL(name + '.compact', import.meta.url), 'utf8')
    .replace('language_version 0.28;', 'language_version ' + language + ';');
}
function compile(name, code, status = 0, diagnostic) {
  const input = join(dir, name + '.compact');
  const output = join(dir, name);
  writeFileSync(input, code);
  const result = spawnSync(compiler, ['--skip-zk', input, output], { encoding: 'utf8' });
  if (result.error) throw result.error;
  const log = result.stderr + result.stdout;
  assert.equal(result.status, status, name + ': ' + log);
  if (diagnostic) assert.match(log, diagnostic);
  return pathToFileURL(join(output, 'contract/index.js')).href;
}

try {
  symlinkSync(join(tools, 'node_modules'), join(dir, 'node_modules'), 'dir');
  for (const name of ['JubjubScalarSerializeProbe', 'ScalarSerializeControl']) {
    let code = source(name);
    if (candidate) {
      compile(name + 'Short', code, 255, /actual serialized size 34 exceeds specified length 32/);
      code = code.replace('Bytes<32>', 'Bytes<34>').replace(', 32>', ', 34>');
    }
    const { pureCircuits } = await import(compile(name, code));
    const expected = new Uint8Array(candidate ? 34 : 32);
    expected[candidate ? 2 : 0] = 7;
    assert.deepEqual(pureCircuits.encode(7n), expected);
  }
  const list = source('ForeignScalarListMaybe');
  const head = list.indexOf('export circuit head(');
  assert.ok(head > 0);
  const push = list.slice(0, head);
  assert.ok(push.includes('values.pushFront('));
  compile('Push', push);
  compile('Head', list, 254, /failed assertion cannot-happen .*reduce-to-zkir\.ss/);
  console.log(identity, pkg, runtime, 'scalar bytes verified, push compiled, #857 reproduced');
} finally {
  rmSync(dir, { recursive: true, force: true });
}
