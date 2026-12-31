import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { copyFileSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const [compactc, runtimePath, noctium = '.lake/build/bin/noctium'] = process.argv.slice(2);
assert.ok(compactc, 'usage: node tests/compact/pure-bindings.mjs <compactc-0.38.0>');
const fixture = 'tests/compact/PureBindings.lean';
const read = file => readFileSync(file, 'utf8');
const runtime = resolve(runtimePath ?? 'scripts/compact-reference/node_modules/@midnightntwrk/compact-runtime-v2');
const run = (command, args, refusal) => {
  const { status, error, stdout, stderr } = spawnSync(command, args, { encoding: 'utf8' });
  if (error) throw error;
  assert.notEqual(status, null, stderr);
  if (refusal) {
    assert.notEqual(status, 0, 'unexpected success: ' + args.join(' '));
    assert.match(stdout + stderr, refusal);
  } else assert.equal(status, 0, stdout + stderr);
  return stdout;
};

assert.match(run(compactc, ['--version']), /^0\.38\.0 \(d542da7d7/);
assert.equal(JSON.parse(read(join(runtime, 'package.json'))).version, '0.23.0');
mkdirSync('build/experiments', { recursive: true });
const work = mkdtempSync('build/experiments/pure-bindings-');
const local = name => join(work, name);
const sdk = resolve(local('sdk'));
const write = (name, text) => {
  writeFileSync(local(name), text);
  return local(name);
};

function compile(name, file, refusal) {
  run(noctium, ['compile', file, '--bindings', 'typescript', '--output', local(name)], refusal);
  return local(name + '/bindings/typescript/pureCircuits.ts');
}

function buildSdk() {
  mkdirSync(sdk);
  copyFileSync('sdk/typescript/package.json', join(sdk, 'package.json'));
  let tsc = 'sdk/typescript/node_modules/.bin/tsc';
  if (!existsSync(tsc)) {
    copyFileSync('sdk/typescript/package-lock.json', join(sdk, 'package-lock.json'));
    run('npm', ['ci', '--prefix', sdk, '--ignore-scripts', '--no-audit', '--no-fund']);
    tsc = join(sdk, 'node_modules/.bin/tsc');
  }
  run(tsc, ['-p', 'sdk/typescript', '--outDir', join(sdk, 'dist')]);
  return tsc;
}

function checkTypes(tsc, module) {
  const consumer = write('consumer.ts', `import { pureCircuits as p } from "./${module}.js"
const commitment: Uint8Array = p.bidHash(1n, new Uint8Array(32))
const price: bigint = p.quoteBid(1n, 2n, true)
const ok: boolean = p.smaller(0n, 1n)
`);
  const args = ['--strict', '--noUncheckedIndexedAccess', '--skipLibCheck', '--target', 'ES2022', '--module', 'NodeNext'];
  run(tsc, [...args, consumer]);
  const invalid = write('invalid.ts', `import { pureCircuits as p } from "./${module}.js"
p.quoteBid(0n, 1n, 0)
p.bidHash(1n, [1,2,3])
p.low(1)
p.smaller(0n)
`);
  const messages = run(tsc, [...args, '--noEmit', invalid], /TS2345/);
  for (const line of [2, 3, 4, 5]) assert.ok(messages.includes('invalid.ts(' + line + ','), messages);
}

function compare(p, reference, samples) {
  assert.deepEqual(Object.keys(p).sort(), Object.keys(reference).sort());
  assert.equal(samples.length, 68);
  assert.equal(p.checkedId(2n), reference.checkedId(2n));
  assert.deepEqual(p.tag(), reference.tag());
  assert.throws(() => p.tag(1n), /invalid_value/);
  for (const [amount, bytes, extra, digest, total] of samples) {
    const a = BigInt(amount);
    const bidder = Uint8Array.from(bytes);
    const x = BigInt(extra);
    const left = a % 256n;
    const right = x % 256n;
    assert.deepEqual(p.bidHash(a, bidder), Uint8Array.from(digest), 'Lean bidHash');
    assert.deepEqual(p.bidHash(a, bidder), reference.bidHash(a, bidder), 'Compact bidHash');
    assert.deepEqual(bidder, Uint8Array.from(bytes));
    const copy = bidder.slice();
    assert.equal(p.matching(bidder, copy), reference.matching(bidder, copy));
    for (const i of [0, 31]) {
      copy[i] ^= 1;
      assert.equal(p.matching(bidder, copy), reference.matching(bidder, copy));
      copy[i] ^= 1;
    }
    assert.equal(p.quoteBid(a, x, true), BigInt(total), 'Lean quoteBid');
    assert.equal(p.quoteBid(a, x, true), reference.quoteBid(a, x, true), 'Compact quoteBid');
    assert.equal(p.addOne(x), reference.addOne(x), 'field addition');
    assert.equal(p.low(left), reference.low(left), 'narrowing');
    assert.equal(p.smaller(left, right), reference.smaller(left, right), 'unsigned comparison');
    if (left >= right) assert.equal(p.difference(left, right), reference.difference(left, right));
    else assert.throws(() => p.difference(left, right), /invalid_value/);
  }
  const modulus = 52435875175126190479447740508185965837690552500527637822603658699938581184513n;
  for (const [name, ...args] of [
    ['checkedId', 0n], ['checkedId', 1n], ['quoteBid', 1n, 2n, false], ['quoteBid', 1n, 2n, 1], ['addOne', modulus], ['addOne', -1n],
    ['bidHash', 2n ** 64n, new Uint8Array(32)], ['bidHash', 1n, new Uint8Array(31)],
    ['bidHash', 1n, Array(32).fill(0)], ['low', 256n], ['low', 1], ['smaller', 0n],
    ['difference', 0n, 1n], ['smaller', 1n, 1n, 1n], ['smaller', -1n, 0n], ['smaller', 256n, 0n],
  ]) {
    assert.throws(() => p[name](...args), /invalid_value/, name + ' ' + args);
    assert.throws(() => reference[name](...args),
      /type error:|expected 2 arguments|failed assert:|cast from Field or Uint value to smaller Uint value failed/,
      name + ' ' + args);
  }
}

function checkImpurity() {
  const header = 'import Noctium.Frontend\nopen scoped Noctium\n';
  compile('witness', write('Witness.lean', header + `
noctium_witness secret() : Native
noctium_function fromWitness() : Native where
  return witness secret()
end
`), /fromWitness.*transitive effects/);
  compile('state', write('State.lean', header + `
noctium_private_state Wallet where
  cell total : Native
end
noctium_function fromState() : Native where
  read private Wallet.total as current
  return current
end
`), /fromState.*transitive effects/);
}

try {
  write('package.json', '{"type":"module"}');
  const tsc = buildSdk();
  for (const [scope, name, path] of [['@noctium', 'sdk', sdk], ['@midnightntwrk', 'compact-runtime-v2', runtime]]) {
    const parent = local('node_modules/' + scope);
    mkdirSync(parent, { recursive: true });
    symlinkSync(path, join(parent, name), 'dir');
  }
  const only = compile('only', write('Only.lean', read(fixture).split('noctium_witness_circuit')[0]));
  const mixed = compile('mixed', fixture);
  assert.equal(read(only), read(mixed));
  const { artifacts } = JSON.parse(read(local('mixed/noctium.json')));
  const bindings = artifacts.filter(item => item.role === 'typescriptBinding');
  assert.equal(bindings.length, 3);
  assert.equal(bindings.find(item => item.file === 'bindings/typescript/pureCircuits.ts').sha256,
    createHash('sha256').update(read(mixed)).digest('hex'));
  checkTypes(tsc, 'mixed/bindings/typescript/pureCircuits');
  run(compactc, ['--feature-ledger-10', '--skip-zk', 'tests/compact/PureBindings.compact', local('compact')]);
  const generated = await import(pathToFileURL(mixed.replace(/\.ts$/, '.js')));
  const compact = await import(pathToFileURL(local('compact/contract/index.js')));
  const rows = run('lake', ['env', 'lean', '--run', fixture]).trim().split('\n').filter(line => line.startsWith('['));
  compare(generated.pureCircuits, compact.pureCircuits, rows.map(line => JSON.parse(line)));
  checkImpurity();
  console.log('Passed 68 Lean and Compact comparisons, TypeScript and runtime errors, witness and state refusals');
} finally {
  console.log('Removing generated test directory', work);
  rmSync(work, { recursive: true, force: true });
}
