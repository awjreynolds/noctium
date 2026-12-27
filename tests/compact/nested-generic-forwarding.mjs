import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeArgument] = process.argv.slice(2);
assert.ok(compactc && runtimeArgument,
  'usage: node tests/compact/nested-generic-forwarding.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimeArgument);
assert.equal(JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'))).version, '0.23.0');
const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const scratchRoot = join(root, 'build/experiments');
mkdirSync(scratchRoot, { recursive: true });
const scratch = mkdtempSync(join(scratchRoot, 'nested-generic-forwarding-'));

try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', join(root, 'tests/compact/NestedGenericForwarding.compact'), generated]);
  const info = JSON.parse(readFileSync(join(generated, 'compiler/contract-info.json')));
  assert.equal(info['compiler-commit'], 'd542da7d7b9ea109ecf73f44eca43e7bdeedcc56');
  const field = { 'type-name': 'Field' };
  const boolean = { 'type-name': 'Boolean' };
  const specs = [
    { name: 'fieldForward', type: field, maximum: 15, value: 19n, bound: 11n },
    { name: 'boolForward', type: boolean, maximum: 63, value: true, bound: 47n },
  ];
  assert.deepEqual(info.circuits.map(({ name }) => name), specs.map(({ name }) => name));
  for (const [index, { name, type, maximum }] of specs.entries()) {
    const uint = { 'type-name': 'Uint', maxval: maximum };
    assert.deepEqual(info.circuits[index].arguments, [
      { name: 'value', type }, { name: 'bound', type: uint },
    ]);
    assert.deepEqual(info.circuits[index]['result-type'],
      { 'type-name': 'Tuple', types: [type, uint] });
  }

  const invalid = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk',
    join(root, 'tests/compact/NestedGenericForwardingInvalid.compact'), join(scratch, 'invalid')],
  { encoding: 'utf8' });
  assert.ifError(invalid.error);
  assert.ok(invalid.status > 0);
  assert.match(`${invalid.stdout}\n${invalid.stderr}`,
    /supplied generic values:[\s\S]*<size 16, type Field>[\s\S]*<type, size>/);
  assert.equal(existsSync(join(scratch, 'invalid')), false);

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet));
  for (const spec of specs) {
    const context = runtime.createCircuitContext({
      circuitId: spec.name,
      contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: wallet,
      contractState: currentContractState.data,
      privateState: null,
    });
    const { result } = await contract.circuits[spec.name](context, spec.value, spec.bound);
    assert.deepEqual(result, [spec.value, spec.bound]);
    const rejected = contract.circuits[spec.name](context, spec.value, BigInt(spec.maximum + 1));
    await assert.rejects(rejected, /Uint/);
  }
  console.log(JSON.stringify({ compiler, runtime: runtime.versionString, specs },
    (_, value) => typeof value === 'bigint' ? value.toString() : value));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
