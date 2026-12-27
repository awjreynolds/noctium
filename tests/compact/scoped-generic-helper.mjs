import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeArgument] = process.argv.slice(2);
assert.ok(compactc && runtimeArgument,
  'usage: node tests/compact/scoped-generic-helper.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimeArgument);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/ScopedGenericHelper.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'scoped-generic-helper-'));

try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });

  const interfacePath = join(generated, 'compiler/contract-info.json');
  const interfaceInfo = JSON.parse(readFileSync(interfacePath, 'utf8'));
  assert.equal(interfaceInfo['compiler-commit'], 'd542da7d7b9ea109ecf73f44eca43e7bdeedcc56');
  assert.deepEqual(interfaceInfo.circuits.map(({ name }) => name), ['compare']);
  const [compare] = interfaceInfo.circuits;
  const uint8 = { 'type-name': 'Uint', maxval: 255 };
  const uint16 = { 'type-name': 'Uint', maxval: 65535 };
  assert.deepEqual(compare.arguments, [
    { name: 'small', type: uint8 },
    { name: 'wide', type: uint16 },
  ]);
  assert.deepEqual(compare['result-type'], { 'type-name': 'Tuple', types: [uint8, uint16] });

  const validSource = readFileSync(source, 'utf8');
  const wrongArity = validSource.replace(
    'observeAs<Uint<8>>(small as Field, wide as Field)',
    'observeAs<Uint<8>>(small as Field)',
  );
  assert.notEqual(wrongArity, validSource);
  const wrongArityPath = join(scratch, 'wrong-arity.compact');
  writeFileSync(wrongArityPath, wrongArity);
  const rejected = spawnSync(compactc,
    ['--feature-ledger-10', '--skip-zk', wrongArityPath, join(scratch, 'wrong-arity')], { encoding: 'utf8' });
  assert.ifError(rejected.error);
  assert.ok(rejected.status > 0, 'Compact should reject a one-argument call to observeAs');
  assert.match(`${rejected.stdout}\n${rejected.stderr}`,
    /no compatible function named observeAs[\s\S]*supplied argument types:\s*\(Field\)[\s\S]*\(Field, Field\)/);

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');

  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({
    observe: ({ privateState }, left, right) => {
      const { calls, responses } = privateState;
      calls.push([left, right]);
      return [privateState, responses[calls.length - 1] ?? left];
    },
  });
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet),
  );
  const invoke = (inputs, responses = []) => {
    const calls = [];
    const context = runtime.createCircuitContext({
      circuitId: 'compare',
      contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: wallet,
      contractState: currentContractState.data,
      privateState: { calls, responses },
    });
    return { calls, execution: contract.circuits.compare(context, ...inputs) };
  };

  const cases = [];
  for (const [small, wide] of [[7n, 513n], [255n, 65535n]]) {
    const inputs = [small, wide];
    const { calls, execution } = invoke(inputs);
    const { result } = await execution;
    assert.deepEqual(calls, [[small, wide], [wide, small]]);
    assert.deepEqual(result, inputs);
    cases.push({ inputs, calls, result });
  }

  const smallOverflow = invoke([256n, 513n]);
  await assert.rejects(smallOverflow.execution, /compare argument 1 .*Uint<0\.\.256>/);
  assert.deepEqual(smallOverflow.calls, []);
  const wideOverflow = invoke([7n, 65536n]);
  await assert.rejects(wideOverflow.execution, /compare argument 2 .*Uint<0\.\.65536>/);
  assert.deepEqual(wideOverflow.calls, []);

  const smallResponseOverflow = invoke([7n, 513n], [256n]);
  await assert.rejects(smallResponseOverflow.execution, /cast .*greater than 255/);
  assert.deepEqual(smallResponseOverflow.calls, [[7n, 513n]]);
  const wideResponseOverflow = invoke([7n, 513n], [7n, 65536n]);
  await assert.rejects(wideResponseOverflow.execution, /cast .*greater than 65535/);
  assert.deepEqual(wideResponseOverflow.calls, [[7n, 513n], [513n, 7n]]);

  await assert.rejects(invoke([7n, 513n], [8n]).execution, /first observation must match small/);
  await assert.rejects(invoke([7n, 513n], [7n, 514n]).execution, /second observation must match wide/);

  console.log(JSON.stringify({
    compiler: compilerVersion,
    runtime: runtime.versionString,
    argumentMaxima: [uint8.maxval, uint16.maxval],
    cases,
  }, (_, value) => typeof value === 'bigint' ? value.toString() : value));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
