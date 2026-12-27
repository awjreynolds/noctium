import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';

const [compactc, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory,
  'usage: node tests/compact/named-composite-constructor.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');

const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/,
  `expected pinned Compact 0.38.0 compiler, got ${compilerVersion}`);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0', 'expected pinned Compact runtime 0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(projectRoot, 'tests/compact/NamedCompositeConstructor.compact');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1497-named-composite-constructor-'));

try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], {
    cwd: projectRoot,
    encoding: 'utf8',
  });

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const declaration = readFileSync(join(generated, 'contract/index.d.ts'), 'utf8');
  assert.match(declaration, /seed_0: \{ position: \{ amount: bigint,\s+enabled: boolean,\s+ignored: bigint\s+\},\s+extras: \[bigint, bigint\]/);
  const contractInfoBytes = readFileSync(join(generated, 'compiler/contract-info.json'));
  const contractInfo = JSON.parse(contractInfoBytes);
  assert.equal(contractInfo['compiler-commit'], 'd542da7d7b9ea109ecf73f44eca43e7bdeedcc56');
  assert.deepEqual(contractInfo.circuits.find(circuit => circuit.name === 'inspect')['result-type'], {
    'type-name': 'Tuple', types: [
      { 'type-name': 'Uint', maxval: 255 },
      { 'type-name': 'Boolean' },
      { 'type-name': 'Uint', maxval: 65535 },
    ],
  });
  assert.deepEqual(contractInfo.ledger.map(({ name, index }) => ({ name, index })), [
    { name: 'amount', index: 0 }, { name: 'enabled', index: 1 }, { name: 'count', index: 2 },
  ]);

  const walletKey = '00'.repeat(32);
  const seed = {
    position: { amount: 17n, enabled: true, ignored: 240n },
    extras: [23n, 241n],
  };
  const initialState = async argument => new Contract({}).initialState(
    runtime.createConstructorContext(null, walletKey), argument,
  );
  const { currentContractState } = await initialState(seed);
  const inspectContext = runtime.createCircuitContext({
    circuitId: 'inspect',
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: walletKey,
    contractState: currentContractState.data,
    privateState: null,
  });
  const inspected = await new Contract({}).circuits.inspect(inspectContext);
  assert.deepEqual(inspected.result, [17n, true, 23n]);

  const typeError = 'type error: Contract state constructor argument 1 (argument 2 as invoked from Typescript) at '
    + 'NamedCompositeConstructor.compact line 19 char 1; expected value of type struct Payload<position: struct '
    + 'Position<amount: Uint<0..256>, enabled: Boolean, ignored: Uint<0..256>>, extras: [Uint<0..65536>, Uint<0..256>]>';
  for (const [label, invalid, received] of [
    ['malformed used amount', {
      ...seed, position: { ...seed.position, amount: '17' },
    },
      "amount: '17', enabled: true, ignored: 240n }, extras: [ 23n, 241n ]"],
    ['out-of-range used amount', {
      ...seed, position: { ...seed.position, amount: 256n },
    },
      "amount: 256n, enabled: true, ignored: 240n }, extras: [ 23n, 241n ]"],
    ['malformed ignored record field', {
      ...seed, position: { ...seed.position, ignored: '240' },
    },
      "amount: 17n, enabled: true, ignored: '240' }, extras: [ 23n, 241n ]"],
    ['out-of-range ignored record field', {
      ...seed, position: { ...seed.position, ignored: 256n },
    },
      "amount: 17n, enabled: true, ignored: 256n }, extras: [ 23n, 241n ]"],
    ['malformed ignored tuple field', {
      ...seed, extras: [23n, '241'],
    },
      "amount: 17n, enabled: true, ignored: 240n }, extras: [ 23n, '241' ]"],
    ['out-of-range ignored tuple field', {
      ...seed, extras: [23n, 256n],
    },
      "amount: 17n, enabled: true, ignored: 240n }, extras: [ 23n, 256n ]"],
    ['out-of-range used tuple field', {
      ...seed, extras: [65_536n, 241n],
    },
      "amount: 17n, enabled: true, ignored: 240n }, extras: [ 65536n, 241n ]"],
  ]) {
    await assert.rejects(() => initialState(invalid),
      { message: `${typeError} but received { position: { ${received} }` }, label);
  }

  const sha = bytes => createHash('sha256').update(bytes).digest('hex');
  console.log(JSON.stringify({
    fixture: 'NamedCompositeConstructor',
    compiler: compilerVersion,
    runtime: runtimePackage.version,
    constructorArgument: {
      seed: { position: { amount: '17', enabled: true, ignored: '240' }, extras: ['23', '241'] },
    },
    inspect: ['17', true, '23'],
    rejectedInputs: 7,
    compactSourceSha256: sha(readFileSync(source)),
    compactContractInfoSha256: sha(contractInfoBytes),
    compactDeclarationSha256: sha(readFileSync(join(generated, 'contract/index.d.ts'))),
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
