import assert from 'node:assert/strict';
import {execFileSync, spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/readable-conditional-field.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], {encoding: 'utf8'}).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/ReadableConditionalField.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, {recursive: true});
const scratch = mkdtempSync(join(experiments, '1924-readable-conditional-field-'));
try {
  const generated = join(scratch, 'compact');
  const compiled = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], {encoding: 'utf8'});
  assert.equal(compiled.status, 0, compiled.stderr || compiled.stdout);
  const rejection = [];
  for (const [name, expression] of [
    ['field-first', 'choice ? large : small'],
    ['uint-first', 'choice ? small : large'],
  ]) {
    const invalid = join(scratch, `${name}.compact`);
    const rejectedOutput = join(scratch, `${name}-output`);
    writeFileSync(invalid, `pragma language_version >= 0.30.0;\nimport CompactStandardLibrary;\nexport circuit invalid(choice: Boolean, small: Uint<8>, large: Field): Field { return ${expression}; }\n`);
    const result = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', invalid, rejectedOutput], {encoding: 'utf8'});
    assert.notEqual(result.status, 0, `${name} unexpectedly compiled`);
    assert.match(result.stderr || result.stdout, /mismatch between type/i);
    assert.equal(existsSync(rejectedOutput), false, `${name} emitted artifacts`);
    rejection.push({name, rejected: true});
  }

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), {recursive: true});
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const {Contract} = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const {currentContractState} = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const context = (circuitId) => runtime.createCircuitContext({
    circuitId, contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: currentContractState.data,
    privateState: null,
  });
  const results = [];
  for (const [name, choice, expected] of [
    ['fieldFirst', true, 400n], ['fieldFirst', false, 255n],
    ['uintFirst', true, 255n], ['uintFirst', false, 400n],
  ]) {
    const result = (await contract.circuits[name](context(name), choice, 255n, 400n)).result;
    assert.equal(result, expected);
    results.push({name, choice, result: String(result)});
  }
  assert.equal((await contract.circuits.uintWidening(context('uintWidening'), true, 255n, 400n)).result, 255n);
  assert.equal((await contract.circuits.uintWidening(context('uintWidening'), false, 255n, 400n)).result, 400n);
  console.log(JSON.stringify({compiler, runtime: runtimePackage.version,
    sourceSha256: createHash('sha256').update(readFileSync(source)).digest('hex'),
    results, rejection, uintWidening: ['255', '400']}, null, 2));
} finally {
  rmSync(scratch, {recursive: true, force: true});
}
