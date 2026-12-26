import assert from 'node:assert/strict';
import {execFileSync, spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/field-wrapped-narrow.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], {encoding: 'utf8'}).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/FieldWrappedNarrow.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, {recursive: true});
const scratch = mkdtempSync(join(experiments, '2018-field-wrapped-narrow-'));
const modulus = 52435875175126190479447740508185965837690552500527637822603658699938581184513n;

try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], {encoding: 'utf8'});
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), {recursive: true});
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const {Contract} = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const {currentContractState} = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const context = () => runtime.createCircuitContext({
    circuitId: 'narrow', contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: currentContractState.data,
    privateState: null,
  });

  const accepted = [];
  for (const [left, right, output] of [[modulus - 1n, 1n, 0n], [modulus - 1n, 11n, 10n]]) {
    const result = (await contract.circuits.narrow(context(), left, right)).result;
    assert.equal(result, output);
    assert.ok(typeof result === 'bigint' && result >= 0n && result <= 10n);
    accepted.push({left: left.toString(), right: right.toString(), result: result.toString()});
  }
  const rejected = [];
  for (const [left, right] of [[modulus - 1n, 12n], [8n, 3n]]) {
    let failure;
    try {
      await contract.circuits.narrow(context(), left, right);
    } catch (error) {
      failure = error;
    }
    assert.ok(failure, `(${left}, ${right}) unexpectedly narrowed`);
    assert.equal(failure.constructor.name, 'CompactError');
    assert.match(failure.message, /11 is greater than 10/);
    rejected.push({left: left.toString(), right: right.toString(), category: failure.constructor.name,
      message: failure.message});
  }
  console.log(JSON.stringify({
    compiler, runtime: runtimePackage.version,
    sourceSha256: createHash('sha256').update(readFileSync(source)).digest('hex'),
    modulus: modulus.toString(), outputType: 'Uint<0..11>', accepted, rejected,
  }, null, 2));
} finally {
  rmSync(scratch, {recursive: true, force: true});
}
