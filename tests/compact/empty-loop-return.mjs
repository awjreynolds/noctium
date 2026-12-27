import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath, outputPath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/empty-loop-return.mjs <compactc-0.38.0> <compact-runtime-0.23.0> [oracle.json]');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const packageInfo = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(packageInfo.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(packageInfo.version, '0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'empty-loop-return-'));
try {
  const invalidOutput = join(scratch, 'invalid');
  const invalid = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk',
    join(projectRoot, 'tests/compact/EmptyLoopReturnInvalid.compact'), invalidOutput],
  { encoding: 'utf8' });
  assert.notEqual(invalid.status, 0);
  const diagnostic = `${invalid.stderr}\n${invalid.stdout}`;
  assert.match(diagnostic, /EmptyLoopReturnInvalid\.compact line 6 char 7:[\s\S]*return is not supported within for loops/);
  assert.equal(existsSync(invalidOutput), false, 'invalid source must not generate artifacts');

  const validOutput = join(scratch, 'valid');
  const valid = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk',
    join(projectRoot, 'tests/compact/EmptyLoopReturn.compact'), validOutput],
  { encoding: 'utf8' });
  assert.equal(valid.status, 0, valid.stderr || valid.stdout);
  const runtimeLink = join(validOutput, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(validOutput, 'contract/index.js')).href);
  const wallet = '00'.repeat(32);
  const contract = new Contract({});
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet));
  const context = runtime.createCircuitContext({
    circuitId: 'emptyLoopReturn',
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: null,
  });
  const result = await contract.circuits.emptyLoopReturn(context, 7n);
  assert.equal(result.result, 7n);
  const oracle = {
    fixture: 'EmptyLoopReturn', compiler, runtime: packageInfo.version,
    input: '7', result: '7', invalidDiagnostic: 'return is not supported within for loops',
  };
  if (outputPath) writeFileSync(resolve(outputPath), `${JSON.stringify(oracle, null, 2)}\n`);
  console.log(JSON.stringify(oracle));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
