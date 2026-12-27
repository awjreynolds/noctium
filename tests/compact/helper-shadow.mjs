import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/helper-shadow.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.equal(compiler, '0.38.0 (d542da7d7 2026-12-18)');
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const sources = ['HelperShadow', 'HelperShadowInvalid'];
const source = name => join(root, `tests/compact/${name}.compact`);
const sourceSha256 = name => createHash('sha256').update(readFileSync(source(name))).digest('hex');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'helper-shadow-'));
try {
  const compile = name => {
    const output = join(scratch, name);
    const result = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source(name), output], { encoding: 'utf8' });
    assert.ifError(result.error);
    return { output, status: result.status, diagnostic: (result.stderr || result.stdout).trim() };
  };
  const accepted = compile('HelperShadow');
  assert.equal(accepted.status, 0, accepted.diagnostic);
  const rejected = compile('HelperShadowInvalid');
  assert.equal(rejected.status, 255);
  assert.match(rejected.diagnostic,
    /HelperShadowInvalid\.compact line 10 char 10:\s+invalid context for reference to variable name measure$/);
  assert.equal(existsSync(rejected.output), false);

  const runtimeLink = join(accepted.output, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const { Contract } = await import(pathToFileURL(join(accepted.output, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const invoke = async circuitId => {
    const context = runtime.createCircuitContext({
      circuitId,
      contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: wallet,
      contractState: currentContractState.data,
      privateState: null,
    });
    return (await contract.circuits[circuitId](context)).result;
  };
  const outer = await invoke('outer');
  const distinct = await invoke('distinct');
  assert.equal(outer, 7n);
  assert.equal(distinct, 7n);

  console.log(JSON.stringify({
    compiler,
    runtime: runtime.versionString,
    sources: Object.fromEntries(sources.map(name => [name, sourceSha256(name)])),
    accepted: { outer: String(outer), distinct: String(distinct) },
    rejection: { exitCode: rejected.status, diagnostic: rejected.diagnostic,
      outputDirectoryAbsent: true },
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
