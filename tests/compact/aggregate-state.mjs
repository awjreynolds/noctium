import { createHash } from "node:crypto";
import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdtempSync, mkdirSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeArgument] = process.argv.slice(2);
assert.ok(compactc && runtimeArgument,
  'usage: node tests/compact/aggregate-state.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const runtimeDirectory = resolve(runtimeArgument);

const version = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(version, /^0\.38\.0 \(d542da7d7/, `expected pinned Compact 0.38.0 compiler, got ${version}`);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0', 'expected pinned Compact runtime 0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(projectRoot, 'tests/compact/AggregateState.compact');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'aggregate-state-'));

try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtimeUrl = pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href;
  const contractUrl = pathToFileURL(join(generated, 'contract/index.js')).href;
  const { ContractState, createCircuitContext, createConstructorContext, dummyContractAddress } = await import(runtimeUrl);
  const { Contract } = await import(contractUrl);
  const contract = new Contract({});
  const walletKey = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(createConstructorContext(null, walletKey));
  const context = createCircuitContext({
    circuitId: 'store',
    contractAddress: dummyContractAddress(),
    coinPublicKeyOrZswapState: walletKey,
    contractState: currentContractState.data,
    privateState: null,
  });
  const call = await contract.circuits.store(context, 7n, 19n);
  assert.deepEqual(call.result, [7n, 19n, true, 7n, false, 19n, true, 19n, 19n, true]);
  await assert.rejects(() => contract.circuits.store(context, 256n, 19n), /Uint|uint|0\.\.255/);
  const envelope = new ContractState();
  envelope.data = call.context.queryContexts[dummyContractAddress()].state;
  const digest = createHash('sha256').update(envelope.serialize()).digest('hex');
  assert.equal(digest, '730077639d746f3ca23194e0a5141c502beb3a0d543bfda6e6fa405bb63ce790');
  console.log(JSON.stringify({ compactStateSha256: digest }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
