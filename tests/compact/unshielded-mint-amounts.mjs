import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory,
  'usage: node tests/compact/unshielded-mint-amounts.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const sourceRevision = 'd542da7d7b9ea109ecf73f44eca43e7bdeedcc56';
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
const version = /^0\.38\.0 \(([a-f0-9]{9,40}) \d{4}-\d{2}-\d{2}\)$/.exec(compilerVersion);
assert.ok(version && sourceRevision.startsWith(version[1]),
  `unexpected Compact compiler: ${compilerVersion}`);
const runtimeRoot = resolve(runtimeDirectory);
const runtimePackage = JSON.parse(readFileSync(join(runtimeRoot, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const here = dirname(fileURLToPath(import.meta.url));
const source = join(here, 'UnshieldedMintAmounts.compact');
const expected = JSON.parse(readFileSync(join(here, 'unshielded-mint-amounts.expected.json'), 'utf8'));
const experiments = resolve(here, '../../build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'unshielded-mint-amounts-'));

function entries(map) {
  return [...map].map(([key, amount]) => [key, amount.toString()]);
}

try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeRoot, runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeRoot, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { ownContractAddress, domain, isContract, recipient } = expected.context;
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet),
  );
  const invoke = async (amount, enabled) => contract.circuits.mint(runtime.createCircuitContext({
    circuitId: 'mint', contractAddress: ownContractAddress, coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data, privateState: null,
  }), Buffer.from(domain, 'hex'), amount, isContract, Buffer.from(recipient, 'hex'), enabled);

  const max = (1n << 64n) - 1n;
  const cases = [];
  for (const [label, amount, enabled] of [
    ['active-seven', 7n, true],
    ['active-zero', 0n, true],
    ['active-max', max, true],
    ['inactive-max', max, false],
  ]) {
    const { result, context } = await invoke(amount, enabled);
    const effects = context.callContext.currentQueryContext.effects;
    cases.push({
      label,
      inputs: { amount: amount.toString(), enabled },
      color: Buffer.from(result).toString('hex'),
      effects: {
        unshieldedMints: entries(effects.unshieldedMints),
        unshieldedInputs: entries(effects.unshieldedInputs),
        unshieldedOutputs: entries(effects.unshieldedOutputs),
        claimedUnshieldedSpends: entries(effects.claimedUnshieldedSpends),
      },
    });
  }

  const overflow = max + 1n;
  const admissionRejections = [];
  for (const enabled of [true, false]) {
    await assert.rejects(invoke(overflow, enabled), /type error: mint argument 2 .*expected value of type Uint<0\.\.18446744073709551616> but received 18446744073709551616n/);
    admissionRejections.push({ amount: overflow.toString(), enabled });
  }
  assert.deepEqual({ cases, admissionRejections }, {
    cases: expected.cases, admissionRejections: expected.admissionRejections,
  });
  console.log(JSON.stringify({
    ...expected,
    reference: { compiler: '0.38.0', sourceRevision, runtime: runtimePackage.version },
    cases,
    admissionRejections,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
