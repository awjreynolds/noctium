import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath, nativePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath && nativePath,
  'usage: node tests/compact/immediate-caller-forest.mjs <compactc-0.36.1> <compact-runtime-0.21.0> <fresh-native-dir>');
const version = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(version, /^0\.36\.1 \(7fa3a117c/);
const runtimeDirectory = resolve(runtimePath);
assert.equal(JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8')).version,
  '0.21.0');
const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const nativeDirectory = resolve(nativePath);
const sha256 = (path) => createHash('sha256').update(readFileSync(path)).digest('hex');
const experiment = join(root, 'build/experiments/1792-compact-caller-forest');
mkdirSync(experiment, { recursive: true });
const scratch = mkdtempSync(join(experiment, 'oracle-'));
try {
  const generated = join(scratch, 'compact');
  const source = join(root, 'tests/compact/ImmediateCallerForest.compact');
  execFileSync(compactc, ['--skip-zk', source, generated], { encoding: 'utf8' });
  const runtimeLink = join(generated, 'node_modules/@midnight-ntwrk/compact-runtime');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet));
  const address = (byte) => new Uint8Array(32).fill(byte);
  const zero = address(0);
  const cases = [];
  async function inspect(name, selfByte, callerByte, enabled, expected) {
    const self = address(selfByte);
    const caller = callerByte === null ? null : address(callerByte);
    const context = runtime.createCircuitContext({
      circuitId: 'inspect', contractAddress: Buffer.from(self).toString('hex'),
      coinPublicKeyOrZswapState: wallet, contractState: currentContractState.data,
      privateState: null,
    });
    if (caller !== null) {
      context.callContext.currentQueryContext.block = {
        ...context.callContext.currentQueryContext.block,
        caller: { tag: 'contract', address: Buffer.from(caller).toString('hex') },
      };
    }
    const { result } = await contract.circuits.inspect(context, enabled);
    assert.deepEqual(result, expected, name);
    cases.push({ name, self: Buffer.from(self).toString('hex'),
      caller: caller === null ? null : Buffer.from(caller).toString('hex'),
      enabled, result: { present: result[0], isContract: result[1],
        contract: Buffer.from(result[2]).toString('hex') } });
  }
  await inspect('B sees A', 22, 11, true, [true, true, address(11)]);
  await inspect('C sees B', 33, 22, true, [true, true, address(22)]);
  await inspect('B guard inactive', 22, 11, false, [false, false, zero]);
  await inspect('C guard inactive', 33, 22, false, [false, false, zero]);
  await inspect('top-level no caller', 11, null, true, [false, false, zero]);

  const names = ['ForestRoot.start', 'ForestMiddle.forward', 'ForestLeaf.inspect'];
  const artifacts = names.map((name) => {
    const plan = join(nativeDirectory, `${name}.impact.json`);
    const zkir = join(nativeDirectory, `${name}.zkir`);
    assert.ok(existsSync(plan) && existsSync(zkir), name);
    return { entrypoint: name, impactSha256: sha256(plan), zkirSha256: sha256(zkir) };
  });
  const evidence = {
    compactVersion: version, runtimeVersion: '0.21.0',
    compactCommand: '"$COMPACTC_0361" --skip-zk tests/compact/ImmediateCallerForest.compact <generated-output>',
    nativeCommand: 'lake exe noctium compile tests/ImmediateCallerForest.lean --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger --output build/experiments/1792-immediate-caller-forest/native',
    compactSourceSha256: sha256(source),
    noctiumSourceSha256: sha256(join(root, 'tests/ImmediateCallerForest.lean')),
    cases, treeOrder: ['ForestRoot.start', 'ForestMiddle.forward', 'ForestLeaf.inspect'],
    contexts: { root: null, middle: 'A', leaf: 'B', addresses: { A: '0b'.repeat(32), B: '16'.repeat(32), C: '21'.repeat(32) } },
    communicationRandomness: { root: '73', AB: '101', BC: '202' },
    nativeExpected: {
      middle: { result: { observed: '0b'.repeat(32), observedContract: true },
        seenBefore: '21'.repeat(32), seenAfter: '0b'.repeat(32) },
      leaf: { result: { observed: '16'.repeat(32), observedContract: true },
        seenBefore: '0b'.repeat(32), seenAfter: '16'.repeat(32) },
      swappedCommitmentsError: 'contract claim has no matching later call in this intent',
      grandparentError: 'supplied caller context does not match the contract call forest',
    },
    nativeArtifacts: artifacts,
    nativeChecks: ['accepted A -> B -> C', 'different AB and BC commitments',
      'wrong B return rejected', 'wrong C return rejected',
      'swapped child commitments rejected', 'grandparent A as C caller rejected'],
  };
  const retainedEvidence = JSON.parse(readFileSync(
    join(root, 'tests/immediate-caller-forest-evidence.json'), 'utf8'));
  assert.deepEqual(evidence, retainedEvidence, 'immediate caller forest evidence mismatch');
  console.log('Pinned Compact caller contexts and native artifact hashes matched the retained evidence');
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
