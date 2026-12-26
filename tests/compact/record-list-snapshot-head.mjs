import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compiler, runtimeArgument] = process.argv.slice(2);
assert.ok(compiler && runtimeArgument,
  'usage: node tests/compact/record-list-snapshot-head.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const version = execFileSync(compiler, ['--version'], { encoding: 'utf8' }).trim();
const runtimeDirectory = resolve(runtimeArgument);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(version, '0.38.0 (d542da7d7 2026-12-18)');
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');
const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');
const source = readFileSync(join(root, 'tests/compact/NativeCollectionPages.compact'), 'utf8');
const probe = '\nexport circuit recordHeadProbe(): Maybe<Ciphertext4> {\n  return recordList.head();\n}\n';

const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'record-list-snapshot-head-'));
try {
  const scratchSource = join(scratch, 'NativeCollectionPages.compact');
  writeFileSync(scratchSource, source + probe);
  const generated = join(scratch, 'compact');
  execFileSync(compiler, ['--feature-ledger-10', '--skip-zk', scratchSource, generated]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const owner = new Uint8Array(32).fill(7);
  const mapped = { c1x: 1n, c1y: 2n, c2x: 3n, c2y: 4n };
  const listed = [
    { c1x: 5n, c1y: 6n, c2x: 7n, c2y: 8n },
    { c1x: 9n, c1y: 10n, c2x: 11n, c2y: 12n },
    { c1x: 13n, c1y: 14n, c2x: 15n, c2y: 16n },
  ];
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const call = (state, circuitId, ...args) => contract.circuits[circuitId](runtime.createCircuitContext({
    circuitId, contractAddress: runtime.dummyContractAddress(), coinPublicKeyOrZswapState: wallet,
    contractState: state, privateState: null,
  }), ...args);
  const fields = ['c1x', 'c1y', 'c2x', 'c2y'];
  const observe = async state => {
    const { result, context } = await call(state, 'recordHeadProbe');
    const value = Object.fromEntries(fields.map(field => [field, result.value[field].toString()]));
    assert.deepEqual(context.callContext.currentQueryContext.state.state.encode(), state.state.encode());
    return { is_some: result.is_some, value };
  };

  let state = currentContractState.data;
  const empty = await observe(state);
  assert.deepEqual(empty, { is_some: false,
    value: { c1x: '0', c1y: '0', c2x: '0', c2y: '0' } });
  for (const record of [...listed].reverse()) {
    const applied = await call(state, 'seedRecords', owner, mapped, record);
    state = applied.context.callContext.currentQueryContext.state;
  }
  assert.deepEqual([...ledger(state).recordList], listed);
  const populated = await observe(state);
  assert.deepEqual(populated, { is_some: true,
    value: { c1x: '5', c1y: '6', c2x: '7', c2y: '8' } });
  console.log(JSON.stringify({
    compact: version, runtime: runtimePackage.version,
    scratchSourceSha256: sha256(readFileSync(scratchSource)),
    contractJsSha256: sha256(readFileSync(join(generated, 'contract/index.js'))),
    contractInfoSha256: sha256(readFileSync(join(generated, 'compiler/contract-info.json'))),
    empty, populated,
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
