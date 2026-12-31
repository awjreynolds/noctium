import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeArgument] = process.argv.slice(2);
assert.ok(compactc && runtimeArgument,
  'usage: node tests/compact/opaque-text-storage.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');

const runtimeDirectory = resolve(runtimeArgument);
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/,
  `expected pinned Compact 0.38.0 compiler, got ${compilerVersion}`);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.version, '0.23.0', 'expected pinned Compact runtime 0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(projectRoot, 'tests/compact/OpaqueTextStorage.compact');
const rows = JSON.parse(readFileSync(join(projectRoot, 'tests/fixtures/opaque-texts.json'), 'utf8'));
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'opaque-text-storage-'));
const wallet = '00'.repeat(32);

function hex(value) {
  assert.equal(value.value.length, 1);
  return Buffer.from(value.value[0]).toString('hex');
}

try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], {
    cwd: projectRoot,
    encoding: 'utf8',
  });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet),
  );
  const contextFor = (circuitId, contractState) => runtime.createCircuitContext({
    circuitId,
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState,
    privateState: null,
  });

  async function observe(text) {
    const slot = new Uint8Array(32).fill(1);
    const stored = await contract.circuits.store(
      contextFor('store', currentContractState.data), slot, text,
    );
    const charged = stored.context.callContext.currentQueryContext.state;
    const [note, notes, amounts] = charged.state.asArray();
    const read = async (circuit, ...inputs) =>
      (await contract.circuits[circuit](contextFor(circuit, charged), ...inputs)).result;
    return {
      field: hex(note.asCell()),
      mapValue: hex(notes.asMap().get(notes.asMap().keys()[0]).asCell()),
      mapKey: hex(amounts.asMap().keys()[0]),
      readBack: [await read('readNote'), await read('readSlot', slot)],
      hash: (await read('hashNote')).toString(),
    };
  }

  const report = [];
  for (const { name, text, stored, hash } of rows) {
    if (stored === null) {
      await assert.rejects(observe(text), /not in normal form \(has trailing zero bytes\)/, name);
      report.push({ name, refused: true });
      continue;
    }
    const seen = await observe(text);
    assert.deepEqual(seen, {
      field: stored, mapValue: stored, mapKey: stored, readBack: [text, text], hash,
    }, name);
    report.push({ name, stored: stored.slice(0, 64), hash });
  }

  const half = await observe('\ud800');
  const replacement = rows.find(({ name }) => name === 'replacement character');
  assert.equal(half.field, replacement.stored);
  assert.deepEqual(half.readBack, [replacement.text, replacement.text]);

  console.log(JSON.stringify({ fixture: 'OpaqueTextStorage', compact: compilerVersion, rows: report }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
