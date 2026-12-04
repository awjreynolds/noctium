import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';

const [compactc, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory,
  'usage: node tests/compact/jubjub-scalar-typed-admission.mjs <compactc-0.36.1> <compact-runtime-0.21.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.36\.1 \(7fa3a117c/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.version, '0.21.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/GenericJubjubModule.compact');
const receipt = JSON.parse(readFileSync(join(root,
  'runtime/tests/fixtures/jubjub-scalar-typed-admission/receipt.json'), 'utf8'));
const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');
assert.equal(sha256(readFileSync(source)), receipt.sources.compact.sha256);
assert.equal(sha256(readFileSync(join(dirname(compactc), 'compactc.bin'))),
  receipt.tools.compactCompilerSha256);
assert.equal(sha256(readFileSync(join(runtimeDirectory, 'package.json'))),
  receipt.tools.compactRuntimePackageSha256);
assert.equal(compiler, receipt.tools.compactCompiler);
assert.equal(runtimePackage.version, receipt.tools.compactRuntime);
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '2165-jubjub-scalar-typed-admission-'));
try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnight-ntwrk/compact-runtime');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet),
  );
  const context = () => runtime.createCircuitContext({
    circuitId: 'scalar_identity',
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: null,
  });
  const order = 6554484396890773809930967563523245729705921265872317281365359162392183254199n;
  const cases = [];
  for (const raw of [37n, order, order + 7n]) {
    try {
      const { result } = await contract.circuits.scalar_identity(context(), raw);
      cases.push({ input: raw.toString(), stage: 'circuit return', value: result.toString() });
    } catch (error) {
      cases.push({ input: raw.toString(), stage: 'argument validation', error: String(error) });
    }
  }
  assert.deepEqual(cases, [
    { input: '37', stage: 'circuit return', value: '37' },
    ...[order, order + 7n].map(raw => ({
      input: raw.toString(),
      stage: 'argument validation',
      error: `CompactError: type error: scalar_identity argument 1 at GenericJubjubModule.compact line 5 char 3; expected value of type JubjubScalar but received ${raw}n`,
    })),
  ]);
  assert.deepEqual(cases, receipt.cases.map(({ input, compact }) => ({ input, ...compact })));
  console.log(JSON.stringify({
    source: 'tests/compact/GenericJubjubModule.compact',
    compiler, runtime: runtimePackage.version, order: order.toString(), cases,
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
