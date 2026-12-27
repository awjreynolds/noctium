import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { builtCompiler, bundle, cargo, commit, env, prepare, run } from './bundle.mjs';
import { checkout, params } from './stack.mjs';

const contracts = {
  counter: { source: 'examples/midnight/Counter.lean', entry: 'Counter.increment' },
  claim: { source: 'examples/PrivateClaim.lean', entry: 'PrivateClaim.claim' },
};
const usage = 'Usage: node scripts/localnet10/runtime.mjs [prepare DIRECTORY | submit DIRECTORY] [counter | claim]';
const test = 'localnet::tests::real_rust_only_funded_deploy_and_call';

const sha256 = (path) => createHash('sha256').update(readFileSync(path)).digest('hex');

function writeInputs(contract, output) {
  if (contract === contracts.claim) run(process.execPath, ['scripts/zkir/claim-config.mjs', output]);
  else writeFileSync(output, JSON.stringify({ inputs: {}, state: { round: '0' } }));
}

function deployAndCall(work, contract) {
  const { source, entry } = contract;
  const revision = commit();
  const compilerDigest = builtCompiler(source);
  const manifestSha256 = bundle(work, source, entry, compilerDigest, `${work}/bundle`);
  writeInputs(contract, `${work}/private.json`);
  run('cargo', cargo('test', '--lib', test, '--', '--ignored', '--exact', '--nocapture'), { env: { ...env,
    NOCTIUM_TEST_BUNDLE: `${work}/bundle`, NOCTIUM_TEST_MANIFEST_SHA256: manifestSha256,
    NOCTIUM_TEST_PRIVATE_CONFIG: `${work}/private.json`, NOCTIUM_TEST_PARAMETER_CACHE: params,
    NOCTIUM_TEST_EVIDENCE: `${work}/evidence.json` } });
  const { entries } = JSON.parse(readFileSync(`${work}/bundle/manifest.json`, 'utf8'));
  const circuitSha256 = sha256(`${work}/compiled/${entry}.zkir`);
  if (entries.find(({ role }) => role === 'circuit').sha256 !== circuitSha256) {
    throw new Error('The circuit in the bundle is not the output of the compiler');
  }
  console.log(JSON.stringify({ ...JSON.parse(readFileSync(`${work}/evidence.json`, 'utf8')), source,
    sourceSha256: sha256(`${checkout}/${source}`), circuitSha256, commit: revision, compilerDigest }, null, 2));
}

const words = process.argv.slice(2);
const name = words.at(-1) in contracts ? words.pop() : 'counter';
const contract = contracts[name];
const [mode, directory] = words;
if (mode === 'prepare' && directory) {
  prepare(directory, contract.source);
} else if (mode === 'submit' && directory) {
  deployAndCall(directory, contract);
} else {
  if (mode) throw new Error(usage);
  mkdirSync(`${checkout}/build/experiments/l10`, { recursive: true });
  const work = mkdtempSync(`${checkout}/build/experiments/l10/runtime-`);
  try {
    commit();
    prepare(work, contract.source);
    process.exitCode = spawnSync(process.execPath, [`${checkout}/scripts/localnet10/stack.mjs`, 'run', process.execPath,
      fileURLToPath(import.meta.url), 'submit', work, name], { stdio: 'inherit' }).status ?? 1;
  } finally { rmSync(work, { recursive: true }); }
}
