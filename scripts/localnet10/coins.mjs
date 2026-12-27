import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { builtCompiler, bundle, cargo, commit, env, prepare, profile, read } from './bundle.mjs';
import { serviceRelease } from './service-release.mjs';
import { addNodeReasons } from './node-reasons.mjs';
import { checkout, endpoints, nodeLog, params, rpc } from './stack.mjs';
import { checkCoinEvidence, coinEvidence } from './coin-receipt.mjs';

const coinRun = JSON.parse(readFileSync(new URL('./coin-run.json', import.meta.url), 'utf8'));
const source = coinRun.source;
const test = 'localnet::tests::coin_claims::a_node_settles_the_coins_of_each_part_once';
if (test !== coinRun.test) throw new Error('The coin run config names another runtime test');
const record = 'docs/development/coin-claims-localnet-receipt-v2.json';
const { version, ledger } = serviceRelease('node');
const contracts = coinRun.contracts;
const required = { calls: coinRun.calls, refusals: coinRun.refusals };
const rows = coinRun.rows;

function assemble(work) {
  commit();
  const compilerDigest = builtCompiler(source);
  const manifests = {};
  mkdirSync(`${work}/bundles`);
  for (const [contract, entries] of Object.entries(contracts)) {
    for (const entry of entries) {
      manifests[entry] = bundle(work, source, `${contract}.${entry}`, compilerDigest, `${work}/bundles/${entry}`);
    }
  }
  writeFileSync(`${work}/manifests.json`, JSON.stringify(manifests));
  return compilerDigest;
}

const sha256 = (path) => createHash('sha256').update(readFileSync(path)).digest('hex');

function runTest(work, executable) {
  const output = spawnSync(executable, [test, '--ignored', '--exact', '--nocapture'], { encoding: 'utf8',
    maxBuffer: 32 * 1024 * 1024, cwd: checkout, env: { ...env,
    NOCTIUM_COIN_CLAIMS_BUNDLES: `${work}/bundles`, NOCTIUM_COIN_CLAIMS_MANIFESTS: readFileSync(`${work}/manifests.json`, 'utf8'),
    NOCTIUM_COIN_CLAIMS_PARAMETER_CACHE: params, NOCTIUM_COIN_CLAIMS_NODE: endpoints.node } });
  if (output.error) throw output.error;
  process.stdout.write(output.stdout);
  process.stderr.write(output.stderr);
  if (output.status !== 0) throw new Error(`The coin test binary exited with ${output.status}`);
  const reports = output.stdout.split('\n').filter((line) => line.startsWith('{'));
  if (reports.length !== 1) throw new Error(`The test printed ${reports.length} reports, not one`);
  return JSON.parse(reports[0]);
}

function readiness(mode, receiptPath, work, executable, compilerDigest) {
  const output = read('python3', ['-B', 'scripts/localnet10/coin_readiness.py', mode,
    '--record', receiptPath, '--work', work, '--compiled', `${work}/compiled`, '--runtime-binary', executable,
    '--parameters', params, '--compiler', compilerDigest]);
  return JSON.parse(output);
}

async function submit(work, executable) {
  const bundles = Object.values(contracts).flat().map((entry) => `${work}/bundles/${entry}`);
  const compilerDigest = read('python3', ['-B', 'scripts/compiler_identity.py', 'bundled', ...bundles]).trim();
  const report = runTest(work, executable);
  await addNodeReasons(report, nodeLog);
  for (const [kind, count] of Object.entries(required)) {
    if (report[kind].length !== count) throw new Error(`The report has ${report[kind].length} ${kind}, not ${count}`);
  }
  const applied = new Set(report.calls.filter(({ result }) => result === 'applied').map(({ operation }) => operation));
  const open = Object.values(rows).flat().filter((entry) => !applied.has(entry));
  if (open.length) throw new Error(`No finalized call of ${open}`);
  const manifests = JSON.parse(readFileSync(`${work}/manifests.json`));
  const artifacts = Object.entries(contracts).flatMap(([contract, entries]) => entries.map(entry => {
    const name = `${contract}.${entry}`;
    const path = `${work}/bundles/${entry}/manifest.json`;
    if (sha256(path) !== manifests[entry]) throw new Error(`Changed manifest for ${name}`);
    const manifest = JSON.parse(readFileSync(path));
    function artifact(role, suffix) {
      const file = name + suffix;
      const matches = manifest.entries.filter(item => item.role === role);
      if (matches.length !== 1 || matches[0].name !== file ||
          matches[0].sha256 !== sha256(`${work}/compiled/${file}`)) throw new Error(`Wrong ${role} for ${name}`);
      return matches[0].sha256;
    }
    return { name, circuit: artifact('circuit', '.zkir'), plan: artifact('plan', '.impact.json') };
  }));
  const target = JSON.parse(readFileSync(`${checkout}/${profile}`, 'utf8'));
  const receipt = {
    schemaVersion: 2, target: target.name, revision: commit(), compilerDigest,
    genesis: await rpc('chain_getBlockHash', [0]),
    node: { version, ledger, reported: await rpc('system_version') }, runtime: { ledger: target.ledger },
    source: { path: source, sha256: sha256(`${checkout}/${source}`) }, rows, ...report,
    ...coinEvidence(report.calls, artifacts),
  };
  checkCoinEvidence(receipt, report.calls, artifacts);
  const staged = `${work}/coin-receipt.json`;
  writeFileSync(staged, `${JSON.stringify(receipt, null, 2)}\n`);
  const result = readiness('seal', staged, work, executable, compilerDigest);
  if (result.status !== 'sealed') throw new Error(`The new coin run did not seal: ${JSON.stringify(result)}`);
  writeFileSync(`${checkout}/${record}`, readFileSync(staged));
  console.log(`Wrote ${record}`);
}

const [mode, directory, executable] = process.argv.slice(2);
if (mode === 'submit' && directory && executable) {
  await submit(directory, executable);
} else {
  if (mode && mode !== 'fresh') throw new Error('Usage: node scripts/localnet10/coins.mjs [submit DIRECTORY RUNTIME_TEST_BINARY]');
  mkdirSync(`${checkout}/build/experiments/l10`, { recursive: true });
  const work = mkdtempSync(`${checkout}/build/experiments/l10/coins-`);
  try {
    commit();
    const executable = prepare(work, source);
    const compilerDigest = assemble(work);
    const prior = mode === 'fresh' ? { reason: 'fresh run required' } : readiness('inspect', `${checkout}/${record}`, work, executable, compilerDigest);
    if (prior.status === 'reused') {
      console.log(prior.message);
    } else {
      console.log(`coin run stale: ${prior.reason}; running a fresh local test`);
      const launched = spawnSync(process.execPath, [`${checkout}/scripts/localnet10/stack.mjs`, 'run', process.execPath,
        fileURLToPath(import.meta.url), 'submit', work, executable], { stdio: 'inherit' });
      if (launched.error) throw launched.error;
      process.exitCode = launched.status ?? 1;
    }
  } finally { rmSync(work, { recursive: true }); }
}
