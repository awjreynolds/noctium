import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { builtCompiler, bundle, cargo, commit, env, prepare, profile, read } from './bundle.mjs';
import { serviceRelease } from './service-release.mjs';
import { addNodeReasons } from './node-reasons.mjs';
import { checkout, endpoints, nodeLog, params, rpc } from './stack.mjs';

const test = 'localnet::tests::coin_claims::raw_claims::a_node_settles_raw_claims_only_with_their_coins';
const record = 'docs/development/raw-claims-localnet-receipt.json';
const { version, ledger } = serviceRelease('node');
const contracts = {
  RawClaimCoins: { source: 'tests/RawClaimCoins.lean', entries: ['mintOut'] },
  RawShieldedClaims: { source: 'tests/RawShieldedClaims.lean',
    entries: ['claimNullifier', 'claimNullifierTwice', 'claimReceive', 'claimReceiveTwice', 'claimSpend', 'claimSpendTwice',
      'claimEachKind', 'guardedClaimReceive', 'helperClaimReceive', 'guardedHelperClaimSpendNullifier'] },
};
const required = { calls: 8, refusals: 19 };
const rows = {
  'C-ADT-KERNEL-CLAIMZSWAPCOINRECEIVE': 'claimReceive',
  'C-ADT-KERNEL-CLAIMZSWAPCOINSPEND': 'claimSpend',
  'C-ADT-KERNEL-CLAIMZSWAPNULLIFIER': 'claimNullifier',
};

const sha256 = (path) => createHash('sha256').update(readFileSync(path)).digest('hex');

function build(work) {
  const built = { manifests: {}, circuits: {} };
  mkdirSync(`${work}/bundles`);
  for (const [contract, { source, entries }] of Object.entries(contracts)) {
    const folder = `${work}/${contract}`;
    mkdirSync(folder);
    prepare(folder, source);
    commit();
    const compilerDigest = builtCompiler(source);
    for (const entry of entries) {
      const name = `${contract}.${entry}`;
      built.manifests[entry] = bundle(folder, source, name, compilerDigest, `${work}/bundles/${entry}`);
      built.circuits[name] = sha256(`${folder}/compiled/${name}.zkir`);
    }
  }
  writeFileSync(`${work}/built.json`, JSON.stringify(built));
}

function runTest(work, manifests) {
  const output = read('cargo', cargo('test', '--lib', test, '--', '--ignored', '--exact', '--nocapture'), { env: { ...env,
    NOCTIUM_RAW_CLAIMS_BUNDLES: `${work}/bundles`, NOCTIUM_RAW_CLAIMS_MANIFESTS: JSON.stringify(manifests),
    NOCTIUM_RAW_CLAIMS_PARAMETER_CACHE: params, NOCTIUM_RAW_CLAIMS_NODE: endpoints.node } });
  process.stdout.write(output);
  const reports = output.split('\n').filter((line) => line.startsWith('{'));
  if (reports.length !== 1) throw new Error(`The test printed ${reports.length} reports, not one`);
  return JSON.parse(reports[0]);
}

function checkCoverage(report) {
  for (const [kind, count] of Object.entries(required)) {
    if (report[kind].length !== count) throw new Error(`The report has ${report[kind].length} ${kind}, not ${count}`);
    const claimed = new Set(report[kind].flatMap(({ claims = [] }) => claims.map(({ operation }) => operation)));
    const open = Object.values(rows).filter((entry) => !claimed.has(entry));
    if (open.length) throw new Error(`No claim of ${open} among the ${kind}`);
  }
}

async function submit(work) {
  const { manifests, circuits } = JSON.parse(readFileSync(`${work}/built.json`, 'utf8'));
  const bundles = Object.keys(manifests).map((entry) => `${work}/bundles/${entry}`);
  const compilerDigest = read('python3', ['-B', 'scripts/compiler_identity.py', 'bundled', ...bundles]).trim();
  const report = runTest(work, manifests);
  await addNodeReasons(report, nodeLog);
  checkCoverage(report);
  const target = JSON.parse(readFileSync(`${checkout}/${profile}`, 'utf8'));
  const sources = Object.values(contracts).map(({ source }) => ({ path: source, sha256: sha256(`${checkout}/${source}`) }));
  const destination = process.env.NOCTIUM_RAW_CLAIMS_OUTPUT ?? `${checkout}/${record}`;
  writeFileSync(destination, `${JSON.stringify({
    schemaVersion: 1, target: target.name, revision: commit(), compilerDigest,
    genesis: await rpc('chain_getBlockHash', [0]),
    node: { version, ledger, reported: await rpc('system_version') }, runtime: { ledger: target.ledger },
    sources, circuits, rows, ...report,
  }, null, 2)}\n`);
  console.log(`Wrote ${destination}`);
}

const [mode, directory] = process.argv.slice(2);
if (mode === 'submit' && directory) {
  await submit(directory);
} else {
  if (mode) throw new Error('Usage: node scripts/localnet10/raw-claims.mjs [submit DIRECTORY]');
  mkdirSync(`${checkout}/build/experiments/l10`, { recursive: true });
  const work = mkdtempSync(`${checkout}/build/experiments/l10/raw-claims-`);
  try {
    commit();
    build(work);
    process.exitCode = spawnSync(process.execPath, [`${checkout}/scripts/localnet10/stack.mjs`, 'run', process.execPath,
      fileURLToPath(import.meta.url), 'submit', work], { stdio: 'inherit' }).status ?? 1;
  } finally { rmSync(work, { recursive: true }); }
}
