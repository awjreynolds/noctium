import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { builtCompiler, bundle, cargo, commit, env, prepare, profile, read } from './bundle.mjs';
import { serviceRelease } from './service-release.mjs';
import { addNodeReasons } from './node-reasons.mjs';
import { checkout, endpoints, nodeLog, params, rpc } from './stack.mjs';
import { checkCoinEvidence, coinEvidence } from './coin-receipt.mjs';

const source = 'tests/CoinClaims.lean';
const test = 'localnet::tests::coin_claims::a_node_settles_the_coins_of_each_part_once';
const record = 'docs/development/coin-claims-localnet-receipt-v2.json';
const { version, ledger } = serviceRelease('node');
const contracts = {
  CoinClaims: ['credit', 'store', 'storeTwice', 'payBoth', 'mergeBoth', 'mergeReceived', 'payAndReceive',
    'splitAndReceive', 'mintTwice', 'twoParts', 'readBack', 'through', 'mintOut'],
  CoinPlaces: ['keep', 'resetPot', 'spendPot', 'spendKept', 'spendPlaced'],
  CoinConditions: ['save', 'paySaved', 'payReceived'],
  CoinRelay: ['passOn', 'receiveEach'],
  CoinInbox: ['take'],
};
const required = { calls: 31, refusals: 17 };
const rows = {
  'C-ADT-KERNEL-CLAIMZSWAPCOINRECEIVE': ['credit', 'store'],
  'C-ADT-KERNEL-CLAIMZSWAPCOINSPEND': ['payAndReceive', 'passOn'],
  'C-ADT-KERNEL-CLAIMZSWAPNULLIFIER': ['payAndReceive', 'mergeBoth'],
  'C-ADT-KERNEL-MINTSHIELDED': ['credit'],
  'C-ADT-CELL-RESETTODEFAULT': ['resetPot'],
  'C-ADT-CELL-WRITECOIN': ['keep'],
  'C-ADT-SET-INSERTCOIN': ['keep'],
  'C-ADT-MAP-INSERTCOIN': ['store', 'keep'],
  'C-ADT-LIST-PUSHFRONTCOIN': ['keep'],
  'C-ADT-LIST-HEAD': ['spendKept'],
  'C-ADT-LIST-POPFRONT': ['spendKept'],
  'C-STDLIB-QUALIFIEDSHIELDEDCOININFO': ['payAndReceive', 'spendKept', 'spendPlaced'],
  'C-STDLIB-SHIELDEDSENDRESULT': ['payAndReceive', 'spendKept'],
  'C-STDLIB-MINTSHIELDEDTOKEN': ['mintOut'],
  'C-STDLIB-RECEIVESHIELDED': ['credit', 'store', 'take'],
  'C-STDLIB-SENDSHIELDED': ['payAndReceive', 'spendKept', 'spendPlaced'],
  'C-STDLIB-SENDIMMEDIATESHIELDED': ['through', 'passOn'],
  'C-STDLIB-MERGECOIN': ['mergeBoth'],
  'C-STDLIB-MERGECOINIMMEDIATE': ['mergeReceived'],
  'C-STDLIB-CREATEZSWAPINPUT': ['payAndReceive', 'through'],
};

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
}

const sha256 = (path) => createHash('sha256').update(readFileSync(path)).digest('hex');

function runTest(work) {
  const output = read('cargo', cargo('test', '--lib', test, '--', '--ignored', '--exact', '--nocapture'), { env: { ...env,
    NOCTIUM_COIN_CLAIMS_BUNDLES: `${work}/bundles`, NOCTIUM_COIN_CLAIMS_MANIFESTS: readFileSync(`${work}/manifests.json`, 'utf8'),
    NOCTIUM_COIN_CLAIMS_PARAMETER_CACHE: params, NOCTIUM_COIN_CLAIMS_NODE: endpoints.node } });
  process.stdout.write(output);
  const reports = output.split('\n').filter((line) => line.startsWith('{'));
  if (reports.length !== 1) throw new Error(`The test printed ${reports.length} reports, not one`);
  return JSON.parse(reports[0]);
}

async function submit(work) {
  const bundles = Object.values(contracts).flat().map((entry) => `${work}/bundles/${entry}`);
  const compilerDigest = read('python3', ['-B', 'scripts/compiler_identity.py', 'bundled', ...bundles]).trim();
  const report = runTest(work);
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
  writeFileSync(`${checkout}/${record}`, `${JSON.stringify(receipt, null, 2)}\n`);
  console.log(`Wrote ${record}`);
}

const [mode, directory] = process.argv.slice(2);
if (mode === 'submit' && directory) {
  await submit(directory);
} else {
  if (mode) throw new Error('Usage: node scripts/localnet10/coins.mjs [submit DIRECTORY]');
  mkdirSync(`${checkout}/build/experiments/l10`, { recursive: true });
  const work = mkdtempSync(`${checkout}/build/experiments/l10/coins-`);
  try {
    commit();
    prepare(work, source);
    assemble(work);
    process.exitCode = spawnSync(process.execPath, [`${checkout}/scripts/localnet10/stack.mjs`, 'run', process.execPath,
      fileURLToPath(import.meta.url), 'submit', work], { stdio: 'inherit' }).status ?? 1;
  } finally { rmSync(work, { recursive: true }); }
}
