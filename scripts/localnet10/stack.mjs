import { execFile, spawn } from 'node:child_process';
import { promisify } from 'node:util';
import { mkdir } from 'node:fs/promises';
import { createServer } from 'node:net';
import { resolve } from 'node:path';
import { setTimeout as sleep } from 'node:timers/promises';
import { fileURLToPath } from 'node:url';
import { serviceImage } from './service-release.mjs';

const exec = promisify(execFile);
const name = 'noctium-l10';
const label = 'org.noctium.localnet10';
const turnPort = 29945;
export const checkout = resolve(fileURLToPath(import.meta.url), '../../..');
export const params = resolve(process.env.NOCTIUM_L10_PROOF_CACHE ?? `${checkout}/build/experiments/l10/params`);
const images = {
  node: serviceImage('node'),
  indexer: serviceImage('indexer'),
  proof: 'midnightntwrk/proof-server@sha256:3b460952b1faece4568719e28227c7a7f282a84d848b1997c3023973a7f98cd8',
  relay: 'node@sha256:e67514e5d0f6c46656005e1b693b2ec9d52e80b641307de684d4a015ba7a4eaf',
};
const sizesTheProofServerSkips = [9, 16];
const specVersion = 3000000;
const genesis = '0x1a98988ebd844e322d50552ea465acf51868267e53b0fc6b3a77b16be2ff50cf';
export const endpoints = {
  node: 'http://127.0.0.1:29944',
  nodeWs: 'ws://127.0.0.1:29944',
  proof: 'http://127.0.0.1:26300',
  indexer: 'http://127.0.0.1:28088/api/v4/graphql',
  indexerWs: 'ws://127.0.0.1:28088/api/v4/graphql/ws',
};

async function docker(...args) {
  return (await exec('docker', args, { timeout: 120_000, maxBuffer: 2 ** 22 })).stdout.trim();
}

/** Start a container that must not exist yet. `docker run` fails on a used name. */
function start(role, memory, ...args) {
  return docker('run', '-d', '--pull', 'never', '--name', `${name}-${role}`, '--label', `${label}=${name}`,
    '--cap-drop', 'ALL', '--security-opt', 'no-new-privileges', '--cpus=2', `--memory=${memory}`,
    '--pids-limit=512', ...args);
}

export async function rpc(method, params = []) {
  const response = await fetch(endpoints.node, {
    method: 'POST', headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }), signal: AbortSignal.timeout(5000),
  });
  const body = await response.json();
  if (!response.ok || body.error) throw new Error(`RPC failed: ${method}: ${JSON.stringify(body.error)}`);
  return body.result;
}

export async function graphql(query, variables = {}) {
  const response = await fetch(endpoints.indexer, {
    method: 'POST', headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ query, variables }), signal: AbortSignal.timeout(5000),
  });
  const body = await response.json();
  if (!response.ok || body.errors) throw new Error(`Indexer query failed: ${JSON.stringify(body.errors)}`);
  return body.data;
}

export const height = async (hash) => Number.parseInt((await rpc('chain_getHeader', hash ? [hash] : [])).number, 16);

export async function waitFor(check, title, seconds = 90) {
  let last;
  for (const end = Date.now() + seconds * 1000; Date.now() < end; await sleep(1000)) {
    try {
      const value = await check();
      if (value) return value;
    } catch (error) { last = error; }
  }
  throw new Error(`Timed out waiting for ${title}`, { cause: last });
}

const healthy = (port) => async () =>
  (await fetch(`http://127.0.0.1:${port}/ready`, { signal: AbortSignal.timeout(2000) })).ok;
const proofArgs = ['--mount', `type=bind,source=${params},target=/params`, '--env', 'MIDNIGHT_PP=/params',
  '--env', 'MIDNIGHT_PROOF_SERVER_JOB_CAPACITY=2'];

/** Let the proof server fetch and check Midnight's public parameters. The stack itself has no network. */
async function fetchParams() {
  await mkdir(params, { recursive: true });
  await start('params', '3g', '-p', '127.0.0.1:26300:6300', ...proofArgs, images.proof);
  await waitFor(healthy(26300), 'the public parameters', 900);
  for (const k of sizesTheProofServerSkips) {
    const answer = await fetch(`${endpoints.proof}/fetch-params/${k}`, { signal: AbortSignal.timeout(120_000) });
    if (!answer.ok) throw new Error(`Fetching the parameters for k = ${k} failed: ${await answer.text()}`);
  }
}

export function checkGenesis(first) {
  if (first !== genesis) throw new Error(`Unexpected genesis ${first}`);
  return first;
}

async function up() {
  for (const image of Object.values(images)) await docker('image', 'inspect', image);
  await docker('network', 'create', '--internal', '--label', `${label}=${name}`, name);
  await start('node', '2g', '--network', name, '--env', 'CFG_PRESET=dev', images.node,
    '--dev', '--force-authoring', '--base-path', '/tmp/noctium-l10', '--no-telemetry', '--reserved-only',
    '--state-pruning', 'archive', '--blocks-pruning', 'archive', '--rpc-external', '--rpc-cors', 'all');
  await start('proof', '3g', '--network', name, ...proofArgs, images.proof);
  await start('indexer', '1536m', '--network', name,
    '--env', `APP__INFRA__NODE__URL=ws://${name}-node:9944`,
    '--env', `APP__INFRA__SPO_NODE__URL=ws://${name}-node:9944`,
    '--env', 'APP__APPLICATION__NETWORK_ID=undeployed',
    '--env', `APP__INFRA__SECRET=${'1'.repeat(64)}`,
    '--env', 'APP__INFRA__SPO_NODE__BLOCKFROST_ID=synthetic', images.indexer);
  const relay = `const net=require('net');for(const [port,role] of [[9944,'node'],[6300,'proof'],[8088,'indexer']])
    net.createServer(s=>{const t=net.connect(port,'${name}-'+role);s.pipe(t);t.pipe(s);
    s.on('error',()=>t.destroy());t.on('error',()=>s.destroy());}).listen(port,'0.0.0.0');`;
  await start('relay', '256m', '--read-only', '-p', '127.0.0.1:29944:9944', '-p', '127.0.0.1:26300:6300',
    '-p', '127.0.0.1:28088:8088', '--entrypoint', 'node', images.relay, '-e', relay);
  await docker('network', 'connect', name, `${name}-relay`);

  await waitFor(async () => await height() >= 2, 'block two');
  const runtime = await rpc('state_getRuntimeVersion');
  if (runtime.specVersion !== specVersion) throw new Error(`Unexpected runtime ${runtime.specVersion}`);
  const first = checkGenesis(await rpc('chain_getBlockHash', [0]));
  await waitFor(async () => await height(await rpc('chain_getFinalizedHead')) >= 1, 'a finalized block');
  await waitFor(healthy(26300), 'the proof server');
  const block = await waitFor(async () => (await graphql('{block{height protocolVersion}}')).block, 'the indexer');
  console.log(JSON.stringify({
    genesis: first, specVersion: runtime.specVersion,
    transactionVersion: runtime.transactionVersion, node: await rpc('system_version'),
    best: await height(), finalized: await height(await rpc('chain_getFinalizedHead')),
    indexed: block, proofServer: await (await fetch(`${endpoints.proof}/version`)).text(),
    proofVersions: await (await fetch(`${endpoints.proof}/proof-versions`)).text(),
  }));
}

/** Listen on a fixed port as a lock for the whole machine. It is free again when this process ends, in any way. */
const listen = () => new Promise((done, fail) => {
  const server = createServer().unref();
  server.once('error', (error) => (error.code === 'EADDRINUSE' ? done(false) : fail(error)));
  server.listen(turnPort, '127.0.0.1', () => done(true));
});

/** Wait until no other stack runs. Names and ports are fixed, so there is one at a time. */
async function turn() {
  const started = Date.now();
  if (!await listen()) {
    console.error(`${name}: waiting for the stack of another process (lsof -nP -iTCP:${turnPort})`);
    do await sleep(1000); while (!await listen());
    console.error(`${name}: free after ${Math.round((Date.now() - started) / 1000)}s`);
  }
  const left = await docker('ps', '-aq', '--filter', `label=${label}=${name}`);
  if (left) {
    throw new Error(`${name} containers exist, but no process holds the lock. If no command uses them (an older copy of`
      + ` this script takes no lock), remove them with:\n`
      + `docker rm -f -v ${left.split('\n').join(' ')} && docker network rm ${name}`);
  }
}

/** Remove what carries this stack's label, and nothing else. */
async function down() {
  const filter = ['--filter', `label=${label}=${name}`];
  const containers = await docker('ps', '-aq', ...filter);
  if (containers) await docker('rm', '-f', '-v', ...containers.split('\n'));
  const networks = await docker('network', 'ls', '-q', ...filter);
  if (networks) await docker('network', 'rm', ...networks.split('\n'));
}

/** What the node has logged so far. It names the reason of a refusal; the RPC answer does not. */
export async function nodeLog() {
  const { stdout, stderr } = await exec('docker', ['logs', `${name}-node`], { maxBuffer: 2 ** 26 });
  return stdout + stderr;
}

async function logs() {
  const names = await docker('ps', '-a', '--filter', `label=${label}=${name}`, '--format', '{{.Names}}');
  for (const container of names.split('\n').filter(Boolean)) {
    const { stdout, stderr } = await exec('docker', ['logs', '--tail', '40', container], { maxBuffer: 2 ** 24 });
    console.error(`--- ${container}\n${stdout}${stderr}`);
  }
}

function run([command, ...args]) {
  return new Promise((done, fail) => {
    const child = spawn(command, args, { stdio: 'inherit' });
    child.on('error', fail);
    child.on('exit', (code) => done(code ?? 1));
  });
}

async function main([mode, ...command]) {
  if (mode === 'images' && !command.length) {
    const pins = Object.values(images);
    if (new Set(pins).size !== pins.length || pins.some(pin => !/^[a-z0-9/-]+@sha256:[0-9a-f]{64}$/.test(pin))) {
      throw new Error('Expected distinct digest-pinned localnet images');
    }
    console.log(pins.join('\n'));
    return 0;
  }
  if (mode !== 'params' && (mode !== 'run' || !command.length)) {
    console.error('Usage: node scripts/localnet10/stack.mjs images | params | run COMMAND [ARG ...]');
    return 1;
  }
  await turn();
  for (const signal of ['SIGINT', 'SIGTERM']) process.on(signal, () => down().finally(() => process.exit(1)));
  try {
    if (mode === 'params') { await fetchParams(); return 0; }
    await up();
    return await run(command);
  } catch (error) {
    await logs();
    throw error;
  } finally { await down(); }
}

if (process.argv[1] === fileURLToPath(import.meta.url)) process.exitCode = await main(process.argv.slice(2));
