import { execFileSync, spawnSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
import { publicActions } from './public-actions.mjs';

const WALLET = '00'.repeat(32);
const load = path => import(pathToFileURL(path).href);

/** Compiles a twin and returns its generated contract with the seconds that it took. */
export async function compileTwin({ compiler, runtime }, source, output) {
  const started = performance.now();
  execFileSync(compiler, ['--feature-ledger-10', '--skip-zk', source, output],
    { encoding: 'utf8', stdio: 'pipe' });
  const seconds = (performance.now() - started) / 1000;
  const generated = await load(join(output, 'contract/index.js'));
  return { generated, seconds, output, runtime: await load(resolve(runtime, 'dist/index.js')) };
}

const argument = value => typeof value === 'string' ? Buffer.from(value, 'hex') : value;
const passed = (types, values) => Object.keys(types)
  .map(name => argument(values[name]))
  .map(value => Buffer.isBuffer(value) ? new Uint8Array(value) : value);

function plain(value) {
  if (value instanceof Uint8Array) return Buffer.from(value).toString('hex');
  if (typeof value === 'object') {
    return [...value].map(([key, entry]) => [plain(key), plain(entry)]).sort();
  }
  return String(value);
}

function stored(twin, data) {
  const fields = twin.generated.ledger(data);
  return Object.fromEntries(Object.keys(fields).sort().map(name => [name, plain(fields[name])]));
}

const returned = result => Array.isArray(result) && !result.length ? [] : [plain(result)];

const refusal = error => (
  { accepted: false, text: error.message.replace(/^(Error|failed assert): /, '') });

async function play(twin, contract, sequence) {
  const { generated, runtime } = twin;
  const instance = new generated.Contract({});
  let state;
  const answers = [];
  try {
    const deployed = await instance.initialState(
      runtime.createConstructorContext(null, WALLET),
      ...passed(contract.constructor.types, sequence.deploy));
    state = deployed.currentContractState.data;
    answers.push({ accepted: true, state: stored(twin, state) });
  } catch (error) {
    return [refusal(error)];
  }
  for (const step of sequence.steps) {
    const context = runtime.createCircuitContext({
      circuitId: step.entry, contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: WALLET, contractState: state, privateState: null,
      time: step.time,
    });
    try {
      const done = await instance.circuits[step.entry](context,
        ...passed(contract.entries[step.entry].types, step.inputs));
      state = done.context.callContext.currentQueryContext.state;
      answers.push({
        accepted: true, returned: returned(done.result), state: stored(twin, state),
        actions: publicActions(done.context.callProofDataTrace[0].publicTranscript),
      });
    } catch (error) {
      answers.push({ ...refusal(error), state: stored(twin, state) });
    }
  }
  return answers;
}

/** Returns the answers of a twin to all call lists. */
export async function compactAnswers(twin, contract, sequences) {
  const answers = [];
  for (const sequence of sequences) answers.push(await play(twin, contract, sequence));
  return answers;
}

/** Returns k and rows of each entry of a twin, as Midnight's own tool counts them. */
export function compactSizes(twin, compiler, entries) {
  return Object.fromEntries(entries.map(entry => {
    const circuit = join(twin.output, 'zkir', `${entry}.zkir`);
    const said = spawnSync(join(compiler, '../zkir-v4'), ['mock-compile', circuit],
      { encoding: 'utf8' });
    const [, k, rows] = said.stderr.match(/\(k=(\d+), rows=(\d+)\)/);
    return [entry, { k: Number(k), rows: Number(rows) }];
  }));
}
