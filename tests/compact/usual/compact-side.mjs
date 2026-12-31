import { execFile, spawnSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
import { promisify } from 'node:util';
import { ledgerValues, publicActions } from './public-actions.mjs';
import { writtenAt } from './source-text.mjs';

const start = promisify(execFile);
const WALLET = '00'.repeat(32);
const load = path => import(pathToFileURL(path).href);

let failedQuery;
let watched;

function watchQueries(context) {
  if (watched === context) return;
  watched = context;
  const { query } = context;
  context.query = function watchedQuery(...values) {
    try {
      return query.apply(this, values);
    } catch (error) {
      [failedQuery] = values;
      throw error;
    }
  };
}

/** Compiles a twin and returns its generated contract with the seconds that it took. */
export async function compileTwin({ compiler, runtime }, source, output) {
  const started = performance.now();
  await start(compiler, ['--feature-ledger-10', '--skip-zk', source, output]);
  const seconds = (performance.now() - started) / 1000;
  const generated = await load(join(output, 'contract/index.js'));
  const library = await load(resolve(runtime, 'dist/index.js'));
  watchQueries(library.QueryContext.prototype);
  return { generated, seconds, output, runtime: library, source: readFileSync(source, 'utf8') };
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

const keyBytes = ({ value }) => Buffer.from(value.value[0]);

function failure({ message }, { generated, source }, data) {
  const [, line] = message.match(/\.compact line (\d+) char \d+: cast /) ?? [];
  if (line) return { failed: writtenAt(source, Number(line)) };
  if (!failedQuery) return {};
  const [place, key] = failedQuery.filter(step => step.idx).flatMap(({ idx }) => idx.path);
  const names = Object.keys(generated.ledger(data));
  return { failed: {
    read: names[keyBytes(place)[0] ?? 0], key: key && keyBytes(key).toString('hex') } };
}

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
    failedQuery = undefined;
    try {
      const done = await instance.circuits[step.entry](context,
        ...passed(contract.entries[step.entry].types, step.inputs));
      state = done.context.callContext.currentQueryContext.state;
      const [proof] = done.context.callProofDataTrace;
      answers.push({
        accepted: true, returned: returned(done.result), state: stored(twin, state),
        actions: publicActions(proof.publicTranscript),
        ...ledgerValues({ ...proof, events: done.context.events }),
      });
    } catch (error) {
      answers.push({ ...refusal(error), ...failure(error, twin, state),
        state: stored(twin, state) });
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
