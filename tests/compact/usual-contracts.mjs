import assert from 'node:assert/strict';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync }
  from 'node:fs';
import { join, relative, resolve } from 'node:path';
import { SEED, sequences } from './usual/calls.mjs';
import { compare, missedChecks, statedChecks } from './usual/compare.mjs';
import { compactAnswers, compileTwin } from './usual/compact-side.mjs';
import { CONTRACTS, account, commit, key } from './usual/contracts.mjs';
import { ROOT, changedInputs, inventory, ledgerInventory } from './usual/inventory.mjs';
import { circuitSizes, compileNoctium, noctiumAnswers, prepareLean }
  from './usual/noctium-side.mjs';
import { plants } from './usual/plants.mjs';
import { entryNames, form, lines, writtenAt } from './usual/source-text.mjs';
import { LEDGER, PAGE, RECORD, level, page } from './usual/table.mjs';

const [compiler, runtime] = process.argv.slice(2);
const writes = process.argv.includes('--write');
const HERE = join(ROOT, 'tests/compact/usual');
const differences = JSON.parse(readFileSync(join(HERE, 'differences.json'), 'utf8'));
const notCopied = JSON.parse(readFileSync(join(HERE, 'not-copied.json'), 'utf8'));
const tools = { compiler, runtime };
const TOGETHER = 4;
const say = text => process.stderr.write(`${text}\n`);

function checkVoteHash({ generated }) {
  for (const [voter, salt, choice] of [[1, 5, 1], [2, 6, 0], [3, 255, 255]]) {
    const opening = generated.pureCircuits.opening(
      ...[account(voter), key(salt)].map(text => new Uint8Array(Buffer.from(text, 'hex'))),
      BigInt(choice));
    assert.equal(Buffer.from(opening).toString('hex'), commit(voter, salt, choice));
  }
}

const middle = numbers => numbers.toSorted((a, b) => a - b)[Math.floor(numbers.length / 2)];

async function compiled(contract, twinPath, scratch) {
  const runs = [];
  for (const turn of [1, 2, 3]) {
    const place = join(scratch, `${contract.name}-${turn}`);
    mkdirSync(place);
    runs.push({ twin: await compileTwin(tools, twinPath, join(place, 'twin')),
      noctium: compileNoctium(contract, place) });
  }
  const seconds = side => Number(middle(runs.map(run => run[side].seconds)).toFixed(1));
  return { ...runs.at(-1), seconds: { compact: seconds('twin'), noctium: seconds('noctium') } };
}

async function notices(contract, twin, lists, noctium, { shows, line }) {
  const { entry = 'constructor' } = writtenAt(twin.source, line);
  const ownFirst = [...lists.entries()]
    .sort(([, one], [, other]) => (other.entry === entry) - (one.entry === entry));
  for (const [index, list] of ownFirst) {
    const compact = await compactAnswers(twin, contract, [list]);
    const { unlisted } = compare(contract, [list], compact, [noctium[index]], differences);
    if (unlisted.some(({ parts }) => parts.some(part => shows.includes(part)))) return true;
  }
  return false;
}

async function compilePlant(contract, source, place) {
  const file = join(place, `${contract.twin ?? contract.name}.compact`);
  mkdirSync(place);
  writeFileSync(file, source);
  return compileTwin(tools, file, join(place, 'twin'));
}

async function compiledPlants(contract, planted, scratch) {
  const twins = [];
  for (let first = 0; first < planted.length; first += TOGETHER) {
    twins.push(...await Promise.all(planted.slice(first, first + TOGETHER)
      .map(({ source }, index) => compilePlant(contract, source,
        join(scratch, `${contract.name}-plant-${first + index}`)))));
  }
  return twins;
}

async function plantAll(contract, twinSource, lists, noctium, scratch) {
  const planted = plants(twinSource, contract.keys);
  const twins = await compiledPlants(contract, planted, scratch);
  const result = { planted: 0, unnoticed: [], silent: [] };
  for (const [index, { source: _, shows, ...plant }] of planted.entries()) {
    const noticed = await notices(contract, twins[index], lists, noctium,
      { shows, line: plant.line });
    const silent = contract.silent?.find(row =>
      row.text === plant.text && row.plant === plant.plant);
    assert.ok(!(noticed && silent), `${contract.name}: a call noticed ${plant.plant}`);
    result.planted += 1;
    if (silent) result.silent.push({ ...plant, reason: silent.reason });
    else if (!noticed) result.unnoticed.push(plant);
  }
  return result;
}

const pair = (compact, noctium) => ({ compact, noctium });

async function judge(contract, scratch, search) {
  const twinPath = join(HERE, `${contract.twin ?? contract.name}.compact`);
  const [twinSource, source] = [twinPath, join(ROOT, contract.noctium)]
    .map(path => readFileSync(path, 'utf8'));
  const built = await compiled(contract, twinPath, scratch);
  if (contract.name === 'Ballot') checkVoteHash(built.twin);
  const lists = sequences(contract);
  const noctium = noctiumAnswers(contract, lists, built.noctium, search);
  const compact = await compactAnswers(built.twin, contract, lists);
  const { counts, unlisted } = compare(contract, lists, compact, noctium, differences);
  const texts = Object.values(counts).flatMap(count => count.texts);
  assert.deepEqual(statedChecks(twinSource), statedChecks(source), `${contract.name}: checks`);
  for (const text of [twinSource, source]) {
    assert.deepEqual(entryNames(text), Object.keys(contract.entries), `${contract.name}: entries`);
  }
  const uncalledChecks = statedChecks(source).filter(text => !texts.includes(text));
  const problems = [...unlisted.map(({ text }) => text),
    ...missedChecks(contract, lists, noctium)];
  const names = Object.keys(contract.entries);
  const sizes = circuitSizes(built);
  const evidence = name => {
    const { texts: _, ...count } = counts[name];
    return { ...count, unlisted: unlisted.filter(({ entry }) => entry === name).length };
  };
  const entries = Object.fromEntries(names.map(name => {
    const { compact, noctium } = sizes[`${contract.name}.${name}`];
    return [name, {
      ...evidence(name), form: form(source, name),
      k: pair(compact.k, noctium.k), modelK: pair(compact.modelK, noctium.modelK),
      rows: pair(compact.rows, noctium.rows),
    }];
  }));
  const planted = await plantAll(contract, twinSource, lists, noctium, scratch);
  return { problems, evidence: {
    name: contract.name, source: contract.noctium, twin: relative(ROOT, twinPath),
    seconds: built.seconds, lines: pair(lines(twinSource), lines(source)),
    constructor: evidence('constructor'), entries, uncalledChecks, plants: planted,
  } };
}

async function judgeAll(scratch) {
  symlinkSync(resolve(runtime, '../..'), join(scratch, 'node_modules'));
  const search = prepareLean(scratch);
  const problems = [];
  const contracts = [];
  for (const contract of CONTRACTS) {
    const started = performance.now();
    const judged = await judge(contract, scratch, search);
    problems.push(...judged.problems);
    contracts.push(judged.evidence);
    say(`${contract.name}: ${((performance.now() - started) / 1000).toFixed(0)} s`);
  }
  return { problems, record: {
    schemaVersion: 1, compact: '0.38.0', seed: SEED, inputs: inventory(),
    differences: differences.map(({ name, entries = ['all'], compared, reason }) => (
      { name, entries, compared, reason })),
    notCopied, contracts,
  } };
}

const timeless = record => ({ ...record,
  contracts: record.contracts.map(({ seconds: _, ...rest }) => rest) });

const parent = join(ROOT, 'build/experiments');
mkdirSync(parent, { recursive: true });
const scratch = mkdtempSync(join(parent, 'usual-contracts-'));
try {
  const { problems, record } = await judgeAll(scratch);
  for (const problem of problems.slice(0, 20)) say(problem);
  assert.equal(problems.length, 0, `${problems.length} differences or missed checks`);
  for (const contract of record.contracts) {
    assert.deepEqual(contract.uncalledChecks, [], `${contract.name}: checks that no call broke`);
    assert.deepEqual(contract.plants.unnoticed, [], `${contract.name}: unnoticed plants`);
    for (const entry of Object.keys(contract.entries)) {
      console.log(`${contract.name}.${entry}: ${level(contract, entry)}`);
    }
  }
  for (const { name } of differences) {
    assert.ok(record.contracts.some(({ constructor, entries }) =>
      [constructor, ...Object.values(entries)].some(({ listed }) => listed[name])),
    `no call shows the listed difference "${name}"`);
  }
  if (writes) {
    writeFileSync(RECORD, `${JSON.stringify(record, null, 1)}\n`);
    const ledger = JSON.parse(readFileSync(LEDGER, 'utf8'));
    writeFileSync(PAGE, page(record, [], ledger, changedInputs(ledger, ledgerInventory())));
  } else {
    assert.deepEqual(timeless(record), timeless(JSON.parse(readFileSync(RECORD, 'utf8'))),
      'the record is old: read the difference, then run again with --write');
  }
} finally {
  rmSync(scratch, { recursive: true });
}
