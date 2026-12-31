import { DEADLINE } from './contracts.mjs';

export const SEED = 42;
const RUNS = 16;
const DEPTH = 12;

function picker(seed) {
  let state = seed >>> 0;
  return list => {
    state = (Math.imul(state, 1664525) + 1013904223) >>> 0;
    return list[Math.floor(state / 2 ** 32 * list.length)];
  };
}

const timed = step => ({ time: DEADLINE - 1, ...step });

function edges(name, type) {
  if (type.length) {
    const sized = bytes => ({ [name]: '01'.repeat(bytes) });
    return [sized(type.length - 1), sized(type.length + 1)];
  }
  return [0n, type.largest, type.largest + 1n].map(value => ({ [name]: value }));
}

function byOne(name, type, value) {
  if (!type.length) {
    return [value - 1n, value + 1n].filter(near => near >= 0n && near <= type.largest)
      .map(near => ({ [name]: near }));
  }
  const bump = place => {
    const bytes = Buffer.from(value, 'hex');
    bytes[place] = (bytes[place] + 1) % 256;
    return { [name]: bytes.toString('hex') };
  };
  return [bump(0), bump(type.length - 1)];
}

const numberEdges = (name, type) => type.length ? [] : edges(name, type).slice(0, 2);

const forEach = (types, change) =>
  Object.entries(types).flatMap(([name, type]) => change(name, type));

const alike = (first, second) =>
  first.length === second.length && first.largest === second.largest;

/** Returns each change that swaps two arguments of the same type. */
export const swaps = (types, inputs) => Object.keys(types).flatMap((first, index, names) =>
  names.slice(index + 1).filter(second => alike(types[first], types[second]))
    .map(second => ({ [first]: inputs[second], [second]: inputs[first] })));

const pairs = breaks => Object.values(breaks).flatMap((first, index) =>
  Object.values(breaks).slice(index + 1).map(second => [first, second]));

const both = ([first, second]) => ({
  deploy: { ...first.deploy, ...second.deploy },
  inputs: { ...first.inputs, ...second.inputs },
  extra: [...first.extra ?? [], ...second.extra ?? []],
  ...((second.time ?? first.time) === undefined ? {} : { time: second.time ?? first.time }),
});

function entrySequences(contract, entry, scene) {
  const good = timed({ entry, inputs: scene.inputs, ...(scene.time && { time: scene.time }) });
  const sequence = (rule, change = {}, after = [], expected = undefined) => {
    const call = {
      ...good, inputs: { ...good.inputs, ...change.inputs }, time: change.time ?? good.time,
    };
    const steps = [...(change.replaced ?? scene.before), ...(change.extra ?? [])].map(timed);
    return {
      rule, entry, deploy: { ...contract.constructor.good, ...change.deploy },
      steps: [...steps, call, ...(change.again ? [call] : after)],
      ...(expected && { expected: { answer: steps.length + 1, text: expected } }),
    };
  };
  const changed = (rule, changes) =>
    changes.map(inputs => sequence(rule, { inputs }, [good]));
  return [
    sequence('second call', {}, [good]),
    ...changed('edge of a type', forEach(scene.types, edges)),
    ...changed('input changed by one',
      forEach(scene.types, (name, type) => byOne(name, type, scene.inputs[name]))),
    ...changed('two arguments swapped', swaps(scene.types, scene.inputs)),
    ...scene.limits.map(change => sequence('limit', change)),
    ...scene.missing.map(change => sequence('missing entry', change)),
    ...scene.filled.map(change =>
      sequence('another key filled', { ...change, again: true })),
    ...(scene.holds ? forEach(scene.types, numberEdges) : []).map(inputs =>
      sequence('edge with room for it',
        { ...scene.holds({ ...scene.inputs, ...inputs }), inputs, again: true })),
    ...(scene.others ?? []).map(inputs =>
      sequence('repeat with other inputs', { extra: [good], inputs })),
    ...scene.wide.map(change => sequence('sum past a narrower width', change)),
    ...Object.entries(scene.breaks).map(([text, change]) =>
      sequence('one check broken', change, [good], text)),
    ...pairs(scene.breaks).map(pair => sequence('two checks broken', both(pair))),
  ];
}

function constructorSequences(contract) {
  const { types, good, breaks, limits } = contract.constructor;
  const [entry, scene] = Object.entries(contract.entries)[0];
  const call = timed({ entry, inputs: scene.inputs });
  const sequence = (rule, change, expected) => ({
    rule, entry: 'constructor', deploy: { ...good, ...change }, steps: [call],
    ...(expected && { expected: { answer: 0, text: expected } }),
  });
  return [
    ...forEach(types, edges).map(change => sequence('edge of a type', change)),
    ...forEach(types, (name, type) => byOne(name, type, good[name]))
      .map(change => sequence('input changed by one', change)),
    ...limits.map(change => sequence('limit', change)),
    ...Object.entries(breaks).map(([text, change]) =>
      sequence('one check broken', change, text)),
    ...pairs(breaks).map(([first, second]) =>
      sequence('two checks broken', { ...first, ...second })),
  ];
}

function randomSequences(contract) {
  const pick = picker(SEED);
  return Array.from({ length: RUNS }, () => {
    let time = DEADLINE - pick([1, 2]);
    const steps = Array.from({ length: DEPTH }, () => {
      time += pick([0, 0, 0, 0, 0, 1]);
      return { ...contract.random(pick), time };
    });
    return { rule: 'random', entry: 'all', deploy: contract.constructor.good, steps };
  });
}

/** Returns the call lists of one contract: each a deployment and the calls after it. */
export function sequences(contract) {
  return [
    ...constructorSequences(contract),
    ...Object.entries(contract.entries)
      .flatMap(([entry, scene]) => entrySequences(contract, entry, scene)),
    ...randomSequences(contract),
  ];
}
