const LEDGER = /^export (?:sealed )?ledger (\w+): (.*);$/;
const ENTRY = /^(?:export circuit|constructor)\b/;
const CHECK = /^\s*assert\(/;
const ARGUMENT = /(\w+): (Uint<\d+>|Bytes<\d+>|Field)/g;
const READ = /^\s*const (\w+) = (.*);$/;
const ALL = ['verdict', 'text', 'failed', 'returned', 'state', 'actions'];
const REFUSAL = ['verdict', 'text'];

const isNumber = type => /^Uint/.test(type);
const valueOf = type => type.match(/^Map<.*, (Uint<\d+>|Bytes<\d+>)>$/)?.[1] ?? type;

const ledgerOf = lines => new Map(lines.map(line => line.match(LEDGER)).filter(Boolean)
  .map(([, name, type]) => [name, type]));

function typeOf(text, ledger, names) {
  const [, map] = text.match(/(\w+)\.lookup\(/) ?? [];
  if (map) return valueOf(ledger.get(map));
  if (text.startsWith('persistentHash')) return 'Bytes<32>';
  const [, name] = text.match(/^(?:disclose\()?(\w+)\)?$/) ?? [];
  return names.get(name)?.type ?? ledger.get(name);
}

function entriesOf(lines) {
  return lines.flatMap((line, start) => {
    if (!ENTRY.test(line)) return [];
    const open = lines.findIndex((text, index) => index >= start && /\{$/.test(text));
    const close = lines.findIndex((text, index) => index > open && text === '}');
    const head = lines.slice(start, open + 1).join(' ');
    const types = [...head.matchAll(ARGUMENT)].map(([, name, type]) => [name, type]);
    return [{ open, close, types }];
  });
}

const uses = (line, name) =>
  [...line.replace(/"[^"]*"/, text => ' '.repeat(text.length))
    .matchAll(new RegExp(`(?<!const )\\b${name}\\b(?! = |\\.)`, 'g'))];

function fits(line, index, wanted, found) {
  if (wanted.group !== found.group) return false;
  const isKey = /\.\w+\($/.test(line.slice(0, index));
  const free = (CHECK.test(line) || / as Uint/.test(line)) && !isKey;
  return found.type === wanted.type || (free && isNumber(found.type) && isNumber(wanted.type));
}

function otherNames(line, names) {
  const order = [...names];
  return order.flatMap(([name, wanted], place) => uses(line, name).flatMap(({ index }) => {
    const others = [...order.slice(place + 1), ...order.slice(0, place)]
      .filter(([, found]) => fits(line, index, wanted, found)).map(([other]) => other);
    return (isNumber(wanted.type) ? others : others.slice(0, 1)).map(other => ({
      plant: `${other} in place of ${name}`, shows: ALL,
      line: line.slice(0, index) + other + line.slice(index + name.length) }));
  }));
}

function namePlants(lines, ledger, { open, close, types }) {
  const names = new Map([
    ...[...ledger].map(([name, type]) => [name, { type, group: 'ledger' }]),
    ...types.map(([name, type]) => [name, { type, group: 'argument' }]),
  ]);
  return lines.slice(open + 1, close).flatMap((line, offset) => {
    const found = otherNames(line, names)
      .map(plant => ({ ...plant, index: open + 1 + offset }));
    const [, name, text] = line.match(READ) ?? [];
    const group = text?.startsWith('persistentHash') ? 'undisclosed' : 'read';
    if (name) names.set(name, { type: typeOf(text, ledger, names), group });
    return found;
  });
}

const largestOf = type => 2n ** BigInt(type.match(/\d+/)[0]) - 1n;

const edgesOf = (name, type) => type === 'Field'
  ? [['zero', `disclose(${name}) != (0 as Field)`],
    ['the largest value', `disclose(${name}) + 1 != (0 as Field)`]]
  : [['zero', `disclose(${name}) != 0`],
    ['the largest value', `disclose(${name}) != ${largestOf(type)}`]];

const edgePlants = (lines, { close, types }) =>
  types.filter(([, type]) => !type.startsWith('Bytes')).flatMap(([name, type]) =>
    edgesOf(name, type).map(([edge, holds]) => ({
      plant: `${edge} refused in ${name}`, shows: REFUSAL, index: close - 1,
      line: `  assert(${holds}, "edge refused");\n${lines[close - 1]}`,
    })));

function repeatPlants(lines, { open, close }) {
  const body = lines.slice(open + 1, close);
  return body.flatMap((line, offset) => {
    const [whole, map, key] = line.match(/!(\w+)\.member\((\w+)\)/) ?? [];
    if (!whole || !CHECK.test(line)) return [];
    const write = body.find(text => text.includes(`${map}.insert(${key}, `));
    const value = write.trim().slice(`${map}.insert(${key}, `.length, -2);
    const other = `(${map}.member(${key}) ? ${map}.lookup(${key}) != ${value} : true)`;
    return [{ plant: 'repeat accepted with another value', shows: ALL,
      index: open + 1 + offset, line: line.replace(whole, other) }];
  });
}

function fieldPlants(lines) {
  return lines.flatMap((line, index) => {
    const [, field, type] = line.match(LEDGER) ?? [];
    const bits = type && Number(valueOf(type).match(/^Uint<(\d+)>$/)?.[1]);
    return [8, 16, 32].filter(width => width < bits).map(width => {
      const cast = text => text
        .replace(new RegExp(`^(\\s*${field} = )(.*);$`), `$1($2) as Uint<${width}>;`)
        .replace(new RegExp(`^(\\s*${field}\\.insert\\((?:disclose\\(\\w+\\)|\\w+), )(.*)\\);$`),
          `$1($2) as Uint<${width}>);`);
      const declared = line.replace(/Uint<\d+>(?=>?;$)/, `Uint<${width}>`);
      return { plant: `stored number narrowed to ${width} bits`, shows: REFUSAL,
        index, whole: lines.map(cast).with(index, declared) };
    });
  });
}

const resultPlants = lines => lines.flatMap((line, index) => {
  const [, bits] = line.match(/^export circuit .*\): Uint<(\d+)> \{$/) ?? [];
  return bits ? [{ plant: 'result type widened', shows: ['types'], index,
    line: line.replace(/Uint<\d+> \{$/, `Uint<${2 * bits}> {`) }] : [];
});

/** Returns copies of a twin with another name, edge, repeat, field width or result type. */
export function valuePlants(lines) {
  const ledger = ledgerOf(lines);
  const found = [...fieldPlants(lines), ...resultPlants(lines),
    ...entriesOf(lines).flatMap(entry => [...namePlants(lines, ledger, entry),
      ...edgePlants(lines, entry), ...repeatPlants(lines, entry)])];
  return found.map(({ index, line, whole, plant, shows }) => ({
    plant, shows, line: index + 1, text: lines[index].trim(),
    source: (whole ?? lines.with(index, line)).join('\n'),
  }));
}
