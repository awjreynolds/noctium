const CHECK = /^\s*assert\(.*\);$/;
const LIMIT = /(\w+) ([<>]=?) (\w+)/;
const TIME = /(blockTime(?:Lt|Gte))\((\w+)\)/;
const WRITE = /^\s*(\w+\.insert\(.*\)|\w+ = .*);$/;

function moved(line, up) {
  if (TIME.test(line)) return line.replace(TIME, `$1($2 ${up ? '+' : '-'} 1 as Uint<64>)`);
  return line.replace(LIMIT, (_, value, sign, limit) => {
    if (/^\d+$/.test(limit)) return `${value} ${sign} ${BigInt(limit) + (up ? 1n : -1n)}`;
    return up ? `${value} ${sign} ${limit} + 1` : `${value} + 1 ${sign} ${limit}`;
  });
}

function changesOf(line) {
  if (!TIME.test(line) && !LIMIT.test(line)) return ['check removed'];
  const lowest = line.match(LIMIT)?.[3] === '0';
  return ['check removed', 'limit one higher', ...(lowest ? [] : ['limit one lower'])];
}

const CHANGE = {
  'check removed': () => '',
  'limit one higher': line => moved(line, true),
  'limit one lower': line => moved(line, false),
};

/** Returns copies of a twin with one planted difference in each. */
export function plants(source) {
  const lines = source.split('\n');
  const entries = lines.findIndex(line => /^export circuit/.test(line));
  return lines.flatMap((line, index) => {
    const at = { line: index + 1, text: line.trim() };
    if (CHECK.test(line)) {
      return changesOf(line).map(plant => ({
        ...at, plant, shows: ['verdict', 'text'],
        source: lines.with(index, CHANGE[plant](line)).join('\n'),
      }));
    }
    const next = lines[index + 1] ?? '';
    if (index < entries || !WRITE.test(line) || !WRITE.test(next)) return [];
    return [{
      ...at, plant: 'two writes swapped', shows: ['actions'],
      source: lines.with(index, next).with(index + 1, line).join('\n'),
    }];
  });
}
