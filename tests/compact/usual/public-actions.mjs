const child = (place, key) => ({ path: [...place.path, key] });

function encoded({ value, alignment }) {
  const widths = alignment.map(({ value: atom }) =>
    atom.tag === 'bytes' ? `Bytes ${atom.length}` : atom.tag);
  return value.map((bytes, index) =>
    `${widths[index]} 0x${Buffer.from(bytes).toString('hex')}`).join(', ');
}

function pushed(value) {
  if (value.tag === 'cell') return { value: encoded(value.content) };
  if (value.tag === 'array') {
    return { value: `[${value.content.map(part => pushed(part).value).join('; ')}]` };
  }
  throw new Error(`cannot name a pushed ${value.tag}`);
}

const shown = item => item.path?.join(' / ') ?? item.value ?? item.computed;

function insert(stack, actions) {
  const [container, key, value] = stack.splice(-3);
  const target = child(container, key.value);
  if (!value.changed) actions.push(['write', shown(target), shown(value)]);
  stack.push({ ...container, changed: true });
}

function follow(stack, { path, pushPath }) {
  let place = stack.pop();
  for (const key of path) {
    if (key.tag !== 'value') throw new Error('cannot name a key from the stack');
    const name = encoded(key.value);
    if (pushPath) stack.push(place, { value: name });
    place = child(place, name);
  }
  stack.push(place);
}

const COMPUTED = { lt: 2, eq: 2, and: 2, or: 2, neg: 1 };

function computed(stack, name) {
  if (name === 'member') {
    const [container, key] = stack.splice(-2);
    stack.push({ computed: `member ${shown(child(container, key.value))}` });
  } else if (COMPUTED[name]) {
    const operands = stack.splice(-COMPUTED[name]).map(shown);
    stack.push({ computed: `${name}(${operands.join('; ')})` });
  } else {
    throw new Error(`cannot name the operation ${name}`);
  }
}

/** Returns the public reads and writes of a call in their order, by path and value. */
export function publicActions(program) {
  const stack = [{ path: ['context'] }, { path: ['effects'] }, { path: ['state'] }];
  const actions = [];
  for (const step of program) {
    const [name, detail] = typeof step === 'string' ? [step] : Object.entries(step)[0];
    if (name === 'dup') stack.push(stack.at(-1 - detail.n));
    else if (name === 'idx') follow(stack, detail);
    else if (name === 'push') stack.push(pushed(detail.value));
    else if (name === 'popeq') actions.push(['read', shown(stack.pop()), encoded(detail.result)]);
    else if (name === 'log') actions.push(['event', shown(stack.pop())]);
    else if (name === 'ins') for (let i = 0; i < detail.n; i += 1) insert(stack, actions);
    else computed(stack, name);
  }
  return actions;
}
