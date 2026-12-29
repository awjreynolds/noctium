import { execFileSync, spawnSync } from 'node:child_process';
import { writeFileSync, mkdirSync, symlinkSync, mkdtempSync, rmSync } from 'node:fs';
import { resolve } from 'node:path';
import assert from 'node:assert/strict';

const rows = [];
const u = 'Uint<8>';
const b = 'Boolean';
const types = (t) =>
  t
    .replace('Boolean', 'Bool')
    .replace('Uint', 'UInt')
    .replace('<', ' ')
    .replace('>', '')
    .replace('Field', 'Native');
function pair(name, compact, lean, type = u, options = {}) {
  rows.push({ name, compact, lean, type, input: u, args: [0, 1, 2, 255], ...options });
}
function expr(name, c, n, t, o) {
  pair(name, 'return ' + c + ';', 'return observed : ' + types(t ?? u) + ' := ' + n, t, o);
}
for (const [name, c, n] of [
  ['unused', 'const z = x - 1;', 'let z := sub(x, 1)'],
  ['guarded', 'if (x == 0) { const z = x - 1; }', 'if eq(x, 0) then { let z := sub(x, 1) } else { }'],
  ['condition', 'const z = x - 1 == 0;', 'let z := eq(sub(x, 1), 0)'],
  ['inactive', 'if (x != 0) { const z = x - 1; }', 'if boolNot(eq(x, 0)) then { let z := sub(x, 1) } else { }'],
  [
    'shadow',
    'if (x == 0) { const x = 7; assert(x == 7, "inner"); }',
    'if eq(x, 0) then { let x := uint(7) assert eq(x, 7), "inner" } else { }',
  ],
  [
    'sibling',
    'if (x == 0) { const y = x; assert(y == 0, "zero"); } else { const y = x; assert(y != 0, "other"); }',
    'if eq(x, 0) then { let y := x assert eq(y, 0), "zero" } else { let y := x assert boolNot(eq(y, 0)), "other" }',
  ],
])
  pair(name, c + ' return x;', n + ' return observed : UInt 8 := x');
for (const [a, z] of [
  [1, 2],
  [2, 1],
])
  pair(
    'order' + a,
    'assert(x == ' + a + ', "first"); assert(x == ' + z + ', "second"); return x;',
    'assert eq(x, ' + a + '), "first" assert eq(x, ' + z + '), "second" return observed : UInt 8 := x',
  );
for (const [op, fn] of [
  ['&&', 'andThen'],
  ['||', 'orElse'],
]) {
  for (const [side, l, r] of [
    ['left', 0, 1],
    ['right', 1, 0],
  ]) {
    const c = ['(x - 1 == 0)', '(x == 0)'];
    const n = ['eq(sub(x, 1), 0)', 'eq(x, 0)'];
    expr(fn + side, c[l] + ' ' + op + ' ' + c[r], fn + '(' + n[l] + ', ' + n[r] + ')', b);
  }
}
for (const w of [1, 3, 7])
  expr('cast' + w, 'x as Uint<' + w + '>', 'cast(UInt ' + w + ', x)', 'Uint<' + w + '>', {
    args: [0, 2 ** w - 1, 2 ** w, 255],
  });
expr('fieldCast', 'x as Uint<8>', 'cast(UInt 8, x)', u, { input: 'Field', args: [0, 255, 256, 65537] });
for (const t of [b, 'Field', 'Uint<17>', ...[0, 3, 31, 33, 63].map((w) => 'Bytes<' + w + '>')])
  expr('zero' + types(t).replace(' ', ''), 'default<' + t + '>', 'default(' + types(t) + ')', t, { args: [0] });
for (const w of [0, 1, 2])
  pair(
    'loop' + w,
    'for (const i of 3..' + (3 + w) + ') { assert(x != i, "body"); } return x;',
    'for i in 3 ..< ' + (3 + w) + ' do assert boolNot(eq(cast(Native, x), i)), "body" end return observed : UInt 8 := x',
    u,
    { args: [2, 3, 4, 5] },
  );
for (const [name, c, n, t] of [
  ['member', 'return m.member(k);', 'member m[x] as seen return observed : Bool := seen', b],
  ['lookup', 'return m.lookup(k);', 'read m[x] as seen return observed : UInt 8 := seen', u],
  [
    'remove',
    'm.remove(k); return m.member(k);',
    'remove m[x] member m[x] as seen return observed : Bool := seen',
    b,
  ],
  [
    'overwrite',
    'm.insert(k, 9); return m.lookup(k);',
    'insert m[x] := 9 read m[x] as seen return observed : UInt 8 := seen',
    u,
  ],
])
  pair(name, 'const k = disclose(x); m.insert(1, 7); ' + c, 'insert m[uint(1)] := 7 ' + n, t, {
    state: 'export ledger m: Map<Uint<8>, Uint<8>>;',
    fields: 'map m : UInt 8 => UInt 8',
    args: [0, 1],
  });
for (const [name, c, n] of [
  ['dec', 'total.decrement(disclose(x));', 'decrement total by x'],
  ['inc', 'total.increment(disclose(x));', 'increment total by x'],
  ['cross', 'total.increment(disclose(x)); total.increment(1);', 'increment total by x increment total by 1'],
  [
    'cancel',
    'total.increment(disclose(x)); total.decrement(disclose(x));',
    'increment total by x decrement total by x',
  ],
])
  pair(
    name,
    c + ' return total.read();',
    n + ' read total as seen return observed : UInt 64 := seen',
    'Uint<64>',
    { state: 'export ledger total: Counter;', fields: 'counter total', input: 'Uint<16>', args: [0, 1, 65535] },
  );
const cell = { state: 'export ledger saved: Uint<8>;', fields: 'cell saved : UInt 8' };
for (const [name, c, n] of [
  ['ctorSub', 'disclose(x) - 1', 'sub(x, 1)'],
  ['ctorCast', '(disclose(x) as Uint<3>) as Uint<8>', 'cast(UInt 8, cast(UInt 3, x))'],
])
  pair(name, 'return saved;', 'read saved as seen return observed : UInt 8 := seen', u, {
    ...cell,
    ctor: 'constructor(x: Uint<8>) { saved = ' + c + '; }',
    init: 'constructor(x : UInt 8) where initialize saved := ' + n + ' end',
    args: [0, 1, 7, 8],
  });
for (const value of [0, 1])
  pair(
    'release' + value,
    'if (disclose(x == ' + value + ')) { saved = disclose(x); } return saved;',
    'if disclose(eq(x, ' +
      value +
      ')) then { write saved := disclose(x) } else { } read saved as seen return observed : UInt 8 := seen',
    u,
    { ...cell, private: true },
  );
for (const v of [0, 1])
  pair('early' + v, 'if (x == ' + v + ') { return 7; } return x - 1;', 'return observed : UInt 8 := result', u, {
    early: v,
  });
for (const i of [0, 1]) {
  const c = ['assert(x - 1 == 0, "sub");', 'assert((x as Uint<1>) == 1, "cast");'];
  const n = ['assert eq(sub(x, 1), 0), "sub"', 'assert eq(cast(UInt 1, x), 1), "cast"'];
  pair(
    'mixed' + i,
    c[i] + ' ' + c[1 - i] + ' return x;',
    n[i] + ' ' + n[1 - i] + ' return observed : UInt 8 := x',
  );
}
expr('skipAnd', '(x != 0) && (x - 1 == 0)', 'andThen(boolNot(eq(x, 0)), eq(sub(x, 1), 0))', b);

const refusals = new Map([
  ['failed assert: result of subtraction would be negative', 'unsigned subtraction underflow'],
  ['Error: arithmetic overflow', 'Counter subtraction underflow'],
  ['Error: expected a cell, received null', "missing map key in 'm'"],
  ...['body', 'first', 'second', 'sub', 'cast', 'zero', 'other'].map((label) => [
    'failed assert: ' + label,
    'assert ' + label,
  ]),
]);
const [cc, rt] = process.argv.slice(2);
assert.equal(rows.length, 44);
execFileSync('lake', ['build', 'Noctium.Compiler'], { stdio: 'inherit' });
mkdirSync('build/experiments', { recursive: true });
const dir = mkdtempSync(resolve('build/experiments/compact-edges-'));
try {
  mkdirSync(dir + '/node_modules/@midnightntwrk', { recursive: true });
  symlinkSync(rt, dir + '/node_modules/@midnightntwrk/compact-runtime-v2', 'dir');
  const expected = [];
  let shadowSource;
  const runtime = await import(rt + '/dist/index.js');
  const wallet = '00'.repeat(32);
  const print = (x) => (x instanceof Uint8Array ? JSON.stringify([...x]) : String(x));
  let lean = `import Noctium.Compiler
open Noctium
open scoped Noctium
def edgeContext : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
def renderValue : Value → String
  | .uint _ v | .native v => toString v
  | .bool v => toString v
  | .bytes _ vs => "[" ++ String.intercalate "," (vs.map toString) ++ "]"
  | v => reprStr v
def failedLabel (e : Entrypoint) (env : EvalEnv) (s : LedgerState) : IO String := do
  let mut env := env
  let mut state := s.resetCallEffects
  for effect in e.effects, span in e.effectSpans, i in [0:e.effects.length] do
    match runEffectsWithGuardsAndEnv edgeContext [effect] e.effectGuards[i]?.toList env state with
    | .ok (nextEnv, nextState) =>
      env := nextEnv
      state := nextState
    | .error _ =>
      let line := (← IO.FS.lines ${JSON.stringify(dir + '/Pairs.lean')})[span.line - 1]!
      let some label := ((String.ofList (line.toList.drop span.column)).splitOn "\\"")[1]? | break
      return "assert " ++ label
  throw (IO.userError "no failed assertion")
def startEdge (c : Contract) (env : EvalEnv) : Except String LedgerState :=
  match c.constructor with
    | some ctor => ctor.run edgeContext env c.state
    | none => Constructor.defaults c.state
def refusalEdge (c : Contract) (v : Value) (reason : String) : IO String := do
  unless reason == "state transition guard failed" do return reason
  let [e] := c.entrypoints | throw (IO.userError "entry")
  let env := [("x", v)]
  let s ← IO.ofExcept (startEdge c env)
  failedLabel e (if e.circuit.inputs.isEmpty then [] else env) s
def sampleEdge (c : Contract) (v : Value) : Except String String := do
  let [e] := c.entrypoints | throw "entry"
  let env := [("x", v)]
  let s ← startEdge c env
  let (out, next) ← e.run edgeContext (if e.circuit.inputs.isEmpty then [] else env) s
  let some result := out.lookup "observed" | throw "result"
  let mut r := renderValue result
  for (_, a) in next.cells do r := r ++ "/" ++ renderValue a
  for (_, a) in next.trees do
    let .scalar x := a | throw "tree"
    r := r ++ "/" ++ renderValue x
  for (_, m) in next.maps do
    r := r ++ "/" ++ String.intercalate "," ((m.map fun (k,x) => renderValue k ++ "=" ++ renderValue x).mergeSort)
  return r
def runSamples (c : Contract) (vs : List Value) : IO Unit := do
  match c.validate Capabilities.source with
  | .error d => IO.println ("invalid " ++ c.name ++ " " ++ d.message)
  | .ok _ => for v in vs do
    let result ← match sampleEdge c v with
      | .ok x => pure x
      | .error e => ("!" ++ ·) <$> refusalEdge c v e
    IO.println (c.name ++ " " ++ renderValue v ++ " " ++ result)
`;
  for (const r of rows) {
    const { name, input, type, fields = '', state = '', ctor = '', init = '' } = r;
    const args = r.args.map((x) =>
      input === 'Field' ? '.native ' + x : '.uint ' + (input === u ? 255 : 65535) + ' ' + x,
    );
    const circuit =
      r.early === undefined
        ? `noctium_circuit in${name} where
  ${ctor ? '' : (r.private ? 'private' : 'public') + ' x : ' + types(input)}
end`
        : `private def program${name} : Noctium.Helpers.Program := {
  declarations := [{
    id := ⟨0, 0⟩, name := "choose", parameters := [⟨"x", .uint 255⟩],
    result := .scalar (.uint 255), body := [
      .branch (.eq (.ref "x") (.uint 255 ${r.early})) [.return (some (.uint 255 7))] [],
      .return (some (.binary .sub (.ref "x") (.uint 255 1)))]}]
  exports := [{name := "choose", target := ⟨0, 0⟩, inputs := [
    {name := "x", ty := .uint 255, visibility := .public}]}]
}
noctium_helper_circuit in${name} from program${name} entry "choose"`;
    const declaration = `
${circuit}
noctium_contract C${name} where
  ${fields}
  ${init}
  entry checkIt uses in${name} where
    ${r.lean}
  end
end
`;
    if (name === 'shadow') shadowSource = 'import Noctium.Compiler\nopen scoped Noctium\n' + declaration;
    else lean += declaration + `#eval runSamples C${name} [${args}]\n`;
    const src = `pragma language_version 0.30;
import CompactStandardLibrary;
${state}
${ctor}
export ${state ? '' : 'pure '}circuit checkIt(${ctor ? '' : 'x: ' + input}): ${type} { ${r.compact} }
`;
    const file = dir + '/' + name + '.compact',
      dest = dir + '/' + name;
    writeFileSync(file, src);
    const p = spawnSync(cc, ['--feature-ledger-10', '--skip-zk', file, dest], { encoding: 'utf8' });
    assert.equal(p.status, 0, p.stderr);
    const mod = await import(dest + '/contract/index.js');
    for (const x of r.args.map(BigInt)) {
      try {
        let result;
        if (!state) result = print(mod.pureCircuits.checkIt(x));
        else {
          const contract = new mod.Contract({});
          const initial = await contract.initialState(
            runtime.createConstructorContext(null, wallet),
            ...(ctor ? [x] : []),
          );
          const context = runtime.createCircuitContext({
            circuitId: 'checkIt',
            contractAddress: runtime.dummyContractAddress(),
            coinPublicKeyOrZswapState: wallet,
            contractState: initial.currentContractState,
            privateState: null,
          });
          const call = await contract.circuits.checkIt(context, ...(ctor ? [] : [x]));
          const ledger = mod.ledger(call.context.callContext.currentQueryContext.state);
          result =
            print(call.result) +
            '/' +
            (fields.startsWith('map')
              ? [...ledger.m]
                  .map(([k, v]) => k + '=' + v)
                  .sort()
                  .join(',')
              : print(ledger.saved ?? ledger.total));
        }
        if (name === 'shadow') assert.equal(result, String(x));
        else expected.push('C' + name + ' ' + x + ' ' + result);
      } catch (e) {
        const reason =
          refusals.get(e.message) ??
          (/^\w+\.compact line \d+ char \d+: cast from Field or Uint value to smaller Uint value failed: \d+ is greater than \d+$/.test(
            e.message,
          )
            ? 'scalar conversion exceeds unsigned bound'
            : undefined);
        if (!reason) throw e;
        expected.push('C' + name + ' ' + x + ' !' + reason);
      }
    }
  }
  writeFileSync(dir + '/Pairs.lean', lean);

  writeFileSync(dir + '/Shadow.lean', shadowSource);
  const shadow = spawnSync('lake', ['env', 'lean', dir + '/Shadow.lean'], { encoding: 'utf8' });
  assert.equal(shadow.status, 1, shadow.stderr);
  assert.deepEqual(
    shadow.stdout
      .split('\n')
      .filter((line) => line.includes('error:'))
      .map((line) => line.split('error: ')[1]),
    ["duplicate Noctium value 'x'"],
  );
  const output = execFileSync('lake', ['env', 'lean', dir + '/Pairs.lean'], { encoding: 'utf8' });
  const actual = output.split('\n').filter((line) => line.startsWith('C'));
  assert.equal(actual.length, 136);
  assert.deepEqual(actual, expected);
  console.log(
    rows.length +
      ' Compact/Noctium pairs (2 use a typed Noctium program instead of source), ' +
      actual.length +
      ' calls matched, shadow rejected by Noctium only',
  );
} finally {
  rmSync(dir, { recursive: true, force: true });
}
