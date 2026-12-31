import assert from "node:assert/strict"
import {execFileSync} from "node:child_process"
import {mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, symlinkSync, writeFileSync} from "node:fs"
import {join, resolve} from "node:path"
import {pathToFileURL} from "node:url"
import {CONTRACTS} from "../../../tests/compact/usual/contracts.mjs"
import {compileTwin} from "../../../tests/compact/usual/compact-side.mjs"

const root = resolve(import.meta.dirname, "../../..")
const sdk = join(root, "sdk/typescript")
const [compiler, runtimePath] = process.argv.slice(2)
const runtime = resolve(runtimePath)
assert.match(execFileSync(compiler, ["--version"], {encoding: "utf8"}), /^0\.38\.0 \(d542da7d7/)
const pkg = JSON.parse(readFileSync(join(runtime, "package.json"), "utf8"))
assert.equal(pkg.name, "@midnightntwrk/compact-runtime-v2")
assert.equal(pkg.version, "0.23.0")
const experiments = join(root, "build/experiments")
mkdirSync(experiments, {recursive: true})
const work = mkdtempSync(join(experiments, "collection-client-"))
const wallet = "00".repeat(32)
const argument = x => typeof x === "string" ? new Uint8Array(Buffer.from(x, "hex")) : x
const args = (types, inputs) => Object.keys(types).map(k => argument(inputs[k]))
const zero = new Uint8Array(32)

function matrix() {
  const types = [
    ["F", "Native", "Field", "7 as Field", 8n],
    ["U", "UInt 64", "Uint<64>", "18446744073709551615", 8n],
    ["B", "Bool", "Boolean", "true", false],
    ["X", "Bytes32", "Bytes<32>", 'pad(32, "ab")', zero]
  ]
  const lean = [], compact = [], updates = [], missing = {}
  for (const [k, key, kt, kv, absent] of types) {
    for (const [v, value, vt, vv] of types) {
      const name = "map" + k + v
      lean.push(`map ${name} : ${key} => ${value}`)
      compact.push(`export ledger ${name}: Map<${kt}, ${vt}>;`)
      updates.push(`${name}.insert(${kv}, ${vv});`)
      missing[name] = absent
    }
    missing["set" + k] = absent
    lean.push(`set set${k} : ${key}`, `list list${k} : ${key}`)
    compact.push(`export ledger set${k}: Set<${kt}>;`, `export ledger list${k}: List<${kt}>;`)
    for (const item of [kv, kv, `default<${kt}>`]) {
      updates.push(`set${k}.insert(${item});`, `list${k}.pushFront(${item});`)
    }
  }
  lean.push("tree pairs : struct Key { active : Bool epoch : UInt 16 } => struct Entry { amount : Native ok : Bool }",
    "list history : struct Event { id : Native live : Bool }", "set people : struct Person { id : Native }",
    "tree counters : UInt 8 => UInt 8 => Counter")
  compact.push("export ledger pairs: Map<Key, Entry>;", "export ledger history: List<Event>;",
    "export ledger people: Set<Person>;", "export ledger counters: Map<Uint<8>, Map<Uint<8>, Counter>>;")
  missing.people = {id: 99n}
  missing.pairs = {active: false, epoch: 99n}
  updates.push("mapFB.insert(0 as Field, false);", "mapFB.insert(2 as Field, true);",
    "pairs.insert(Key {active: true, epoch: 2500}, Entry {amount: 900 as Field, ok: false});",
    "history.pushFront(Event {id: 7 as Field, live: true});", "people.insert(Person {id: 8 as Field});",
    "counters.insertDefault(7);", "counters.lookup(7).insertDefault(8);", "counters.lookup(7).lookup(8).increment(5);")
  const noctium = join(work, "Collections.lean")
  writeFileSync(noctium, `import Noctium
open scoped Noctium
noctium_circuit inspectInputs where
end
noctium_contract Collections where
  ${lean.join("\n  ")}
  entry inspect uses inspectInputs where
    size setF as count
    return total : UInt 64 := count
  end
end
`)
  const source = join(work, "Collections.compact")
  writeFileSync(source, `pragma language_version 0.30;
import CompactStandardLibrary;
struct Key { active: Boolean; epoch: Uint<16>; }
struct Entry { amount: Field; ok: Boolean; }
struct Event { id: Field; live: Boolean; }
struct Person { id: Field; }
${compact.join("\n")}
export circuit fill(): [] {
  ${updates.join("\n  ")}
}
`)
  return {name: "Collections", noctium, source, missing, constructor: {types: {}, good: {}},
    entries: {fill: {types: {}, before: [], inputs: {}}}}
}

function compareMap(actual, expected, absent) {
  assert.equal(actual.size(), expected.size())
  assert.equal(actual.member(absent), expected.member(absent))
  assert.equal(actual.get(absent), undefined)
  assert.throws(() => expected.lookup(absent), {message: "Error: expected a cell, received null"})
  assert.throws(() => actual.lookup(absent), {message: "Error: expected a cell, received null"})
  for (const [key, value] of expected) {
    assert.equal(actual.member(key), expected.member(key))
    assert.deepEqual(actual.get(key), value)
    assert.deepEqual(actual.lookup(key), expected.lookup(key))
    if (value instanceof Uint8Array) {
      actual.lookup(key).fill(99)
      assert.deepEqual(actual.lookup(key), value)
    }
  }
}

function compare(actual, expected, missing) {
  assert.deepEqual(Object.keys(actual), Object.keys(expected))
  for (const [name, field] of Object.entries(expected)) {
    const got = actual[name]
    if (!field?.isEmpty) {
      assert.deepEqual(got, field, name)
      continue
    }
    assert.equal(got.isEmpty(), field.isEmpty(), name)
    if (name === "counters") {
      assert.equal(got.size(), field.size())
      assert.equal(got[Symbol.iterator], undefined)
      assert.equal(got.member(7n), field.member(7n))
      if (field.member(7n)) assert.equal(got.lookup(7n).lookup(8n).read(), field.lookup(7n).lookup(8n).read())
      assert.throws(() => got.lookup(9n), {message: "Map value undefined for 9"})
      continue
    }
    assert.deepEqual([...got], [...field], name)
    if (field.lookup) compareMap(got, field, missing[name])
    else if (field.head) {
      assert.equal(got.length(), field.length())
      assert.deepEqual(got.head(), field.head())
    } else {
      assert.equal(got.size(), field.size())
      assert.equal(got.member(missing[name]), field.member(missing[name]))
      for (const item of field) assert.equal(got.member(item), field.member(item))
    }
    const first = [...got][0]
    if (first instanceof Uint8Array) first.fill(99)
    if (first?.[0] instanceof Uint8Array) first[0].fill(99)
    assert.deepEqual([...got], [...field], name)
  }
}

function damaged(runtime, state, client) {
  const {ContractState, ChargedState, StateValue} = runtime
  const bytes = state.serialize()
  const refuse = raw => assert.throws(() => client.ledger(runtime, raw), {code: "invalid_reply"})
  refuse(bytes.slice(0, -1))
  refuse(new Uint8Array([...bytes, 0]))
  const bad = ContractState.deserialize(bytes)
  const slots = bad.data.state.asArray()
  const array = items => items.reduce((a, s) => a.arrayPush(s), StateValue.newArray())
  function reject(items) {
    bad.data = new ChargedState(array(items))
    refuse(bad.serialize())
  }
  reject(slots.with(-1, StateValue.newNull()))
  if (slots.length === 1) {
    const balances = slots[0].asMap()
    const [key] = balances.keys()
    const value = balances.get(key).asCell()
    value.alignment[0].value.length = 8
    reject([StateValue.newMap(balances.insert(key, StateValue.newCell(value)))])
  }
  if (slots[0].type() === "array") {
    const first = slots[0].asArray()
    const list = first[5].asArray()
    const count = list[2].asCell()
    count.value = [Uint8Array.of(2)]
    const wrongLength = array(list.with(2, StateValue.newCell(count)))
    reject(slots.with(0, array(first.with(5, wrongLength))))
  }
}

async function check(contract, client) {
  const {name, constructor, entries} = contract
  const missing = contract.missing ?? {balances: name === "Mine" ? zero : 9n, credits: zero, votes: zero}
  const source = contract.source ?? join(root, "tests/compact/usual", (contract.twin ?? name) + ".compact")
  const twin = await compileTwin({compiler, runtime}, source, join(work, name, "compact"))
  const rt = twin.runtime
  const instance = new twin.generated.Contract({})
  const {currentContractState: state} = await instance.initialState(
    rt.createConstructorContext(null, wallet), ...args(constructor.types, constructor.good))
  function read() {
    const raw = state.serialize()
    const expected = twin.generated.ledger(rt.ContractState.deserialize(raw).data)
    const actual = client.ledger(rt, raw)
    compare(actual, expected, missing)
    if (name === "Collections") {
      for (const [map, bad] of [["mapUU", 1n << 64n], ["mapUB", -1n], ["mapBF", 0n],
        ["mapXF", new Uint8Array(31)], ["mapFU", 7]]) {
        assert.throws(() => expected[map].member(bad), /type error: member argument 1/)
        assert.throws(() => actual[map].member(bad), {code: "invalid_value"})
      }
      assert.throws(() => actual.mapFF.member(), {code: "invalid_value"})
      assert.throws(() => actual.mapFF.lookup(7n, 2n), {code: "invalid_value"})
      assert.throws(() => actual.listF.head(0), {code: "invalid_value"})
    }
    return {actual, expected}
  }
  const start = read()
  damaged(rt, state, client)
  const [entry, first] = Object.entries(entries)[0]
  for (const step of [...first.before, {entry, ...first}]) {
    const context = rt.createCircuitContext({circuitId: step.entry, contractAddress: rt.dummyContractAddress(),
      coinPublicKeyOrZswapState: wallet, contractState: state.data, privateState: null, time: step.time})
    const result = await instance.circuits[step.entry](context, ...args(entries[step.entry].types, step.inputs))
    state.data = result.context.callContext.currentQueryContext.state
    read()
  }
  damaged(rt, state, client)
  compare(start.actual, start.expected, missing)
  console.log("matched snapshots", name)
}

function emit(contract) {
  const out = join(work, contract.name, "noctium")
  execFileSync(join(root, ".lake/build/bin/noctium"),
    ["compile", contract.noctium, "--bindings", "typescript", "--output", out], {cwd: root})
  const dir = join(out, "bindings/typescript")
  const files = readdirSync(dir).filter(file => file.endsWith(".ts"))
  assert.ok(files.length)
  return files.map(file => join(dir, file))
}

try {
  for (const [name, path] of [["@midnightntwrk/compact-runtime-v2", runtime], ["@noctium/sdk", sdk]]) {
    mkdirSync(join(work, "node_modules", name.split("/")[0]), {recursive: true})
    symlinkSync(path, join(work, "node_modules", name))
  }
  writeFileSync(join(work, "package.json"), '{"type":"module"}')
  const contracts = [...CONTRACTS, matrix()]
  const files = contracts.map(emit)
  writeFileSync(join(work, "usage.ts"), `import * as rt from "@midnightntwrk/compact-runtime-v2"
import {client} from "./Collections/noctium/bindings/typescript/Collections.inspect.js"
export function inspect(bytes: Uint8Array) {
  const view = client.ledger(rt, bytes)
  const flag: boolean | undefined = view.mapFB.get(1n)
  const found: bigint = view.mapXU.lookup(new Uint8Array(32))
  const first: Uint8Array = view.listX.head().value
  return [flag, found, first, view.setB.member(false)]
}
`)
  execFileSync(join(sdk, "node_modules/.bin/tsc"), ["--module", "NodeNext", "--target", "ES2022",
    "--strict", "--skipLibCheck", "usage.ts", ...files.flat()], {cwd: work, stdio: "inherit"})
  for (const [i, contract] of contracts.entries()) {
    const {client} = await import(pathToFileURL(files[i][0].replace(/\.ts$/, ".js")).href)
    await check(contract, client)
  }
} finally {
  rmSync(work, {recursive: true, force: true})
}
