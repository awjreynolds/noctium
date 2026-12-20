import assert from "node:assert/strict"
import {once} from "node:events"
import {pathToFileURL} from "node:url"

const [bindingPath] = process.argv.slice(2)
if (process.argv.length !== 3) throw Error("expected generated ConstructorPreflight.inspect.js")
const {schema} = await import(pathToFileURL(bindingPath).href)
const codecs = [schema.public, schema.private, schema.state, schema.result]

assert.deepEqual(codecs.map(codec => codec.names), [
  ["allowCall"], [], ["initialAmount", "spent"], ["amountResult"],
])
assert.deepEqual(Object.keys(schema.witnesses), [])

function invalid(codec, direction, value, description) {
  assert.throws(() => codec[direction](value), {code: "invalid_value"}, description)
}

for (const [index, codec] of codecs.entries()) {
  for (const direction of ["encode", "decode"]) {
    for (const raw of [null, undefined, [], true, ""]) {
      invalid(codec, direction, raw, `${index} ${direction} rejects a non-record`)
    }
  }
}

for (const direction of ["encode", "decode"]) {
  const amount = direction === "encode" ? 19n : "19"
  invalid(schema.public, direction, {}, `${direction} requires allowCall`)
  invalid(schema.public, direction, Object.create({allowCall: true}), `${direction} requires own allowCall`)
  invalid(schema.state, direction, {spent: false}, `${direction} requires initialAmount`)
  invalid(schema.state, direction, {initialAmount: amount}, `${direction} requires spent`)
  invalid(schema.result, direction, {}, `${direction} requires amountResult`)
  for (const raw of [0, 1, "false", "true", null]) {
    invalid(schema.public, direction, {allowCall: raw}, `${direction} requires boolean allowCall`)
    invalid(schema.state, direction, {initialAmount: amount, spent: raw}, `${direction} requires boolean spent`)
  }
}

for (const [codec, wrap] of [
  [schema.state, initialAmount => ({initialAmount, spent: false})],
  [schema.result, amountResult => ({amountResult})],
]) {
  for (const raw of [-1n, 65536n, 19, "19", null]) {
    invalid(codec, "encode", wrap(raw), `encode rejects ${typeof raw} ${raw}`)
  }
  for (const raw of ["-1", "65536", "00", "019", "+19", "19.0", "1e1", " 19", "19\n", "", 19, null]) {
    invalid(codec, "decode", wrap(raw), `decode rejects ${JSON.stringify(raw)}`)
  }
}

// SDK records project declared fields even when an application carries private metadata.
for (const [codec, value, wire] of [
  [schema.public, {allowCall: true}, {allowCall: true}],
  [schema.private, {}, {}],
  [schema.state, {initialAmount: 19n, spent: false}, {initialAmount: "19", spent: false}],
  [schema.result, {amountResult: 19n}, {amountResult: "19"}],
]) {
  assert.deepEqual(codec.encode({...value, unrelated: true}), wire)
  assert.deepEqual(codec.decode({...wire, unrelated: true}), value)
}

const batch = []
async function flush() {
  const output = batch.join("\n") + "\n"
  batch.length = 0
  if (!process.stdout.write(output)) await once(process.stdout, "drain")
}

for (let amount = 0n; amount < 65536n; amount++) {
  const decimal = String(amount)
  for (const allowCall of [false, true]) {
    for (const spent of [false, true]) {
      const inputs = [{allowCall}, {}, {initialAmount: amount, spent}, {amountResult: amount}]
      const frame = codecs.map((codec, index) => codec.encode(inputs[index]))
      const line = JSON.stringify(frame)
      const wire = JSON.parse(line)
      assert.deepEqual(wire, [{allowCall}, {}, {initialAmount: decimal, spent}, {amountResult: decimal}])
      assert.deepEqual(codecs.map((codec, index) => codec.decode(wire[index])), inputs)
      batch.push(line)
    }
  }
  if (batch.length >= 1024) await flush()
}
if (batch.length !== 0) await flush()
