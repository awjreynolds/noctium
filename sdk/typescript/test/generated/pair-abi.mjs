import assert from "node:assert/strict"
import {writeFileSync} from "node:fs"
import {protocolVersions} from "@noctium/sdk"
import * as callArguments from "./TypedWitness.PairCallArguments.claim.js"
import * as witness from "./TypedWitness.PairWitness.claim.js"

const pairCodecs = [callArguments, witness].flatMap(({schema}) => [
  [schema.private, pair => ({request: pair})],
  [schema.witnesses.pair.args, pair => ({request: pair})],
  [schema.witnesses.pair.reply, pair => pair],
])
const amountCodecs = [
  [callArguments.schema.public, "expected"],
  [witness.schema.public, "expected"],
  [callArguments.schema.result, "amount"],
]

function roundTrip(codec, input, wire) {
  assert.deepEqual(codec.encode(input), wire)
  assert.deepEqual(codec.decode(wire), input)
}

function invalid(action) {
  assert.throws(action, {code: "invalid_value"})
}

const invalidIntegers = [-1n, 256n, 7, "7"]
const invalidDecimals = ["-1", "256", "07", "7.0", "+7", " 7", 7, null]
const reply = callArguments.schema.witnesses.pair.reply.encode({amount: 7n, okay: true})
const [amountField, okayField] = reply.fields
const withAmount = value => ({...reply, fields: [{...amountField, value}, okayField]})
const withOkay = value => ({...reply, fields: [amountField, {...okayField, value}]})
const invalidWire = [
  null,
  {...reply, kind: "record"},
  {...reply, id: "Other"},
  {...reply, fields: [okayField, amountField]},
  {...reply, fields: [{...amountField, name: "value"}, okayField]},
  {...reply, fields: [amountField, {...okayField, name: "amount"}]},
  {...reply, fields: [amountField]},
  {...reply, fields: [...reply.fields, okayField]},
  {...reply, fields: {amount: amountField, okay: okayField}},
  withAmount({...amountField.value, kind: "native"}),
  withAmount({...amountField.value, maximum: "256"}),
  withOkay({...okayField.value, kind: "boolean"}),
  withOkay({...okayField.value, value: 1}),
  withOkay({...okayField.value, value: "true"}),
  ...invalidDecimals.map(value => withAmount({...amountField.value, value})),
]
const invalidPairs = [
  null,
  {amount: 7n},
  {okay: true},
  {amount: 7n, okay: 1},
  {amount: 7n, okay: "true"},
  ...invalidIntegers.map(amount => ({amount, okay: true})),
]
for (const [codec, wrap] of pairCodecs) {
  for (const value of invalidWire) invalid(() => codec.decode(wrap(value)))
  for (const value of invalidPairs) invalid(() => codec.encode(wrap(value)))
}

roundTrip(witness.schema.result, undefined, null)
invalid(() => witness.schema.result.decode({amount: "7"}))
for (const [codec, name] of amountCodecs) {
  invalid(() => codec.decode({}))
  for (const value of invalidDecimals) invalid(() => codec.decode({[name]: value}))
  for (const value of invalidIntegers) invalid(() => codec.encode({[name]: value}))
}

const rows = []
for (let amount = 0; amount <= 255; amount++) {
  const integer = BigInt(amount)
  for (const [codec, name] of amountCodecs) {
    roundTrip(codec, {[name]: integer}, {[name]: String(amount)})
  }
  for (const okay of [false, true]) {
    const pair = {amount: integer, okay}
    const wire = callArguments.schema.witnesses.pair.reply.encode(pair)
    for (const [codec, wrap] of pairCodecs) roundTrip(codec, wrap(pair), wrap(wire))
    rows.push(JSON.stringify({amount, okay, wire}))
  }
}

const original = {amount: 7n, okay: true}
const crossed = {amount: 13n, okay: false}
const invocation = {operation: "noctium.pair.v1", capability: "pair", requestId: "p", attemptId: "a"}
const capabilities = ["prove"]
const invalidReply = {code: "invalid_reply"}
for (const [{schema, binding, client}, resultWire, result] of [
  [callArguments, {amount: "7"}, {amount: 7n}],
  [witness, null, undefined],
]) {
  const observed = []
  const host = {...protocolVersions, binding, capabilities}
  const generated = client(host, capabilities, {
    async prove(call) {
      assert.deepEqual(call.public, {expected: "7"})
      assert.deepEqual(call.private, {request: reply})
      const args = schema.witnesses.pair.args.encode({request: crossed})
      await assert.rejects(async () => call.respond("other", args, invocation), invalidReply)
      await assert.rejects(async () => call.respond("pair", args, {...invocation, operation: "other"}), invalidReply)
      await assert.rejects(async () => call.respond("pair", args, {...invocation, capability: "other"}), invalidReply)
      assert.deepEqual(observed, [])
      assert.deepEqual(await call.respond("pair", args, invocation), reply)
      assert.deepEqual(observed, [crossed])
      return {result: resultWire, intentSha256: "9".repeat(64), publicIntent: new Uint8Array()}
    },
  })
  const proved = await generated.prove({
    public: {expected: 7n},
    private: {request: original},
    witnesses: {
      async pair({request}) {
        observed.push(request)
        return original
      },
    },
  })
  assert.deepEqual(proved.result, result)
}

if (process.argv[2] !== undefined) {
  writeFileSync(process.argv[2], JSON.stringify(invalidWire) + "\n", {flag: "wx"})
}
process.stdout.write(rows.join("\n") + "\n")
