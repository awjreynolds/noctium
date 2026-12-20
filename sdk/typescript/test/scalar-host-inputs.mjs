import assert from "node:assert/strict"
import {createHash} from "node:crypto"
import {readFile} from "node:fs/promises"
import {pathToFileURL} from "node:url"

const file = process.argv[2]
assert.equal(createHash("sha256").update(await readFile(file)).digest("hex"),
  "3cb85a333b7cf82d4fd27535d506b40fb52ef795772fcc2d9aa115983b57049d")
const {binding, client} = await import(pathToFileURL(file))
const host = {binding, sdkVersion: 1, abiVersion: 1, witnessProtocolVersion: 2, capabilities: ["prove"]}
const lookup = {operation: "noctium.lookup.v1", capability: "lookup"}
const cache = {operation: "private_state.read.v1", capability: "private"}
const prover = run => client(host, ["prove"], {prove: run})
const fixture = (x, seed) => ({
  public: {expected: x, seed: -1n}, private: {seed, expected: 777n},
  witnesses: {
    cache(args) { assert.deepEqual(args, {}); return 1n },
    lookup(args) { assert.deepEqual(args, {seed}); return x },
    spare: null
  }
})
for (let x = 0n; x < 256n; x++) {
  const seed = 255n - x
  const run = prover(async call => {
    assert.deepEqual(call.public, {expected: String(x)})
    assert.deepEqual(call.private, {seed: String(seed)})
    for (const name of ["cache", "cache", "lookup", "cache", "lookup"]) {
      const args = {seed: String(seed), spare: {}}
      assert.equal(await call.respond(name, args, name === "cache" ? cache : lookup),
        name === "cache" ? "1" : String(x))
    }
    return {result: null}
  })
  await run.prove(fixture(x, seed))
}
const raw = fixture(14n, 7n)
const prepare = prover(assert.fail)
for (const bad of [
  {public: null}, {public: Object.create({expected: 14n})}, {public: {expected: "14"}},
  {private: {seed: -1n}}, {private: {seed: 256n}}, {private: {seed: 7}},
  {witnesses: {cache: raw.witnesses.cache}}, {witnesses: Object.create(raw.witnesses)}
]) await assert.rejects(prepare.prove({...raw, ...bad}), {code: "invalid_value"})
for (const [name, args, request, code] of [
  ["cache", null, cache, "invalid_value"], ["lookup", {seed: "07"}, lookup, "invalid_value"],
  ["lookup", {seed: "256"}, lookup, "invalid_value"], ["lookup", {seed: 7n}, lookup, "invalid_value"],
  ["lookup", Object.create({seed: "7"}), lookup, "invalid_value"],
  ["lookup", {seed: "7"}, cache, "invalid_reply"], ["other", {}, cache, "invalid_reply"]
]) await assert.rejects(prover(call => call.respond(name, args, request)).prove(raw), {code})
for (const result of [256n, -1n, "14", 14])
  await assert.rejects(prover(call => call.respond("lookup", {seed: "7"}, lookup))
    .prove({...raw, witnesses: {...raw.witnesses, lookup: () => result}}), {code: "invalid_value"})
console.log("Generated TypeScript binding accepted 256 calls and rejected 19 malformed host values or dispatches.")
