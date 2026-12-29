import assert from "node:assert/strict"
import {readFileSync, readdirSync} from "node:fs"
import {test} from "node:test"

// Every host maps the rows of one table. This compares the table with the runtime's own lists, so an outcome
// that the runtime gains, or that the table forgot, fails here until each host has an answer for it.
const read = path => readFileSync(new URL("../../../" + path, import.meta.url), "utf8")
const {stepErrors, observedPhases} = JSON.parse(read("sdk/bridge/refusals.json"))

function variants(source, name) {
  const bodies = [...source.matchAll(new RegExp(`^pub enum ${name} \\{\\n(.*?)^\\}`, "gms"))]
  assert.equal(bodies.length, 1, `expected one enum ${name}`)
  const names = bodies[0][1].split("\n").map(line => line.trim())
    .filter(line => line && !line.startsWith("//") && !line.startsWith("#["))
  // A variant with data would have another spelling in the status JSON.
  for (const line of names) assert.match(line, /^[A-Z][A-Za-z]*,$/, `unexpected line in enum ${name}`)
  return names.map(line => line.slice(0, -1)).sort()
}

const client = read("runtime/src/client_error.rs")
const nativeClient = read("runtime/src/native_client/driver.rs")
const errors = variants(client, "Error")
const phases = variants(read("runtime/src/lifecycle.rs"), "Phase")
const distinct = values => [...new Set(values)].sort()

test("contract recovery exports only the checkpoint-checked call entrypoint", () => {
  const modules = readdirSync(new URL("../../../runtime/src/native_ffi/", import.meta.url), {recursive: true})
    .filter(name => name.endsWith(".rs")).map(name => "runtime/src/native_ffi/" + name)
  const native = ["runtime/src/native_ffi.rs", ...modules].map(read).join("\n")
  for (const source of [read("runtime/include/noctium_native.h"), native]) {
    assert.doesNotMatch(source, /\bnoctium_native_contract_call_recover\s*\(/)
    assert.match(source, /\bnoctium_native_contract_call_recover_checked\s*\(/)
  }
})

test("the shared table has every error code of the runtime and no other", () => {
  assert.ok(client.includes('write!(f, "noctium_client_{self:?}")'), "the runtime spells its codes in another way")
  assert.deepEqual(distinct(stepErrors.map(({error}) => error).filter(error => error !== "Rejected")),
    errors.map(name => "noctium_client_" + name))
})

test("the shared table has every phase of the runtime and no other", () => {
  assert.ok(nativeClient.includes('status["phase"] = json!(format!("{:?}", attempt.phase()'),
    "the runtime spells its phases in another way")
  assert.deepEqual(distinct(observedPhases.filter(row => row.durableAcknowledged).map(({phase}) => phase)), phases)
})

test("a phase that ends an attempt ends it only once the journal holds it", () => {
  for (const {phase, refusal} of observedPhases.filter(row => row.durableAcknowledged && row.refusal))
    assert.deepEqual(observedPhases.filter(row => row.phase === phase && !row.durableAcknowledged)
      .map(row => row.refusal), [null], `${phase} without an acknowledged record must not read as ${refusal}`)
})

test("each host's guide tells the application what to do for every refusal", () => {
  const refusals = distinct([...stepErrors, ...observedPhases].flatMap(({refusal}) => refusal ?? []))
  const swift = code => code.replaceAll(/_(.)/g, (_, letter) => letter.toUpperCase())
  const kotlin = code => swift("_" + code)
  const guides = [
    ["sdk/typescript/README.md", code => `\n| \`${code}\` | `],
    ["docs/development/swift-witness-sdk.md", code => `\n- \`${swift(code)}\`: `],
    ["docs/development/android-witness-sdk.md", code => `\n- \`${kotlin(code)}\`: `]
  ]
  for (const [path, entry] of guides)
    for (const code of refusals) assert.ok(read(path).includes(entry(code)), `${path} has no entry for ${code}`)
  // C and C++ hosts read the codes and phases themselves. No attempt that a host can see is still open.
  const abi = "docs/development/native-client-abi.md"
  const rows = read(abi).split("\n").filter(line => line.startsWith("| `")).map(line => line.split("|")[1])
  const listed = [...stepErrors.filter(({refusal}) => refusal).map(({error}) => error), ...phases.filter(name => name !== "Open")]
  for (const name of listed) assert.ok(rows.some(row => row.includes("`" + name + "`")), `${abi} has no entry for ${name}`)
})
