import { test } from "node:test"
import assert from "node:assert/strict"
import { readFileSync } from "node:fs"
import { execFileSync } from "node:child_process"
const source = file => readFileSync(new URL("../" + file, import.meta.url), "utf8")

test("only deployment chooses replacement authority", () => {
  for (const file of ["Noctium/Cli.lean","scripts/project-report.ts","scripts/project-host.ts",
    "scripts/project-localnet.ts","docs/guide/localnet.md","docs/guide/audit.md","examples/README.md"]) {
    assert.doesNotMatch(source(file), /noctium authority|authority\.txt|\bauthority\(project|command === "authority"/,file)
  }
  assert.throws(() => execFileSync(process.execPath, ["scripts/project-report.ts","authority","--help"], {stdio:"pipe"}))
})

test("smoke inputs go through a pipe with an independent prompt", () => {
  const script = source("scripts/persistent-local-smoke.sh")
  assert.doesNotMatch(script,/<<|--seed/)
  assert.equal(script.split("\n").filter(line => /\| noctium (deploy|call) .*3<&0 <\/dev\/tty$/.test(line)).length,3)
})

test("project config, supervision and writer ownership have one location", () => {
  const design = source("docs/designs/persistent-local.md")
  for (const term of ["noctium.networks.json","One node serves all projects","~/.noctium/projects/","independent lock","deploy --new"]) assert.ok(design.includes(term), term)
  assert.doesNotMatch(design,/--network|--account/)
})

test("replacement carries current balances and still checks operation identity", () => {
  const staged = source("runtime/src/proof/staged_calls.rs")
  assert.doesNotMatch(staged,/state.balance [!=]= (expected|self.ready_state).balance/)
  assert.match(staged,/state.operations == expected.operations/)
  assert.match(source("runtime/src/proof.rs"),/let mut expected = current.state.clone\(\);\s*expected.operations = expected.operations.insert/)
})

test("audit reports a public revision without copying journal contents", async () => {
  const { deploymentEvidence } = await import("../scripts/project-report.ts")
  const pin = "a".repeat(64)
  const revision = {source:pin, bundle:pin, authority:{threshold:1,committee:[],counter:0},
    transaction:pin, block:{height:"21",hash:pin}}
  const deployment = {address:pin,revisions:[revision]}
  assert.equal(deploymentEvidence(deployment,pin).choice,"locked at counter 0")
  assert.throws(() => deploymentEvidence({...deployment,context:"sensitive"},pin))
  assert.throws(() => deploymentEvidence(deployment,"b".repeat(64)))
  assert.throws(() => deploymentEvidence({...deployment,revisions:[]},pin))
  assert.equal(deploymentEvidence(null,pin).choice,"missing")
})
