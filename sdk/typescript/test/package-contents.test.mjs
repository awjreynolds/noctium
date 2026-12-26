import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
import {test} from "node:test"
import {posix} from "node:path"
import {packageFiles, refuseFaultSwitch} from "../pack-files.mjs"

const repo = new URL("../../../", import.meta.url)
const read = source => readFileSync(new URL(source, repo))
// Built into the staging directory by sdk/node/build.sh and sdk/web/package.sh.
const built = ["node/noctium_node.node", "web/noctium_witness.js", "web/noctium_witness_bg.wasm", "web/noctium_witness.d.ts"]

test("no published source file carries a fault-injection switch", () => {
  for (const [source] of packageFiles) assert.doesNotThrow(() => refuseFaultSwitch(source, read(source)))
  for (const text of ["dropSubmitAcknowledgement = false", "resolveWithDroppedSubmitAcknowledgement(pending)",
    "noctium_test_discard_submit_reply", "lostAck: true", "injectFault"])
    assert.throws(() => refuseFaultSwitch("changed.mjs", Buffer.from(text)), /fault injection switch/)
})

test("the package lists each file once and takes none from a test directory", () => {
  const targets = packageFiles.map(([, target]) => target)
  assert.equal(new Set(targets).size, targets.length)
  for (const [source, target] of packageFiles)
    assert.doesNotMatch(source + "\n" + target, /(^|\/)(tests?|fixtures?|experiments)(\/|$)|\.test\./m)
})

test("every relative import of a published module is also published", () => {
  const shipped = new Set([...built, ...packageFiles.map(([, target]) => target)])
  let imports = 0
  for (const [source, target] of packageFiles) {
    if (!/\.m?js$/.test(target)) continue
    for (const [, path] of read(source).toString().matchAll(/(?:from|import|new URL\()\s*\(?["'](\.[^"']+)["']/g)) {
      const resolved = posix.join(posix.dirname(target), path)
      assert.ok(shipped.has(resolved), target + " imports unpublished " + resolved)
      imports++
    }
  }
  assert.ok(imports > 5)
})
