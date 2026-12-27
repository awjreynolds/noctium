import assert from "node:assert/strict"
import { createHash } from "node:crypto"
import { mkdirSync, mkdtempSync, readdirSync, rmSync, writeFileSync } from "node:fs"
import { join } from "node:path"
import { operationSizes, parameters } from "../scripts/project-localnet.ts"

mkdirSync("build/experiments", { recursive: true })
const source = mkdtempSync("build/experiments/parameters-")
try {
  const name = "bls_midnight_2p9"
  const url = "https://srs.midnight.network/midnight-srs-2p9"
  const pins = { parameters: { [name]: { size: 98692, url, sha256: "0".repeat(64) } } }
  const check = () => parameters(pins, [9], join(source, "copy"), source)
  assert.throws(check, error => error.message === "missing " + name +
    " (98692 bytes), run curl -fL --create-dirs -o '" + join(source, name) + "' '" + url + "'")
  writeFileSync(join(source, name), Buffer.alloc(98692))
  assert.throws(check, /parameter digest mismatch for bls_midnight_2p9/)
  console.log("PASS missing parameter command, byte size and same-size substitution")
  const pinned = {}
  const selected = [name, "bls_midnight_2p10", "bls_midnight_2p12"]
  for (const file of [...selected, "bls_midnight_2p11"]) {
    writeFileSync(join(source, file), file)
    pinned[file] = { size: file.length, sha256: createHash("sha256").update(file).digest("hex") }
  }
  const operations = ["pay", "mint"].map(name => ({ label: "Cash." + name, entry: { name } }))
  const costs = [{ operation: "Cash.mint", k: 10, rows: 700 }, { operation: "Cash.pay", k: 9, rows: 80 }]
  const checkSizes = values => operationSizes(operations, values, { parameters: pinned })
  assert.deepEqual(checkSizes(costs), new Map([["pay", { k: 9, rows: 80 }], ["mint", { k: 10, rows: 700 }]]))
  for (const invalid of [[costs[1]], [...costs, costs[1]], [costs[1], { ...costs[0], k: 14 }],
    [costs[1], { ...costs[0], operation: "Other.mint" }]])
    assert.throws(() => checkSizes(invalid), /missing localnet operation cost|unknown operation or proving parameters/)
  parameters({ parameters: pinned }, [10, 9, 9], join(source, "copy"), source)
  assert.deepEqual(readdirSync(join(source, "copy")).sort(), selected.sort())
  console.log("PASS distinct proving parameters for every operation and DUST")
} finally { rmSync(source, { recursive: true, force: true }) }
