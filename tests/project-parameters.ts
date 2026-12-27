import assert from "node:assert/strict"
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { join } from "node:path"
import { parameters } from "../scripts/project-localnet.ts"

mkdirSync("build/experiments", { recursive: true })
const source = mkdtempSync("build/experiments/parameters-")
try {
  const name = "bls_midnight_2p9"
  const url = "https://srs.midnight.network/midnight-srs-2p9"
  const pins = { parameters: { [name]: { size: 98692, url, sha256: "0".repeat(64) } } }
  const check = () => parameters(pins, 9, join(source, "copy"), source)
  assert.throws(check, error => error.message === "missing " + name +
    " (98692 bytes), run curl -fL --create-dirs -o '" + join(source, name) + "' '" + url + "'")
  writeFileSync(join(source, name), Buffer.alloc(98692))
  assert.throws(check, /parameter digest mismatch for bls_midnight_2p9/)
  console.log("PASS missing parameter command, byte size and same-size substitution")
} finally { rmSync(source, { recursive: true, force: true }) }
