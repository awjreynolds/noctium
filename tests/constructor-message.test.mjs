import { test } from "node:test"
import assert from "node:assert/strict"
import { mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { join } from "node:path"
import { spawnSync } from "node:child_process"

mkdirSync("build/experiments", { recursive: true })

test("a changed constructor message leaves the build equal, because the constructor ran once at the deployment", () => {
  const work = mkdtempSync("build/experiments/constructor-message-")
  const contract = readFileSync("examples/Escrow/Contract.lean", "utf8")
  const files = (name, from, to) => {
    const text = contract.replace(from, to)
    assert.equal(text === contract, from === to)
    const file = join(work, "Contract.lean"), output = join(work, name)
    writeFileSync(file, text)
    const built = spawnSync(".lake/build/bin/noctium", ["compile", file, "--target",
      "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json", "--emit", "ledger", "--output", output], { encoding: "utf8" })
    assert.equal(built.status, 0, built.error?.message ?? built.stderr)
    return Object.fromEntries(readdirSync(output, { recursive: true, withFileTypes: true }).filter(entry => entry.isFile())
      .map(entry => join(entry.parentPath, entry.name))
      .map(path => [path.slice(output.length), readFileSync(path, "utf8")]))
  }
  try {
    const deployed = files("deployed", "", "")
    assert.deepEqual(files("constructor", '"buyer is seller"', '"buyer equals seller"'), deployed)
    assert.notDeepEqual(files("entry", '"wrong releaser"', '"other releaser"'), deployed)
  } finally { rmSync(work, { recursive: true }) }
})
