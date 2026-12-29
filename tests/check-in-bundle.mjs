import assert from "node:assert/strict"
import { mkdtempSync, rmSync } from "node:fs"
import { join } from "node:path"
import { fileURLToPath } from "node:url"
import { assemble, compile } from "../scripts/project-build.ts"
import { scratch } from "../scripts/project-host.ts"

const project = fileURLToPath(new URL("../examples/CheckIn/", import.meta.url))
const work = mkdtempSync(join(scratch, "check-in-bundle-"))
try {
  const compiled = await compile(project, work)
  assert.equal(compiled.name, "CheckIn")
  assert.deepEqual(compiled.operations.map(operation => operation.entry.name), ["arrive"])
  assert.equal(assemble(work, compiled).length, 1)
  console.log("PASS CheckIn.arrive project bundle")
} finally { rmSync(work, { recursive: true, force: true }) }
