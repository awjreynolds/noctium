import assert from "node:assert/strict"
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { join } from "node:path"
import { compile } from "../scripts/project-build.ts"
import { scratch } from "../scripts/project-host.ts"

mkdirSync(scratch, { recursive: true })
const work = mkdtempSync(join(scratch, "compile-"))
try {
  const source = readFileSync("docs/guide/calls.md", "utf8").split("```lean\n")[1].split("```")[0]
  writeFileSync(join(work, "Contract.lean"), source)
  await assert.rejects(compile(work, work), /localnet expects one contract, found Registry, Token/)
  console.log("PASS compiled the snapshot and rejected two contracts before node setup")
} finally {
  rmSync(work, { recursive: true, force: true })
}
