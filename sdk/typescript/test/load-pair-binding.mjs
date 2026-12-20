import assert from "node:assert/strict"
import { createHash } from "node:crypto"
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises"
import { join } from "node:path"
import { pathToFileURL } from "node:url"

// Import the checked bytes beside the verified root installation. Importing
// directly under compiled/ would give any nested installation priority.
export async function loadPairBinding(fixture, source, expectedDigest) {
  const bytes = await readFile(source)
  assert.equal(createHash("sha256").update(bytes).digest("hex"), expectedDigest,
    "unexpected generated pair client")
  const scratch = await mkdtemp(join(fixture, ".pair-bindings-"))
  try {
    const path = join(scratch, "claim.ts")
    await writeFile(path, bytes, { flag: "wx", mode: 0o600 })
    return await import(pathToFileURL(path))
  } finally {
    await rm(scratch, { recursive: true, force: true })
  }
}
