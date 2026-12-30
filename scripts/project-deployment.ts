import type { Bundles } from "../sdk/node/project.mjs"

export const missing = "missing"
function fail(message: string): never { throw new Error(message) }

type Revision = {
  source: string, bundle: string, transaction: string, block: {height: string, hash: string},
  authority: {threshold: number, counter: number, committee: string[]}
}

export function deploymentEvidence(record: {address: string, revisions: Revision[]} | null, source: string, equalSource?: string | null, packing = false) {
  if (record === null) return { choice: missing }
  const exact = (value: object, keys: string) => value && Object.keys(value).sort().join(" ") === keys
  const hash = (value: string) => typeof value === "string" && /^[0-9a-f]{64}$/.test(value)
  if (!exact(record, "address revisions") || !hash(record.address) ||
      !Array.isArray(record.revisions) || !record.revisions.length) fail("invalid deployment record")
  for (const [index, row] of record.revisions.entries()) {
    if (!exact(row, "authority block bundle source transaction") || !hash(row.bundle) || !hash(row.source) ||
        !hash(row.transaction) || !exact(row.block, "hash height") || !hash(row.block.hash) ||
        typeof row.block.height !== "string" || !/^[1-9][0-9]{0,19}$/.test(row.block.height) ||
        BigInt(row.block.height) >= 1n << 64n || !exact(row.authority, "committee counter threshold"))
      fail("invalid deployment revision")
    const {threshold, counter, committee} = row.authority
    if (!Number.isSafeInteger(threshold) || threshold < 1 || !Array.isArray(committee) ||
        threshold > Math.max(1, committee.length) || counter !== index ||
        new Set(committee).size !== committee.length || committee.some(key => typeof key !== "string" ||
          !/^(schnorr:|ecdsa:0[23])[0-9a-f]{64}$/.test(key))) fail("invalid deployment authority")
  }
  const latest = record.revisions.at(-1)!
  if (latest.source !== source && equalSource !== source) fail("Deployment source differs. " + (packing ?
    "Make the pack from the unedited contract, or upgrade first." : "Use deploy --new for a fresh deployment."))
  const {threshold, counter, committee} = latest.authority
  return { choice: committee.length ? threshold + " of " + committee.length + " keys at counter " + counter :
    "locked at counter " + counter, deployment: record, ...(latest.source !== source && { equalSource }) }
}

type Compare = (bundles: Bundles) => string | null

export async function comparedSource(compare: Compare, build: () => Promise<Bundles>) {
  const known = compare([])
  if (known) return known
  try { return compare(await build()) } catch { return null }
}

export async function answeredSource(ask: (bundles: Bundles) => { equal?: string | null, refusal?: string }, build: () => Promise<Bundles>) {
  let refusal: string | undefined
  const equal = await comparedSource(bundles => {
    const answer = ask(bundles)
    refusal = answer.refusal
    return answer.equal ?? null
  }, build)
  if (refusal) fail(refusal)
  return equal
}
