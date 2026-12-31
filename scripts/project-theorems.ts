import { missing } from "./project-deployment.ts"

export function reportText(value: string) {
  return value.replace(/[\p{Cc}\p{Cf}\p{Zl}\p{Zp}]/gu, ch => "\\u{" + ch.codePointAt(0)!.toString(16) + "}")
}

export function printLine(...parts: unknown[]) {
  console.log(reportText(parts.join(" ")))
}

export const theoremAssumptions =
  "Compiled theorem types show full names and implicit arguments without project notation. Definitions stay folded. " +
  "Check theoremAxioms for assumptions beyond propext, Classical.choice and Quot.sound. A dependency on sorryAx stops the report. "

type ModuleFacts = {
  name: string
  axioms: { theorem: string, statement: string, axioms: string[] }[]
  registered: { proofModule: string, proof: string, operation: string, functional: boolean }[]
}

type Theorem = { module: string, statement: string, registration: string }

type Evidence = {
  theoremStatements: Record<string, Theorem>
  theoremAxioms: Record<string, string[]> | typeof missing
}

export function theoremEvidence(facts: ModuleFacts[]): Evidence {
  const byProof = new Map<string, Set<string>>()
  for (const { proofModule, proof, operation, functional } of facts.flatMap(row => row.registered)) {
    const key = JSON.stringify([proofModule, proof])
    if (!byProof.has(key)) byProof.set(key, new Set())
    byProof.get(key)!.add(operation + (functional ? " (functional)" : " (privacy)"))
  }
  const axioms: Record<string, string[]> = Object.create(null)
  const theoremStatements: Record<string, Theorem> = Object.create(null)
  for (const { name: module, axioms: rows } of facts) for (const row of rows) {
    const name = module + "." + row.theorem
    if (Object.hasOwn(axioms, name)) throw Error("ambiguous theorem name " + reportText(name))
    axioms[name] = row.axioms.sort()
    const entries = byProof.get(JSON.stringify([module, row.theorem]))
    theoremStatements[name] = { module, statement: row.statement,
      registration: entries ? "registered for " + [...entries].sort().join(", ") : "not registered" }
  }
  return { theoremStatements, theoremAxioms: Object.keys(axioms).length ? axioms : missing }
}

export function printTheorems({ theoremStatements, theoremAxioms }: Evidence) {
  if (theoremAxioms === missing) return false
  printLine("theoremAxioms: compiled modules trusted, theorem scope unchecked")
  let incomplete = false
  for (const [name, axioms] of Object.entries(theoremAxioms)) {
    const { module, statement, registration } = theoremStatements[name]
    printLine(name + " (module " + module + "): " + registration)
    for (const line of statement.split("\n")) printLine("  " + line)
    if (axioms.length) printLine(name + " depends on " + axioms.join(", "))
    const extra = axioms.filter(axiom => !["propext", "Classical.choice", "Quot.sound", "sorryAx"].includes(axiom))
    if (extra.length) printLine("  additional axioms: " + extra.join(", "))
    if (axioms.includes("sorryAx")) incomplete = true
  }
  return incomplete
}
