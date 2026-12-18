// Match the archived simulator ABI only for the reviewed Ledger 9 plans.
import { createHash } from 'node:crypto'
import { copyFileSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'

const [name, compiled, app] = process.argv.slice(2)

function load(file, digest) {
  const bytes = readFileSync(join(compiled, file))
  if (createHash('sha256').update(bytes).digest('hex') !== digest)
    throw Error('Unsupported Noctium artifact: ' + file)
  return JSON.parse(bytes)
}

function inputs() {
  if (name === 'counter') {
    load('noctium.json', 'bc8d1dd7951503c32cddadaeb2404531d6ec3803b600a812a4c6ac459777bfd1')
    const plan = load('Counter.increment.impact.json', '3621531e693c39c01f0d06b6304467bab4edf35d063db8406a7f6a383349d958')
    const [index, add, insert] = plan.operations
    const operation = {slot: index.slot, pushPath: index.pushPath, immediate: add.amount, depth: insert.n}
    return 'const operation = ' + JSON.stringify(operation)
  }
  if (name === 'bboard') {
    const manifest = load('noctium.json', '211a5b6b744965483e64ae873a1f329b8a9ae89b7340269b4761a0889a2ce5a7')
    const post = load('MidnightExamples.BBoard.post.impact.json', 'a58c01d8570601260673c094339e275bba2cb08cd5d5f2fbc85ae59e53422ee5')
    const takeDown = load('MidnightExamples.BBoard.takeDown.impact.json', '696012f68cd78049a66d5474ba8a0ca46c2664c8d8336ee91136a87b18c9fd19')
    const key = manifest.circuits.find(c => c.name === 'MidnightExamples.publicKey').outputs[0].expression
    return 'const plans = ' + JSON.stringify({post, takeDown, key})
  }
  throw Error('Unknown archived application')
}

const prefix = inputs()
const destination = join(app, 'contract/src/managed', name, 'contract')
const runtime = readFileSync(new URL('./' + name + '/runtime.js', import.meta.url), 'utf8')
mkdirSync(destination, {recursive: true})
writeFileSync(join(destination, 'index.js'), prefix + '\n' + runtime, {flag: 'wx'})
copyFileSync(new URL('./' + name + '/index.d.ts', import.meta.url), join(destination, 'index.d.ts'))
