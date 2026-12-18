// Only exercise the original menu. The normal launcher starts a proof server.
import assert from 'node:assert/strict'
import { run } from './dist/bboard-cli/src/index.js'
const environment = { start: async () => ({}), shutdown: async () => {} }
let exited = false
await run({}, environment, {
  info(message) { if (message === 'Exiting...') exited = true },
  error() { throw Error('BBoard CLI failed') },
})
assert.ok(exited, 'BBoard CLI never selected Exit')
